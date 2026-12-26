"""Deterministic escalation and per-attempt resource accounting."""
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
EXPANDED_GRAPH = 2048
EXPANDED_SELECTION = 4096


def measure(command, log, seconds, *, env=None, sample=None):
    """Wall clock, child CPU and largest single-process RSS, including waited children."""
    if not hasattr(os, "wait4"):
        raise ValueError("adaptive budgets need POSIX wait4")
    with log.open("wb") as out:
        start = time.monotonic()
        proc = subprocess.Popen(command, stdout=out, stderr=subprocess.STDOUT,
                                start_new_session=True, env=env)
        expired = False
        try:
            while True:
                pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
                if pid:
                    break
                if sample is not None:
                    sample(proc.pid)
                remaining = seconds - (time.monotonic()-start)
                if remaining <= 0:
                    expired = True
                    os.killpg(proc.pid, signal.SIGKILL)
                    _, status, usage = os.wait4(proc.pid, 0)
                    break
                time.sleep(min(0.01,remaining))
            proc.returncode = os.waitstatus_to_exitcode(status)
        finally:
            if proc.returncode is None:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
    return dict(exit=proc.returncode, timeout=expired, wall_ms=round(1000*(time.monotonic()-start)),
                cpu_ms=round(1000*(usage.ru_utime+usage.ru_stime)),
                rss_kib=usage.ru_maxrss//(1024 if sys.platform=="darwin" else 1))


def bounded(command, seconds, *, cwd=ROOT):
    """Like `subprocess.run`, but a timeout also stops Lean under `lake env`."""
    proc = subprocess.Popen(command,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True)
    try:
        out, err = proc.communicate(timeout=seconds)
    except BaseException:
        os.killpg(proc.pid,signal.SIGKILL)
        proc.communicate()
        raise
    return subprocess.CompletedProcess(command,proc.returncode,out,err)


def attempt(elf, module, selection, flags, seconds):
    report, log = module.with_suffix(".json"), module.with_suffix(".log")
    for path in (module,report):
        path.unlink(missing_ok=True)
    command = [sys.executable,ROOT/"tools/lift.py",elf,module,"--report",report,
               *selection,"--auto","--require-summary",*flags]
    from fast import directory,session,command as wrap
    # The outer process owns the scratch directory so it can also clean up
    # after killing the entire checker process group at the deadline.
    with TemporaryDirectory(dir=ROOT) as scratch:
        if session.get():
            command = wrap(ROOT,command,directory.get() or scratch)
        stats = measure(command,log,seconds,env={**os.environ,"RV2LEAN_SCRATCH":scratch})
    if stats["timeout"]:
        return dict(stats,status="timeout",method="",reason="deadline")
    if stats["exit"]:
        lines = log.read_text(errors="replace").strip().splitlines()
        reason = lines[-1] if lines else ""
        if (stats["exit"]==1 and reason.startswith("rv2lean: ")
                and not reason.startswith("rv2lean: [Errno ") and "Command '" not in reason):
            return dict(stats,status="rejected",method="",reason=reason[9:])
        return dict(stats,status="error",method="",reason="checker or generator")
    data = json.loads(report.read_text())
    cert = data["certificate"]
    scope = " + sparse state" if "--sparse" in flags else " + whole state"
    if not (cert.startswith("total ") and cert.endswith(scope) and module.is_file()):
        raise ValueError("unexpected certificate "+cert)
    sparse = data.get("sparse_selection",{})
    widen = bool(sparse.get("focused") and sparse["discovered"]<=EXPANDED_GRAPH and not data["refused"])
    return dict(stats,status="total",method=cert[6:-len(scope)],reason="",widen=widen)


TIERS = {
    "standard": ([],90),
    "explore": (["--explore","--search-steps","8192"],90),
    "sparse": (["--sparse","--search-steps","8192"],90),
    "focus": (["--explore","--focus","--search-steps","512"],90),
    "expanded": (["--sparse","--expanded"],600),
    "refine": (["--sparse","--expanded","--focus","--refine"],600),
}


def score(row):
    return 0 if row["status"]!="total" else 1 if row["method"].startswith("restricted-") else 2


def schedule(rows):
    """A verified restriction-free result stops the search. Keep the first best result."""
    if any(score(r)==2 for r in rows):
        return None
    if not rows:
        return "standard"
    last = rows[-1]
    if last["tier"]=="standard":
        return "explore"
    if last["tier"]=="explore":
        return "sparse"
    if last["tier"]=="sparse":
        # An unchanged focused graph cannot eliminate refusals by spending
        # more heartbeats. Try the full graph only when it can now fit.
        if score(last) and not last.get("widen"):
            return None
        if not any(score(r) for r in rows) and last.get("reason")!="no returning sparse probe":
            return "focus"
        return "expanded"
    if last["tier"]=="focus":
        return "expanded"
    if last["tier"]=="expanded" and not any(score(r) for r in rows):
        return "refine"
    return None


# Keep the original six-stage experiment replayable without optional packages.
MEMORY = {"stack":120, "fields":120}
RESCUE = {"repair":30, "regions":60, "smt":60, "joint":90}
NO_PATH = "no returning sparse probe"
NO_LAYOUT = "no accepting layout in budget screen"


def next_attempt(rows, allow_solver=True):
    tier = schedule(rows)
    if tier or not rows or any(map(score,rows)):
        return tier
    last = rows[-1]
    if last["tier"] in MEMORY:
        # Keep the original fallback chain available if the extra attempt fails.
        return "regions"
    if last["status"]!="rejected" or last.get("reason") not in (NO_PATH,NO_LAYOUT):
        return None
    stage = last["tier"]
    if stage=="refine":
        if last["reason"]==NO_PATH and last.get("retry") in MEMORY:
            return last["retry"]
        return "repair" if last["reason"]==NO_LAYOUT else "regions"
    if stage=="repair":
        return "regions"
    if stage in ("regions","smt") and allow_solver:
        return "joint" if stage=="smt" or any(r["tier"]=="repair" for r in rows) else "smt"
    return None


FRONTIER = {"deep":120,"latch":120,"wide":150,"callee":90}


def adaptive_stage(rows,allow_solver=True):
    """Extend the frozen experiment only when no prior proof succeeded."""
    tier = next_attempt(rows,allow_solver)
    if tier in ("smt","joint"):
        from importlib.util import find_spec
        if find_spec("z3") is None:
            tier = None
    if tier or any(map(score,rows)):
        return tier
    seen = {r["tier"]:r for r in rows}
    if rows[-1]["tier"]=="deep":
        if rows[-1]["status"]=="timeout":
            return "extended"
        if rows[-1].get("reason")==NO_LAYOUT and "latch" not in seen:
            return "latch"
    if "refine" not in seen or seen.keys() & (FRONTIER.keys() | {"extended"}):
        return None
    for stage in ("fields","refine"):
        if seen.get(stage,{}).get("status")=="timeout":
            return "extended"
    refine = seen["refine"]
    if refine.get("reason")==NO_LAYOUT or "fields" in seen:
        return "deep"
    if refine.get("reason")==NO_PATH:
        return refine.get("hint")
    return None


def priority_stage(rows,allow_solver=True):
    """Promote the high-yield frontier for a matching diagnosis only.
    Preserve earlier routes after a miss or a merely restricted success.
    The historical schedule stays available for exact replay."""
    if any(score(r)==2 for r in rows):
        return None
    base = [r for r in rows if r["tier"] not in FRONTIER]
    if not base or any(map(score,base)) or base[-1]["tier"]=="extended":
        return adaptive_stage(rows,allow_solver)
    prior = {r["tier"]:r for r in rows if r["tier"] in FRONTIER}
    last = base[-1]
    if last["tier"]=="refine" and last["status"]=="rejected":
        if last.get("reason")==NO_LAYOUT:
            if "deep" not in prior:
                return "deep"
            if prior["deep"].get("reason")==NO_LAYOUT and "latch" not in prior:
                return "latch"
        if last.get("reason")==NO_PATH and not last.get("retry"):
            hint = last.get("hint")
            if hint in ("callee","wide") and hint not in prior:
                return hint
    if prior.get("deep",{}).get("status")=="timeout" and not any(map(score,rows)):
        return "extended"
    tier = adaptive_stage(base,allow_solver)
    if tier and tier not in prior:
        return tier
    # A full unrolling may lose precision or hit a resource limit. Only
    # change the invariant after exhausting ordinary alternatives.
    if prior.get("deep",{}).get("hint")=="counted" and not any(map(score,rows)):
        return "extended"
    return None


def guided_stage(rows,preferred=None,allow_solver=True):
    """Replay a historical *strategy*, never a cached success flag.
    If it misses or is restricted, reconstruct the ordinary search order.
    Consume its actual result when that stage comes up again."""
    allowed = TIERS.keys() | FRONTIER.keys() | MEMORY.keys() | RESCUE.keys()
    if preferred in ("smt","joint"):
        from importlib.util import find_spec
        if not allow_solver or find_spec("z3") is None:
            preferred = None
    if preferred not in allowed or preferred=="standard":
        return priority_stage(rows,allow_solver)
    if not rows:
        return preferred
    if any(score(r)==2 for r in rows):
        return None
    logical = []
    tried = {r["tier"]:r for r in rows}
    while (next_tier:=priority_stage(logical,allow_solver)):
        if next_tier not in tried:
            return next_tier
        logical.append(tried.pop(next_tier))
    return None


def options(tier,rows):
    if tier=="extended":
        mode = next((r["tier"] for r in reversed(rows) if r["tier"] in ("deep","fields")),None)
        retry = ["--rescue",mode] if mode else []
        return TIERS["refine"][0]+retry+["--extended-check"],900
    if tier in FRONTIER:
        return TIERS["refine"][0]+["--rescue",tier],FRONTIER[tier]
    if tier in MEMORY:
        return TIERS["refine"][0]+["--rescue",tier],MEMORY[tier]
    if tier in RESCUE:
        return TIERS["refine"][0]+["--rescue",tier],RESCUE[tier]
    flags, seconds = TIERS[tier]
    if tier in ("sparse","expanded") and any(score(r) for r in rows):
        flags = flags + ["--require-unblocked"]
    return flags, seconds


def adaptive(args):
    """Use fresh private candidates and copy only a successfully checked winner."""
    elf, output = args.elf.resolve(), args.output.resolve()
    if output.suffix!=".lean" or output==elf:
        raise ValueError("need a separate .lean output")
    if args.report and args.report.resolve() in (output,elf):
        raise ValueError("report must use a separate path")
    wide = getattr(args,"wide",None)
    if wide:
        import re
        wide = wide.resolve()
        if wide.suffix!=".lean" or wide in (output,elf) or args.report and wide==args.report.resolve():
            raise ValueError("--wide needs a separate .lean output")
        if not re.fullmatch("[A-Z][A-Za-z0-9_]*",wide.stem) or wide.stem==(args.name or output.stem):
            raise ValueError("--wide needs its own capitalized Lean namespace")
    selection = ["--symbol",args.symbol] if args.symbol else ["--address",str(args.address)]
    if args.size is not None:
        selection += ["--size",str(args.size)]
    for target in args.target:
        selection += ["--target",target]
    selection += ["--name",args.name or output.stem]
    rows, paths = [], []
    remaining = args.adaptive_seconds*1000 if args.adaptive_seconds is not None else None
    from fast import workspace
    preferred = getattr(args,"preferred",None)
    if getattr(args,"prior_report",None):
        from hashlib import sha256
        prior = json.loads(args.prior_report.read_text())
        if prior.get("sha256")==sha256(elf.read_bytes()).hexdigest():
            preferred = prior.get("adaptive",{}).get("winner")
    with workspace() as folder:
        while (tier:=guided_stage(rows,preferred,not getattr(args,"no_z3",False))):
            path = Path(folder)/(tier+".lean")
            flags, seconds = options(tier,rows)
            if getattr(args,"witnessed",False):
                flags = flags+["--witnessed"]
                # Leave room to infer memory descriptors after an expensive
                # failed initial guess. Later stages retain their own budgets.
                if tier=="standard" and remaining is not None and remaining>=12000:
                    seconds = min(seconds,max(5,remaining/3000))
            if tier in ("latch","callee","wide") and getattr(args,"no_z3",False):
                flags = flags+["--no-z3"]
            if (("--sparse" in flags or "--explore" in flags) and "--require-unblocked" not in flags
                    and any(map(score,rows))):
                flags = flags+["--require-unblocked"]
            if remaining is not None:
                if remaining <= 0:
                    break
                seconds = min(seconds,remaining/1000)
            result = attempt(elf,path,selection,flags,seconds)
            if tier=="deep" and result.get("reason")==NO_LAYOUT:
                if "rv2lean-hint: counted" in path.with_suffix(".log").read_text(errors="replace").splitlines():
                    result["hint"] = "counted"
            if tier=="refine" and result.get("reason")==NO_PATH:
                lines = path.with_suffix(".log").read_text(errors="replace").splitlines()
                for mode in ("callee","wide"):
                    if "rv2lean-hint: "+mode in lines:
                        result["hint"] = mode
                for mode in MEMORY:
                    if "rv2lean-retry: "+mode in lines:
                        result["retry"] = mode
                        break
            if remaining is not None:
                remaining -= result["wall_ms"]
            rows.append(dict(tier=tier,**result))
            paths.append(path)
            print(f"{tier} {result['method'] or result['status']} {result['wall_ms']} ms "
                  f"{result['rss_kib']} KiB",file=sys.stderr)
        best = max(range(len(rows)),key=lambda i:score(rows[i]))
        ok = score(rows[best])>0
        data = json.loads(paths[best].with_suffix(".json").read_text()) if ok else {}
        data["adaptive"] = dict(attempts=rows,winner=rows[best]["tier"] if ok else None,
                                wall_ms=sum(r["wall_ms"] for r in rows),
                                cpu_ms=sum(r["cpu_ms"] for r in rows),
                                rss_kib=max(r["rss_kib"] for r in rows),
                                limit_seconds=args.adaptive_seconds,
                                exhausted=remaining is not None and remaining<=0)
        code = paths[best].read_bytes() if ok else None
        joined = None
        if wide:
            joined, data["joined"] = widened(args,elf,wide.stem,code,data.get("certificate"))
        if getattr(args,"every_caller",False):
            # Required for each module that would be written.
            from every import certify
            if ok:
                module, data["every_caller"] = certify(code.decode(),args.name or output.stem)
                code = module.encode()
            if joined:
                joined, data["joined"]["every_caller"] = certify(joined,wide.stem,joined=True)
        if args.report:
            args.report.parent.mkdir(exist_ok=True,parents=True)
            args.report.write_text(json.dumps(data,indent=2)+"\n")
        if joined and args.check:
            if wide.read_text()!=joined:
                raise ValueError("joined file is stale")
        elif joined:
            wide.parent.mkdir(exist_ok=True,parents=True)
            wide.write_text(joined)
        if joined:
            print(f"checked {wide} ({data['joined']['certificate']}, {len(data['joined']['arms'])} arms)")
        if not ok:
            raise ValueError("all adaptive attempts failed"+("; only the joined module was written" if joined else ""))
        if args.check:
            if output.read_bytes()!=code:
                raise ValueError("generated file is stale")
        else:
            output.parent.mkdir(exist_ok=True,parents=True)
            output.write_bytes(code)
        print(f"checked {output} ({data['certificate']})")


def widened(args, elf, name, code, certificate):
    """The guided stage. It never changes the ordinary output or its report fields."""
    import workload
    from firmware import select
    from types import SimpleNamespace
    raw = elf.read_bytes()
    chosen = SimpleNamespace(symbol=args.symbol,address=args.address,size=args.size,auto=True,include=[],target=args.target,
                             explore=True,sparse=True,esp32_c3=False,idf_app=None)
    prior = (args.name or args.output.stem,code.decode(),certificate) if code else None
    subprocess.run(["lake","build","RV2Lean.Joined"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
    try:
        (_,entry,_,_),_ = select(raw,chosen,{})
        return workload.widen(raw,name,entry,prior,size=args.size,targets=args.target)
    except (ValueError,KeyError,IndexError) as error:
        print(f"no joined module: {str(error)[:300]}",file=sys.stderr)
        return None, dict(error=str(error)[:300],arms=[])


def screen(report, attempts, candidate, cmd, cache=None, seconds=None):
    """Untrusted fast rejection. Never pass this temporary module to the caller.

    Evaluate only the generated layout functions before asking Lean to elaborate
    large instruction proofs. Inconclusive screens fall back to the full checks.
    Every accepted candidate must still prove witness_ok by kernel reduction.
    Callers without an outer deadline pass `seconds`.
    """
    preview = report.pop("_preview")
    source = """import RV2Lean.Sparse
open Machine.RiscV RV2Lean
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
structure Preview where
  run : Nat → Flow.Fn
  cert : ∀ n, Flow.Layout.Cert (run n)
""" + preview
    for i,(_,code,_) in enumerate(attempts):
        # Reuse the identical witness declarations and proposition.
        start = code.index("def witnessRegs ")
        stop = code.index("set_option maxRecDepth",start)
        check = code.split("theorem witness_ok",1)[1].split(":",1)[1].split(" = true :=",1)[0].strip()
        source += f"\nnamespace Probe{i}\n{code[start:stop]}#eval {check}\nend Probe{i}\n"
    if report.get("expanded"):
        source = source.replace("import RV2Lean.Sparse","import RV2Lean."+("Repeat" if "Flow.cycle " in preview or "Flow.chain " in preview else "Counted"),1)
    candidate.write_text(source)
    limits = ["-M4096","-s131072"] if report.get("extended_check") else ["-M1600","-s65536"]
    # Screens are only search hints. A hit still requires the witness
    # theorem, binary validation and full generated module to pass Lean.
    from hashlib import sha256
    key = sha256(source.encode()).hexdigest()
    path = Path(cache)/("screen-"+key) if cache else None
    if path and path.exists():
        results = path.read_text().splitlines()
        report["screen_reused"] = True
    else:
        command = cmd[:-1]+["-j1",*limits,cmd[-1]]
        try:
            probe = (subprocess.run(command,cwd=ROOT,capture_output=True,text=True) if seconds is None
                     else bounded(command,seconds))
        except subprocess.TimeoutExpired:
            raise ValueError("preview screening timed out") from None
        results = [] if probe.returncode else probe.stdout.splitlines()
    if len(results)!=len(attempts) or set(results)-{"true","false"}:
        report["screen"] = "inconclusive"
        return attempts
    if path and not path.exists():
        path.write_text("\n".join(results))
    report["screen"] = results
    viable = [a for a,r in zip(attempts,results) if r=="true"]
    if not viable:
        if report.get("counted_alternative"):
            print("rv2lean-hint: counted",file=sys.stderr)
        raise ValueError("no accepting layout in budget screen")
    return viable
