#!/usr/bin/env python3
"""Propose a certificate from many sampled executions in place of one probe.

Restricted summaries usually keep the instructions of a single returning probe.
Here the selection is the union of the paths in a sampled workload, and the
descriptors are the union of the words those paths needed. Both are hints. Lean
checks the bytes, the omitted edges, the witness, the frame and totality as for
every other certificate.
"""
import argparse
from collections import Counter, defaultdict, deque
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
import admission
import budget
import firmware
import lift
import portfolio
import probe
import sparse
from inputs import explored
from widen import decoded

FIELDS = 96
STRUCTURE = ("inner exits","irreducible","external or recursive call")
LISTED = 512  # words in the fixed list of a joined certificate
LONG = 40000  # step limit for training when no run returns within the usual one
WHOLE = 1200  # larger graphs rarely check in time, so go straight to sampled paths


def workspace():
    """A folder that Git ignores, so that a killed run leaves nothing to commit."""
    (ROOT/"build").mkdir(exist_ok=True)
    return tempfile.TemporaryDirectory(dir=ROOT/"build")


def graph(raw, entry, size=None, targets=(), runs=()):
    """Discover code from `entry`. With sampled runs, resolve the indirect
    transfers that they took and follow millicode calls linked through t0."""
    args = SimpleNamespace(symbol=None,address=entry,size=size,auto=True,include=[],target=list(targets),explore=True,
                           sparse=True,esp32_c3=False,idf_app=None,observed={})
    def discover():
        info = {"millicode":True} if runs else {}
        return firmware.select(raw,args,info)[0], info
    span, info = discover()
    taken = {}
    for s in runs:
        for pc,dest in s["edges"]:
            taken.setdefault(pc,set()).add(dest)
    while True:
        # New code can hold new indirect transfers.
        fresh = {pc:tuple(sorted(taken[pc])) for pc in taken
                 if info["refused"].get(hex(pc)) == "unresolved JALR" and pc not in args.observed}
        if not fresh:
            break
        before = args.observed
        args.observed = {**before,**fresh}
        try:
            span, info = discover()
        except ValueError:
            # A destination without one known extent. Keep the last good graph.
            args.observed = before
            break
    known = {int(k,0):tuple(int(z,0) for z in ([v] if isinstance(v,str) else v)) for k,v in info["indirect"].items()}
    found = sparse.search_graph(span,info.copy(),known,{int(k,0):v for k,v in info["refused"].items()},decoded)
    return info, span, found


class Unknown:
    """Registers that still hold a caller's value. The checker knows the ABI
    arguments, the stack pointer and the exposed words, and nothing else."""

    def __init__(self):
        self.regs, self.cells = set(range(3,10)) | set(range(18,32)), set()

    def step(self, ins, reg):
        op, a = ins.op, ins.args
        if op in admission.BRANCH: return
        if op in lift.STORE:
            p = reg[a[0]]+a[2] & admission.MASK
            cells = range(p,p+lift.STORE[op])
            if a[1] in self.regs: self.cells.update(cells)
            else: self.cells.difference_update(cells)
            return
        if op in lift.LOAD:
            p = reg[a[1]]+a[2] & admission.MASK
            lost = not self.cells.isdisjoint(range(p,p+lift.LOAD[op]))
        elif op in ("jal","jalr","lui","auipc"): lost = False
        else: lost = a[1] in self.regs or not (op.endswith("i") or op == "sltiu") and a[2] in self.regs
        if a[0]:
            if lost: self.regs.add(a[0])
            else: self.regs.discard(a[0])


def traces(program, found, states, steps, *, limit=FIELDS, unknown=None, walks=None, links=None):
    """Replay one state per distinct path through the producer's own probe."""
    groups = {}
    for s in states:
        groups.setdefault(frozenset(s["edges"]),[]).append(s)
    plans, samples, incoming = [], defaultdict(list), defaultdict(list)
    for group in sorted(groups.values(),key=lambda g:-len(g)):
        group.sort(key=lambda s:(s["steps"],len(s["reads"])))
        # Longer runs of one path separate a loop measure from a coincidence.
        picks = dict.fromkeys((0,len(group)-1,len(group)//2,len(group)*3//4))
        for k in picks:
            s = group[k]
            initial = bytearray(program.base)
            initial[admission.ARENA:admission.ARENA+len(s["arena"])] = s["arena"]
            initial[admission.SP:admission.SP+len(s["stack"])] = s["stack"]
            patches = {q:initial[q] for p in s["reads"] for q in range(p,p+4)}
            trail, last, open_, loaded = [], [None], [Unknown()], set()
            def observe(pc,ins,reg,mem):
                trail.append((pc,last[0],tuple(reg)))
                last[0] = pc
                if unknown is not None:
                    unknown.setdefault(pc,set()).update(open_[0].regs)
                    open_[0].step(ins,reg)
                    if ins.op == "lw":
                        p = reg[ins.args[1]]+ins.args[2] & admission.MASK
                        if p+4 <= admission.RAM:
                            loaded.add((p,int.from_bytes(bytes(mem.get(q,initial[q]) for q in range(p,p+4)),"little")))
            def follow(**options):
                return probe.search(found,tuple(s["start"][10:18]),0,patches,steps,record=True,sp=admission.SP,
                                    field_limit=limit if not k else probe.SIZE,visit=observe,
                                    shadow={} if limit > FIELDS else None,**options)
            plan = follow()
            if not plan and limit > FIELDS:
                # Long pointer chains exceed the symbolic descriptor depth.
                trail.clear()
                last[0], open_[0] = None, Unknown()
                plan = follow(literal_fields=True)
            if not plan:
                if k: continue
                break
            if not k:
                plans.append(dict(plan,weight=len(group),**({"state":s} if limit > FIELDS else {})))
            if walks is not None:
                walks.append([pc for pc,_,_ in trail])
            # Consecutive rows of one PC must come from the same execution.
            for pc,before,reg in trail:
                if len(samples[pc]) < 1024:
                    samples[pc].append(reg)
                    incoming[pc].append(before)
                    if links is not None: links.setdefault(pc,[]).append(loaded)
    return plans, samples, incoming


def descriptors(plans, program, limit=FIELDS):
    """Order shared words first. Drop addresses that only name a sampled object."""
    votes = Counter()
    for plan in plans:
        for f in plan["fields"]:
            if re.fullmatch("0x[0-9a-f]+",f) and not any(
                    lo <= int(f,0) < hi for lo,hi in program.read if hi <= admission.ARENA):
                continue
            votes[f] += plan["weight"]
    return [f for f,_ in sorted(votes.items(),key=lambda x:(-x[1],len(x[0]),x[0]))][:limit]


def candidates(raw, name, entry, states, *, size=None, steps=2048):
    """Yield modules, from the widest selection down to the commonest path."""
    program = admission.Program(raw)
    info, span, found = graph(raw,entry,size)
    plans, samples, incoming = traces(program,found,states,steps)
    if not plans:
        raise ValueError("no sampled execution stays inside the discovered graph")
    tried, n = set(), len(plans)
    while n:
        part = plans[:n]
        keep = frozenset(pc for plan in part for pc in plan["visited"])
        if keep not in tried and len(keep) <= budget.EXPANDED_SELECTION:
            tried.add(keep)
            config = dict(info,expanded=True,sparse=True,refine=True,witnessed=True,rank_solver=True,
                          _executed=sorted(keep),_samples=samples,_incoming=incoming)
            try:
                code = lift.generate(raw,name,report=config,selection=span,auto=True)
            except (KeyError,ValueError,RecursionError) as error:
                yield None, str(error), n
            else:
                shared = descriptors(part,program)
                attempts = []
                for plan in sorted(part,key=lambda p:(-p["instructions"],p["steps"]))[:6]:
                    # A witness may need its literal addresses. Others ignore them.
                    for fields in dict.fromkeys((tuple(shared),tuple(dict.fromkeys([*shared,*plan["fields"]])))):
                        proposal = explored(code,name,{**plan,"fields":list(fields)},shared_frame=True)
                        kind = "descriptors" if fields else "inputs"
                        proposal = sparse.loaded_theorem(proposal,name,kind)
                        proposal = proposal.replace("maxHeartbeats 4000000","maxHeartbeats 40000000").replace(
                            "maxRecDepth 8192","maxRecDepth 32768")
                        attempts.append((kind,proposal,plan))
                yield config, attempts, n
        n = n-1 if n <= 4 else n*2//3


def build(raw, name, entry, states, output, *, size=None, seconds=120, steps=2048):
    """Return the first candidate accepted by Lean, or raise ValueError."""
    log = []
    with workspace() as folder:
        candidate = Path(folder)/"Candidate.lean"
        cmd = ["lake","env","lean","-DwarningAsError=true",str(candidate)]
        for config,attempts,n in candidates(raw,name,entry,states,size=size,steps=steps):
            if config is None:
                log.append(f"{n} paths: {attempts}")
                continue
            try:
                attempts = budget.screen(config,attempts,candidate,cmd,seconds=seconds) if "_preview" in config else attempts
            except ValueError as error:
                log.append(f"{n} paths: {error}")
                continue
            for kind,code,plan in attempts[:2]:
                candidate.write_text(code)
                try:
                    trial = budget.bounded(cmd[:-1]+["-j1","-M6144","-s65536",cmd[-1]],seconds)
                except subprocess.TimeoutExpired:
                    log.append(f"{n} paths: Lean timeout")
                    break
                if not trial.returncode:
                    output.write_text(code)
                    blocked = config["flow"]["blocked"]
                    return dict(certificate="total "+("restricted-" if blocked else "")+kind+" + sparse state",
                                paths=n,instructions=len(config["sparse_selection"]["addresses"]),
                                blocked=blocked,rejected=log)
                log.append(f"{n} paths: "+((trial.stdout+trial.stderr).strip().splitlines() or [f"Lean exit {trial.returncode}"])[0][-160:])
    raise ValueError("; ".join(log)[-600:] or "no candidate")


def training(program, entry, *, seed=101, samples=1000, attempts=10000, steps=2048, each=6):
    """Draw widely, then keep a few runs per distinct path, from short to long."""
    draw = lambda n, **more: admission.collect(program,entry,**{**dict(seed=seed,samples=samples,attempts=n,steps=steps,controls=0,memory=False),**more})
    # The sequence is fixed by the seed, so a short prefix decides how to go on.
    good,_,ends = draw(attempts//5)
    if not good and ends.get("long",0) > attempts//20:
        # Fixed large loops outlast the usual limit on every input.
        good = draw(200,samples=24,steps=LONG)[0]
    else:
        good = draw(attempts)[0]
    groups = {}
    for s in good:
        groups.setdefault(frozenset(s["edges"]),[]).append(s)
    kept = []
    for group in sorted(groups.values(),key=lambda g:-len(g))[:200]:
        group.sort(key=lambda s:(s["steps"],len(s["reads"])))
        n = min(each,len(group))
        picks = [group[round(k*(len(group)-1)/max(1,n-1))] for k in range(n)]
        kept.extend(dict(s,weight=len(group)/n) for s in picks)
    return kept


def simpler(found, keep, walks, cut):
    """Specialize recursion to the observed depth and, with `cut`, refuse the
    branch edges that no sample took. Both only shrink what can be accepted."""
    depth, seen = 0, set()
    for walk in walks:
        stack = [found.pc[found.entry]]
        active = Counter(stack)
        for pc,dest in zip(walk,walk[1:]):
            seen.add((pc,dest))
            ins = found.ops[found.index[pc]]
            if ins.op in ("jal","jalr") and ins.args[0] == 1:
                depth = max(depth,active[dest])
                stack.append(dest)
                active[dest] += 1
            elif ins.op == "jalr" and ins.args == (0,1,0) and len(stack) > 1:
                active[stack.pop()] -= 1
    edges = set()
    for pc in keep if cut else ():
        ins = found.ops[found.index[pc]]
        if ins.op in admission.BRANCH:
            edges |= {(pc,t) for t in (pc+4,pc+ins.args[2]) if t in keep and (pc,t) not in seen}
    return dict(reentries=min(max(depth,1),4),_cut_edges=edges)


PREVIEW = """import RV2Lean.Repeat
import RV2Lean.Admission
open Machine.RiscV RV2Lean RV2Lean.Flow RV2Lean.Flow.Layout
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
structure Preview where
  run : Nat → Flow.Fn
  cert : ∀ n, Flow.Layout.Cert (run n)
"""


def reach(found, near=(), limit=None):
    """Discovered instructions that a run from the entry could meet. With a
    limit, take `near` first and then the closest others in program order."""
    keep, todo = set(near), deque([found.pc[found.entry],*sorted(near)])
    done = set()
    while todo and (limit is None or len(keep) < limit):
        pc = todo.popleft()
        if pc in done or pc not in found.index or pc in found.refused:
            continue
        done.add(pc)
        keep.add(pc)
        i = found.index[pc]
        ins = found.ops[i]
        if ins.op in admission.BRANCH or ins.op == "jal":
            todo.append(pc+ins.args[-1])
        elif ins.op == "jalr":
            todo.extend(found.pc[j] for j in found.indirect.get(i,()))
        if ins.op not in ("jal","jalr") or ins.args[0]:
            todo.append(pc+4)
    return frozenset(keep)


def rehearse(preview, base, states, seconds):
    """Decide the training states before any proof is built. A search hint only."""
    tail = "def u32 "+admission.DRIVER.split("def u32 ",1)[1]
    helper, words = admission.words(preview)
    tail = helper+tail.replace("decideEntry r {ram} bytes",f"accepts (exposed ({words}) r {{ram}} bytes)")
    tail = tail.replace("entry || {name}.accepts (exposed reads r {ram} bytes)","entry").format(
        arena=admission.ARENA,arena_size=admission.OBJECTS*admission.OBJECT,sp=admission.SP,
        incoming=admission.INCOMING,ram=admission.RAM)
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        lean, env = admission.environment(folder)
        (folder/"Rehearsal.lean").write_text(PREVIEW+"namespace AdmissionCheck\n"+preview+tail)
        (folder/"base").write_bytes(base)
        (folder/"states").write_bytes(admission.packed(states))
        with (folder/"out").open("wb") as out:
            proc = subprocess.Popen([lean,"-j1","-M6144","-s131072","--run",folder/"Rehearsal.lean",folder/"base",folder/"states"],
                                    cwd=folder,env=env,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
            try:
                proc.wait(seconds)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid,signal.SIGKILL)
                proc.wait()
        text = (folder/"out").read_text()
    lines = text[:text.rfind("\n")+1].splitlines()
    if any(line not in ("true true","false false") for line in lines):
        raise ValueError("rehearsal failed: "+" ".join(text.split())[:300])
    rows = [line == "true true" for line in lines]
    return rows+[False]*(len(states)-len(rows))


class Search:
    """Propose arms from residual training states. Lean checks every kept arm."""

    def __init__(self, raw, entry, states, *, size=None, targets=(), steps=2048, seconds=90, log=print):
        self.raw, self.states, self.steps, self.seconds, self.log = raw, states, steps, seconds, log
        self.program = admission.Program(raw)
        self.info, self.span, self.found = graph(raw,entry,size,targets,states)
        self.whole = reach(self.found)
        self.misfits = {}
        self.paths = {}
        for i,s in enumerate(states):
            self.paths.setdefault(frozenset(s["edges"]),[]).append(i)

    def descriptors(self):
        """Symbolic addresses of the words that any sampled run depended on."""
        plans,_,_ = traces(self.program,self.found,self.states,self.steps,limit=probe.SIZE)
        return descriptors(plans,self.program,LISTED)

    def score(self, rows):
        """Give inputs and distinct paths the same total weight."""
        weights = [s.get("weight",1) for s in self.states]
        return (sum(w for w,ok in zip(weights,rows) if ok)/sum(weights) +
                sum(sum(rows[i] for i in g)/len(g) for g in self.paths.values())/len(self.paths))/2

    def propose(self, left):
        """Selections with their training states, the widest first."""
        todo = [self.states[i] for i in left]
        groups = {}
        for s in todo:
            groups.setdefault(frozenset(s["edges"]),[]).append(s)
        groups = sorted(groups.values(),key=lambda g:-len(g))
        yield "graph", self.whole, self.states
        if len(self.whole) > WHOLE:
            yield "surroundings", None, self.states
        yield "paths", None, self.states
        if len(todo) < len(self.states):
            yield "graph", self.whole, todo
            yield "paths", None, todo
        n = len(groups)
        while n > 1:
            n = n//2
            yield f"{n} paths", None, [s for g in groups[:n] for s in g]

    def candidate(self, name, label, keep, train):
        unknown, walks, links = {}, [], {}
        if keep and len(keep) > WHOLE:
            raise ValueError(f"{len(keep)} instructions are too many")
        plans, samples, incoming = traces(self.program,self.found,train,self.steps,limit=probe.SIZE,
                                          unknown=unknown,walks=walks,links=links)
        if not plans:
            raise ValueError("no sampled execution stays inside the discovered graph")
        if keep is None:
            keep = frozenset(pc for plan in plans for pc in plan["visited"])
            if label == "surroundings":
                # Paths that no sample took often leave a sampled one briefly.
                keep = reach(self.found,keep,max(WHOLE//2,min(WHOLE,len(keep)*3//2)))
        if len(keep) > budget.EXPANDED_SELECTION:
            raise ValueError(f"{len(keep)} instructions are too many")
        def emit(extra):
            config = dict(self.info,expanded=True,sparse=True,refine=True,witnessed=True,rank_solver=True,
                          _executed=sorted(keep),_samples=samples,_incoming=incoming,_unknown=unknown,_links=links,**extra)
            return config, lift.generate(self.raw,name,report=config,selection=self.span,auto=True)
        key = keep, len(train) == len(self.states)
        if key in self.misfits:
            raise ValueError(self.misfits[key])
        tries = [dict,lambda: simpler(self.found,keep,walks,False)]
        if label != "graph":
            tries.append(lambda: simpler(self.found,keep,walks,True))
        failed = None
        for extra in tries:
            try:
                config, code = emit(extra())
                break
            except ValueError as error:
                if not any(hint in str(error) for hint in STRUCTURE):
                    raise
                failed = failed or str(error)
        else:
            self.misfits[key] = failed
            raise ValueError(failed)
        if "Flow.cycle " in code or "Flow.chain " in code:
            code = code.replace("import RV2Lean.Counted\n","import RV2Lean.Repeat\n",1)
        rows = rehearse(config["_preview"],self.program.base,self.states,self.seconds)
        return SimpleNamespace(label=label,config=config,code=code,plans=plans,rows=rows,
                               closed=not config["flow"]["blocked"],instructions=len(keep))

    def cells(self, state, code):
        """Every byte read, and the rest of each list that a measure follows."""
        ram = bytearray(self.program.base)
        ram[admission.ARENA:admission.ARENA+len(state["arena"])] = state["arena"]
        ram[admission.SP:admission.SP+len(state["stack"])] = state["stack"]
        words = set(state["reads"])
        for off in admission.offsets(code):
            for p in list(words):
                for _ in range(admission.LINKS):
                    q = int.from_bytes(ram[p:p+4],"little")
                    p = q+off & admission.MASK
                    if not q or p+4 > admission.RAM: break
                    words.add(p)
        return sorted({q for p in words for q in range(p,p+4)})

    def proofs(self, name, c):
        """Witnessed modules for one candidate, short accepted runs first."""
        held = {id(s) for s,ok in zip(self.states,c.rows) if ok}
        plans = [p for p in c.plans if id(p["state"]) in held and len(p["fields"]) <= 512]
        shared = [f for f in descriptors(c.plans,self.program)]
        for plan in sorted(plans,key=lambda p:(p["steps"] > 256,-p["instructions"],p["steps"]))[:4]:
            cells = [hex(q) for q in self.cells(plan["state"],c.code)]
            for extra in (plan["fields"],cells):
                fields = list(dict.fromkeys([*shared,*extra]))
                proposal = explored(c.code,name,{**{k:v for k,v in plan.items() if k != "state"},"fields":fields},shared_frame=True)
                kind = "descriptors" if fields else "inputs"
                proposal = sparse.loaded_theorem(proposal,name,kind).replace(
                    "maxHeartbeats 4000000","maxHeartbeats 40000000").replace("maxRecDepth 8192","maxRecDepth 32768")
                yield kind, proposal, plan

    def witnessed(self, name, c, folder):
        """The module for a candidate, with a witness that passes the preview."""
        attempts = list({code:(kind,code,plan) for kind,code,plan in self.proofs(name,c)}.values())
        if not attempts:
            raise ValueError("no covered state can serve as witness")
        candidate = folder/"Candidate.lean"
        cmd = ["lake","env","lean","-DwarningAsError=true",str(candidate)]
        kind,code,_ = budget.screen(dict(c.config),attempts,candidate,cmd,seconds=self.seconds)[0]
        return code, kind

    def built(self, name, c, folder):
        code,kind = self.witnessed(name,c,folder)
        return SimpleNamespace(code=code,rows=c.rows,label=c.label,instructions=c.instructions,
                               blocked=c.config["flow"]["blocked"],ranks=c.config["flow"]["ranks"],
                               certificate="total "+("" if c.closed else "restricted-")+kind+" + sparse state")

    def unrestricted(self, name, folder):
        """The whole function without an explicit refusal, or None."""
        if self.found.refused.keys() & {t for pc in self.whole for t in (pc,pc+4)}:
            self.log("whole graph: refused instructions remain")
            return None
        try:
            c = self.candidate(name,"graph",self.whole,self.states)
            self.log(f"whole graph: {c.instructions} instructions, {'closed' if c.closed else 'restricted'}, "
                     f"{sum(c.rows)} of {len(c.rows)} states")
            return self.built(name,c,folder) if c.closed and any(c.rows) else None
        except (KeyError,ValueError,RecursionError) as error:
            self.log(f"whole graph: {str(error)[:160]}")
            return None

    def arm(self, name, left, folder, deadline):
        """The best candidate arm for the states in `left`, or None. Not yet proved."""
        kept, tried = [], set()
        for label,keep,train in self.propose(left):
            if time.monotonic() > deadline:
                break
            try:
                c = self.candidate(name,label,keep,train)
            except (KeyError,ValueError,RecursionError) as error:
                self.log(f"{label}: {str(error)[:160]}")
                continue
            if c.code in tried:
                continue
            tried.add(c.code)
            fresh = [i for i in left if c.rows[i]]
            self.log(f"{label}: {c.instructions} instructions, {'closed' if c.closed else 'restricted'}, "
                     f"{len(fresh)} of {len(left)} open states, {sum(c.rows)} of {len(c.rows)} in all")
            if fresh:
                kept.append((self.score([i in fresh for i in range(len(self.states))])*(2 if c.closed else 1),-len(kept),c))
            if len(fresh) == len(left):
                break
        for _,_,c in sorted(kept,key=lambda x:x[:2],reverse=True)[:3]:
            if time.monotonic() > deadline:
                break
            try:
                return self.built(name,c,folder)
            except ValueError as error:
                self.log(f"{c.label}: {str(error)[:160]}")
        return None


def proved(code, folder, seconds):
    """Check one arm alone and return an empty string or the reason."""
    candidate = folder/"Candidate.lean"
    candidate.write_text(code)
    try:
        trial = budget.bounded(["lake","env","lean","-DwarningAsError=true","-j1","-M6144","-s65536",str(candidate)],seconds)
    except subprocess.TimeoutExpired:
        return "Lean timeout"
    if not trial.returncode:
        return ""
    return ((trial.stdout+trial.stderr).strip().splitlines() or [f"Lean exit {trial.returncode}"])[0][-160:]


def widen(raw, output, entry, prior=None, *, states=None, seed=101, size=None, targets=(), seconds=90, total=300, arms=4, steps=2048, olean=None):
    """Join the prior certificate with arms for the training states it misses.

    `prior` is None or (name, source, certificate label). Returns the joined
    source and a report. Training states choose what to try and prove nothing.
    """
    start, log = time.monotonic(), []
    program = admission.Program(raw)
    base = program.base
    if states is None:
        states = training(program,entry,seed=seed,steps=steps)
    if not states and not prior:
        raise ValueError("no sampled input returns")
    steps = max([steps,*(s["steps"]+1 for s in states)])
    names, sources, rows, detail = [], [], [False]*len(states), []
    with workspace() as folder:
        folder = Path(folder)
        def decide(source):
            (folder/"Joined.lean").write_text(source)
            if olean: olean.unlink(missing_ok=True)
            decided = admission.evaluate(folder/"Joined.lean",base,states,seconds=seconds,build_seconds=2*total,olean=olean)
            return [w for _,w in decided]+[False]*(len(states)-len(decided))
        search, listed = None, []
        restricted = not prior or prior[2].startswith("total restricted-")
        if states:
            try:
                search = Search(raw,entry,states,size=size,targets=targets,steps=steps,seconds=seconds,log=log.append)
                listed = search.descriptors()
            except ValueError as error:
                log.append(str(error)[:160])
        if prior:
            names, sources = [prior[0]], [prior[1]]
            joined = portfolio.join(sources,names,output,listed)
            rows = decide(joined)
            detail.append(dict(source="adaptive",certificate=prior[2],training=sum(rows)))
        first = sum(rows)
        def add(found):
            names.append(f"{output}Arm{len(detail)}")
            sources.append(found.code)
            detail.append(dict(source="guided",certificate=found.certificate,training=sum(found.rows),selection=found.label,
                               instructions=found.instructions,blocked=found.blocked,ranks=found.ranks))
            return [a or b for a,b in zip(rows,found.rows)]
        if search and restricted:
            # Without a refusal the proof covers paths that no sample took.
            found = search.unrestricted(f"{output}Arm{len(detail)}",folder)
            if found:
                rows = add(found)
        while search and not all(rows) and len(detail) < arms+bool(prior) and time.monotonic()-start < total:
            found = search.arm(f"{output}Arm{len(detail)}",[i for i,ok in enumerate(rows) if not ok],folder,start+total)
            if not found:
                break
            rows = add(found)
        if not sources:
            raise ValueError("; ".join(log)[-600:] or "no candidate")
        alone = False
        while len(sources) > bool(prior):
            # The final module is the proof, so arms are not checked twice.
            wider = portfolio.join(sources,names,output,listed)
            try:
                rows = decide(wider)
            except ValueError as error:
                log.append(f"{len(sources)} arms: {str(error)[:160]}")
                rows = None
                bad = [len(sources)-1]
                if not alone:
                    # Find the arms that fail alone. Drop the last one if none does.
                    why = {i:proved(sources[i],folder,2*seconds) for i in range(bool(prior),len(sources))}
                    log.extend(f"{names[i]}: {w}" for i,w in why.items() if w)
                    bad, alone = [i for i,w in why.items() if w] or bad, True
                for i in reversed(bad):
                    for part in (sources,names,detail): part.pop(i)
                continue
            joined = wider
            break
        if not sources:
            raise ValueError("; ".join(log)[-600:])
        if rows is None:
            rows = decide(joined)
    # Lean does not read the ELF. Compare every selected instruction with it.
    portfolio.authenticate(raw,joined,entry,len(sources)-1)
    best = [d["certificate"] for d in detail]
    kind = next((c for c in best if not c.startswith("total restricted-")),best[0])
    return joined, dict(certificate=kind,arms=detail,training=dict(states=len(states),prior=first,joined=sum(rows)),
                        log=log,wall_ms=round(1000*(time.monotonic()-start)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--address",type=lambda n:int(n,0),help="default: ELF entry")
    p.add_argument("--samples",type=int,default=200)
    p.add_argument("--seed",type=int,default=101,help="audit the result with a different seed")
    p.add_argument("--seconds",type=int,default=120,help="limit for each preview screen and each Lean check")
    p.add_argument("--report",type=Path)
    a = p.parse_args()
    if a.output.suffix != ".lean" or not re.fullmatch("[A-Z][A-Za-z0-9_]*",a.output.stem):
        raise ValueError("output must be a capitalized .lean module")
    subprocess.run(["lake","build","RV2Lean.Counted"],cwd=ROOT,check=True,stdout=sys.stderr)
    raw = a.elf.read_bytes()
    entry = a.address if a.address is not None else int.from_bytes(raw[24:28],"little")
    good,_,_ = admission.collect(admission.Program(raw),entry,seed=a.seed,samples=a.samples,controls=0)
    result = build(raw,a.output.stem,entry,good,a.output,seconds=a.seconds)
    if a.report: a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(f"checked {a.output} ({result['certificate']}, {result['paths']} sampled paths)")


if __name__ == "__main__":
    try:
        main()
    except (ValueError,OSError,subprocess.CalledProcessError) as error:
        sys.exit(f"rv2lean: {error}")
