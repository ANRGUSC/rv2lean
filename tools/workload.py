#!/usr/bin/env python3
"""Propose a certificate from many sampled executions in place of one probe.

Restricted summaries usually keep the instructions of a single returning probe.
Here the selection is the union of the paths in a sampled workload, and the
descriptors are the union of the words those paths needed. Both are hints. Lean
checks the bytes, the omitted edges, the witness, the frame and totality as for
every other certificate.
"""
import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
import admission
import budget
import firmware
import lift
import probe
import sparse
from inputs import explored
from widen import decoded

FIELDS = 96


def graph(raw, entry, size=None):
    info = {}
    args = SimpleNamespace(symbol=None,address=entry,size=size,auto=True,include=[],target=[],explore=True,
                           sparse=True,esp32_c3=False,idf_app=None)
    span,_ = firmware.select(raw,args,info)
    targets = {int(k,0):tuple(int(z,0) for z in ([v] if isinstance(v,str) else v)) for k,v in info["indirect"].items()}
    found = sparse.search_graph(span,info.copy(),targets,{int(k,0):v for k,v in info["refused"].items()},decoded)
    return info, span, found


def traces(program, found, states, steps):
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
            trail, last = [], [None]
            def observe(pc,ins,reg,mem):
                trail.append((pc,last[0],tuple(reg)))
                last[0] = pc
            plan = probe.search(found,tuple(s["start"][10:18]),0,patches,steps,record=True,sp=admission.SP,
                                field_limit=FIELDS if not k else probe.SIZE,visit=observe)
            if not plan:
                if k: continue
                break
            if not k:
                plans.append(dict(plan,weight=len(group)))
            # Consecutive rows of one PC must come from the same execution.
            for pc,before,reg in trail:
                if len(samples[pc]) < 1024:
                    samples[pc].append(reg)
                    incoming[pc].append(before)
    return plans, samples, incoming


def descriptors(plans, program):
    """Order shared words first. Drop addresses that only name a sampled object."""
    votes = Counter()
    for plan in plans:
        for f in plan["fields"]:
            if re.fullmatch("0x[0-9a-f]+",f) and not any(
                    lo <= int(f,0) < hi for lo,hi in program.read if hi <= admission.ARENA):
                continue
            votes[f] += plan["weight"]
    return [f for f,_ in sorted(votes.items(),key=lambda x:(-x[1],len(x[0]),x[0]))][:FIELDS]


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
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        candidate = Path(folder)/"Candidate.lean"
        cmd = ["lake","env","lean","-DwarningAsError=true",str(candidate)]
        for config,attempts,n in candidates(raw,name,entry,states,size=size,steps=steps):
            if config is None:
                log.append(f"{n} paths: {attempts}")
                continue
            try:
                attempts = budget.screen(config,attempts,candidate,cmd) if "_preview" in config else attempts
            except ValueError as error:
                log.append(f"{n} paths: {error}")
                continue
            for kind,code,plan in attempts[:2]:
                candidate.write_text(code)
                try:
                    trial = subprocess.run(cmd[:-1]+["-j1","-M6144","-s65536",cmd[-1]],cwd=ROOT,
                                           capture_output=True,text=True,timeout=seconds)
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


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--address",type=lambda n:int(n,0),help="default: ELF entry")
    p.add_argument("--samples",type=int,default=200)
    p.add_argument("--seed",type=int,default=101,help="audit the result with a different seed")
    p.add_argument("--seconds",type=int,default=120,help="limit for each Lean check")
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
