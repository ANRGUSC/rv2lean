"""Uniform post-hoc nonvacuity audit for totals without an explicit witness.

This does not alter the primary certificates, specification, or coverage ledger.
"""
import csv
import hashlib
import json
import os
import re
import sys
from pathlib import Path

from heldout import inputs
from paired import ROOT
from check import HERE

sys.path.insert(0,str(ROOT/"tools"))
from budget import measure
from inputs import WITNESS

def main():
    cases={ (x["project"],x["symbol"]):x for x in heldout_cases()}
    folder=HERE/"build"/"heldout-inhabitation"
    folder.mkdir(exist_ok=False)
    results=[]
    for label in ("heldout-15","heldout-90","heldout-600"):
        if not (HERE/(label+".csv")).exists():
            continue
        with (HERE/(label+".csv")).open() as f:
            rows=list(csv.DictReader(f))
        for r in rows:
            if r["winner"]!="1" or r["method"]!="transform":
                continue
            x=cases[r["project"],r["symbol"]]
            name="Case"+x["sha256"][:16]
            source=HERE/"build"/label/(name+".lean")
            code=source.read_text()
            assert hashlib.sha256(code.encode()).hexdigest()==r["digest"]
            if "theorem domain_inhabited " in code:
                continue
            # Same shared 1 MiB register layout used by tools/inputs.py.
            # Prove existence without allocating/reducing the concrete RAM.
            end="end "+name
            assert code.count(end)==1
            extra=WITNESS+"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem audit_inhabited : ∃ v : Flow.Values, entryConditions v.regs v.ram.length := by
  refine ⟨⟨witnessRegs, List.replicate 1048576 0, []⟩, ?_⟩
  change entryConditions witnessRegs (List.replicate 1048576 (0 : Byte)).length
  rw [List.length_replicate]
  unfold entryConditions
  rv_domain_bounds witnessRegs
"""
            module=folder/(name+".lean")
            module.write_text(code.replace(end,extra+"\n"+end))
            stats=measure(["lake","env","lean","-j1","-M1600",module],module.with_suffix(".log"),30)
            status="inhabited" if stats["exit"]==0 and not stats["timeout"] else "unresolved"
            results.append(dict(project=x["project"],symbol=x["symbol"],source_arm=label,status=status,
                                **stats,source_digest=r["digest"],audit_digest=hashlib.sha256(module.read_bytes()).hexdigest()))
            print(len(results),x["project"],x["symbol"],status,flush=True)
    with (HERE/"heldout-inhabitation.csv").open("w") as f:
        w=csv.DictWriter(f,results[0].keys(),lineterminator="\n")
        w.writeheader()
        w.writerows(results)

heldout_cases=inputs
if __name__=="__main__":
    main()
