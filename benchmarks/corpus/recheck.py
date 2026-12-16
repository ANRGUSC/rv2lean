"""Counterbalanced Lean environment reuse study on byte-identical generated certificates."""
import csv
from hashlib import sha256
import os
import re
import sys
from paired import HERE, ROOT, inputs

sys.path.insert(0,str(ROOT/"tools"))
from budget import measure
from fast import prepare


def main():
    name = "speed-before"
    folder = HERE/"build"/"paired"/name
    with (HERE/(name+".csv")).open() as stream:
        winners = {(r["project"],r["symbol"]):r for r in csv.DictReader(stream) if int(r["winner"])}
    proofs = []
    # Restrict the ablation to one common header. Selection uses hashes only.
    for x in sorted(inputs(),key=lambda x:x["sha256"]):
        winner = winners.get((x["project"],x["symbol"]))
        if not winner:
            continue
        proof = folder/("Case"+x["sha256"][:16]+".lean")
        code = proof.read_bytes()
        if sha256(code).hexdigest()!=winner["digest"]:
            raise ValueError("certificate changed")
        if b"\nimport RV2Lean.Inputs\n" in code:
            proofs.append(proof)
        if len(proofs)==32:
            break
    if len(proofs)!=32:
        raise ValueError("expected 32 inputs")
    lean,path = prepare(ROOT)
    env = {**os.environ,"LEAN_PATH":path}
    results = []
    for block in range(4):
        cases = proofs[8*block:8*(block+1)]
        for batch in ([False,True] if block%2==0 else [True,False]):
            for group in ([cases] if batch else [[p] for p in cases]):
                cmd = [lean,"-j1","-DwarningAsError=true"]
                if batch:
                    cmd += ["--run",ROOT/"tools/Batch.lean"]
                log = folder/f"recheck-{int(batch)}-{group[0].stem}.log"
                stats = measure(cmd+group,log,240,env=env)
                if stats["exit"] or (batch and not all(
                        re.search(rf"^verified {i} [0-9]+$",log.read_text(),re.M) for i in range(len(group)))):
                    raise ValueError(f"verification failed, inspect {log}")
                results.append(dict(block=block,batch=int(batch),files=" ".join(p.stem for p in group),
                                    **stats))
            print(block,batch,sum(r["wall_ms"] for r in results if r["block"]==block and
                                   r["batch"]==batch),flush=True)
    with (HERE/"speed-recheck.csv").open("w") as stream:
        w = csv.DictWriter(stream,results[0].keys(),lineterminator="\n")
        w.writeheader()
        w.writerows(results)


if __name__=="__main__":
    main()
