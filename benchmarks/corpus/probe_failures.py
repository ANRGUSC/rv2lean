"""Count concrete probe stops for development misses. This cannot establish any proof."""
from collections import Counter
import csv
from pathlib import Path
import sys
from types import SimpleNamespace

from compare_speed import key, read, save
from paired import ROOT, HERE, inputs

sys.path.insert(0,str(ROOT/"tools"))
from fast import decode
from firmware import select
from lift import Insn
from probe import proposals
from sparse import search_graph


def instructions(words,driver):
    for w in words:
        hint = decode(int(w))
        yield Insn(*hint) if hint else None


def diagnose(x,mode):
    report = dict(sparse=True,expanded=True,focus=True,refine=True,rescue=mode,bytes_mode=True)
    options = SimpleNamespace(symbol=None,address=x["address"],size=x["bytes"],auto=True,
                              include=[],target=[],explore=True,sparse=True,esp32_c3=False)
    span,_ = select(Path(x["elf"]).read_bytes(),options,report)
    indirect = {int(k,0):tuple(int(v,0) for v in ([vs] if isinstance(vs,str) else vs))
                for k,vs in report["indirect"].items()}
    refused = {int(k,0):v for k,v in report["refused"].items()}
    graph = search_graph(span,report,indirect,refused,instructions)
    stops = Counter()
    plans = proposals(graph,report,262144 if mode=="wide" else 65536,record=True,stops=stops)
    return graph,plans,stops


def main():
    cases = {key(x):x for x in inputs()}
    with (HERE/"frontier.csv").open() as stream:
        conditional = {key(r) for r in csv.DictReader(stream) if r["status"]=="conditional"}
    rows = []
    for r in read("recovery"):
        if r["tier"]=="extended" or r["status"]=="total":
            continue
        x = cases[key(r)]
        graph,plans,stops = diagnose(x,r["tier"])
        for (reason,pc),count in stops.most_common():
            rows.append(dict(project=x["project"],symbol=x["symbol"],tier=r["tier"],
                              conditional=int(key(x) in conditional),graph=len(graph.pc),
                              returning=len(plans),reason=reason,pc=hex(pc),count=count))
    save("probes",rows)


if __name__=="__main__":
    main()
