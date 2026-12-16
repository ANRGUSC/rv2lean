"""Close a sparse caller over same-ELF implementations and check the combined proof."""
import argparse
from hashlib import sha256
import io
from pathlib import Path
import re
import subprocess
import tempfile
from types import SimpleNamespace

from elftools.elf.elffile import ELFFile

from deep import callback_candidates
from fast import decode
from firmware import Symbols, require, select
from inputs import explored
from lift import ROOT, generate


def component(raw,entry,name,caller,*,forward=False):
    options = SimpleNamespace(symbol=None,address=entry,size=None,auto=True,include=[],target=[],
                              explore=caller,sparse=caller,esp32_c3=False,idf_app=None)
    report = dict(open_calls=True,sparse=True,expanded=True) if caller else dict(export_contract=True)
    if forward:
        report["_samples"] = {}  # precise sub-word forwarding across component boundaries
    span,_ = select(raw,options,report)
    src = generate(raw,name,False,False,report=report,selection=span,auto=True)
    require("def summary " in src if caller else "def contract " in src,"cannot generate "+name)
    return re.sub(r"^import .*\n","",src,flags=re.M),report


def compose(raw,symbol,bindings,name):
    elf = ELFFile(io.BytesIO(raw))
    symbols = Symbols(elf)
    entry,_ = symbols.select(symbol)
    caller,report = component(raw,entry,"Caller",True)
    pcs = [int(x,0) for x in report["sparse_selection"]["addresses"]]
    sites = {int(x,0) for x in report["flow"]["callbacks"]}
    require(sites,"no callback sites")
    targets = {}
    for item in bindings:
        addr,_,callee = item.partition("=")
        pc = int(addr,0)
        require(pc in sites and pc not in targets,"unknown or duplicate site")
        targets[pc] = symbols.select(callee)[0]
    if sites!=targets.keys():
        choices = callback_candidates(elf,symbols,entry)
        require(len(choices)==1,"ambiguous or missing helper, supply --bind PC=SYMBOL")
        for pc in sites:
            targets.setdefault(pc,choices[0])
    # Emit one parameterized proof for each distinct helper, irrespective
    # of how many sites refer to it. Every JALR retains its target guard.
    helpers = {}
    lo,hi = min(pcs),max(pcs)+4
    definitions = []
    for target in sorted(set(targets.values())):
        label = f"Helper{len(helpers)}"
        helpers[target] = label
        part,info = component(raw,target,label,False)
        definitions.append(part)
        lo = min(lo,int(info["selection"]["start"],0))
        hi = max(hi,int(info["selection"]["end"],0))
    segments = [p for p in elf.iter_segments() if p["p_type"]=="PT_LOAD" and p["p_flags"]==5 and
                p["p_vaddr"]<=lo and hi<=p["p_vaddr"]+p["p_filesz"]]
    require(len(segments)==1,"need one file-backed executable segment")
    segment = segments[0]
    base = segment["p_vaddr"]
    text = segment.data()[lo-base:hi-base]
    cells = ",\n    ".join("("+", ".join(map(hex,text[i:i+4]))+")" for i in range(0,len(text),4))
    code = f"""-- ELF SHA-256 {sha256(raw).hexdigest()}
import RV2Lean.Link
import RV2Lean.Counted
open Machine.RiscV RV2Lean
namespace {name}
""" + caller+"\n".join(definitions)+f"""
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
def image : Image where
  base := {lo:#x}
  entry := {entry:#x}
  text := [
    {cells} ]

"""
    for label in helpers.values():
        code += f"""def cb{label} : Flow.Callback (machine image) :=
  Flow.Callback.loaded {label}.image image (by decide +kernel) (by decide) {label}.contract
"""
    default = helpers[min(helpers)]
    resolver = "cb"+default
    args = [256,768,8,4,2,1,3,5]
    for pc,target in sorted(targets.items()):
        label = helpers[target]
        if label!=default:
            resolver = f"if site = {pc:#x} then cb{label} else {resolver}"
        op,(_,rs,off) = decode(int.from_bytes(text[pc-lo:pc-lo+4],"little"))
        require(op=="jalr","unsupported callback instruction")
        if 10<=rs<18:
            args[rs-10] = (target-off)&0xffffffff
    binder = "site" if len(helpers)>1 else "_site"
    code += f"""
def linked : Sparse.Linked Caller.image :=
  Sparse.Linked.loaded Caller.image image (by decide +kernel) (fun {binder} => {resolver})

def structured := Caller.structured linked
def layoutCheck : Flow.Layout.Cert structured := Caller.layoutCheck linked
def accepts (l : Flow.Layout) := layoutCheck.accepts l
theorem structured_sound : Flow.Sound (machine image) image.entry 0 0 structured :=
  Caller.structured_sound linked
end {name}
"""
    return explored(code,name,dict(args=args,fields=[])),targets,report["flow"]["blocked"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--symbol",required=True)
    p.add_argument("--bind",action="append",default=[],metavar="PC=SYMBOL")
    args = p.parse_args()
    name = args.output.stem
    require(re.fullmatch(r"[A-Z][A-Za-z0-9_]*",name) and args.output.suffix==".lean"
            and args.output.resolve()!=args.elf.resolve(),"need distinct Capitalized.lean output")
    subprocess.run(["lake","build","RV2Lean.Counted","RV2Lean.Link"],cwd=ROOT,check=True)
    code,targets,cuts = compose(args.elf.read_bytes(),args.symbol,args.bind,name)
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        path = Path(folder)/(name+".lean")
        path.write_text(code)
        subprocess.run(["lake","env","lean","-DwarningAsError=true",path],cwd=ROOT,check=True)
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(code)
    print(f"verified {args.output}, {len(cuts)} explicit refusals, guarded targets {targets}")


if __name__=="__main__":
    main()
