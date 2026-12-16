"""Check large generated sparse modules in declaration order.

Each olean is created by the current Lean in a fresh private directory.
Nothing is loaded from a previous invocation. The delivered file remains
ordinary Lean and contains the complete concatenated proof.
"""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def chunks(src,limit):
    header = re.match(r"(?s).*?\nimport RV2Lean\.Counted\n(\nopen Machine.RiscV RV2Lean\n"
                      r"namespace (\w+)\nset_option maxRecDepth \d+\nset_option maxHeartbeats \d+\n)",src)
    if not header or not src.endswith("end "+header[2]+"\n"):
        raise ValueError("expected generated sparse module")
    # Only cut between complete, top-level declarations. No parsing or
    # rewriting of theorem statements, proof terms or witness expressions.
    cuts = [0]
    for m in re.finditer(r"(?m)^def (?:helper_|body_|block_|loop_|structured )",src):
        if m.start()-cuts[-1]>=limit:
            cuts.append(m.start())
    cuts.append(len(src))
    for i,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
        prefix = f"import RVPart{i-1}\n"+header[1] if i else ""
        suffix = "end "+header[2]+"\n" if hi<len(src) else ""
        yield prefix+src[lo:hi]+suffix


def check(cmd,src,cwd,limit=128000):
    with TemporaryDirectory(dir=os.environ.get("RV2LEAN_SCRATCH")) as tmp:
        folder = Path(tmp).resolve()
        env = dict(os.environ)
        env["LEAN_PATH"] = str(folder)+os.pathsep+env.get("LEAN_PATH","")
        for i,code in enumerate(chunks(src,limit)):
            path = folder/f"RVPart{i}.lean"
            path.write_text(code)
            trial = subprocess.run([*cmd,"-R",folder,"-o",path.with_suffix(".olean"),path],
                                   cwd=cwd,env=env,capture_output=True,text=True)
            if trial.returncode:
                return trial
        return trial


if __name__=="__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("proof",type=Path)
    p.add_argument("--limit",type=int,default=128000)
    args = p.parse_args()
    r = check(["lean","-DwarningAsError=true","-j1","-s131072"],args.proof.read_text(),Path.cwd(),args.limit)
    if r.returncode:
        print(r.stdout+r.stderr)
        r.check_returncode()
