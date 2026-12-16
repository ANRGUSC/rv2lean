"""Check large generated sparse modules in declaration order.

Each olean is created by the current Lean in a fresh private directory.
Nothing is loaded from a previous invocation. The delivered file remains
ordinary Lean and contains the complete concatenated proof.
"""
from hashlib import file_digest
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


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream,"sha256").digest()


class PrefixChecker:
    """One private search, one compiler and environment, no persistent cache.

    Only a contiguous, previously successful prefix is reusable. A change to
    any earlier declaration invalidates the entire suffix, even if its source
    happens to be identical. Always recheck the final witness module.
    """
    def __init__(self,cmd,cwd,parent,limit=128000):
        self.folder = Path(parent).resolve()/"parts"
        self.folder.mkdir()
        self.env = dict(os.environ)
        self.env["LEAN_PATH"] = str(self.folder)+os.pathsep+self.env.get("LEAN_PATH","")
        self.cmd,self.cwd,self.limit = tuple(cmd),cwd,limit
        self.prefix = []
        self.hits = 0

    def check(self,src):
        parts = list(chunks(src,self.limit))
        for i,code in enumerate(parts):
            path = self.folder/f"RVPart{i}.lean"
            obj = path.with_suffix(".olean")
            reusable = i+1<len(parts)
            if (reusable and i<len(self.prefix) and self.prefix[i][0]==code
                    and obj.is_file() and self.prefix[i][1]==digest(obj)):
                self.hits += 1
                continue
            del self.prefix[i:]
            obj.unlink(missing_ok=True)
            path.write_text(code)
            trial = subprocess.run([*self.cmd,"-R",self.folder,"-o",obj,path],
                                   cwd=self.cwd,env=self.env,capture_output=True,text=True)
            if trial.returncode:
                return trial
            if reusable:
                self.prefix.append((code,digest(obj)))
        return trial


def check(cmd,src,cwd,limit=128000):
    with TemporaryDirectory(dir=os.environ.get("RV2LEAN_SCRATCH")) as tmp:
        return PrefixChecker(cmd,cwd,tmp,limit).check(src)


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
