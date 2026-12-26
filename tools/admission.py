#!/usr/bin/env python3
"""Measure how much of a sampled workload a generated certificate admits.

A total summary quantifies over the inputs satisfying `entryConditions`. This
audit estimates how often inputs on which the linked code behaves well satisfy
that predicate. The sampler and the emulator are untrusted and produce no
theorem. Lean proves that the evaluated predicate is the generated one.
"""
import argparse
from collections import Counter
import hashlib
import io
import json
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

from elftools.elf.elffile import ELFFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"tools"))
from fast import decode

MASK = 2**32-1
RAM = 1 << 20
ARENA, OBJECTS, OBJECT = 0x80000, 16, 512
SP, STACK, INCOMING = 0xF0000, 1 << 14, 64
# The emulated caller. Aligned, outside every linked image and not 0.
CALLER = 0xFFFFFFF0
SAVED = (2,3,4,8,9,*range(18,28))
SIGN = 1 << 31
WIDTH = dict(lb=1,lbu=1,lh=2,lhu=2,lw=4,sb=1,sh=2,sw=4)
BRANCH = {"beq","bne","blt","bge","bltu","bgeu"}


def s32(x):
    return x-(1 << 32) if x & SIGN else x


def compute(op, x, y):
    """RV32IM register results. Written separately from the producer's probe."""
    if op in ("add","addi"): return x+y
    if op == "sub": return x-y
    if op in ("xor","xori"): return x ^ (y & MASK)
    if op in ("or","ori"): return x | (y & MASK)
    if op in ("and","andi"): return x & (y & MASK)
    if op in ("sll","slli"): return x << (y & 31)
    if op in ("srl","srli"): return x >> (y & 31)
    if op in ("sra","srai"): return s32(x) >> (y & 31)
    if op in ("slt","slti"): return int(s32(x) < s32(y & MASK))
    if op in ("sltu","sltiu"): return int(x < (y & MASK))
    if op == "mul": return x*y
    if op == "mulh": return s32(x)*s32(y) >> 32
    if op == "mulhsu": return s32(x)*y >> 32
    if op == "mulhu": return x*y >> 32
    if op == "divu": return x//y if y else MASK
    if op == "remu": return x % y if y else x
    a, b = s32(x), s32(y)
    if op == "div": return -1 if not b else abs(a)//abs(b)*(1 if (a < 0) == (b < 0) else -1)
    if op == "rem": return a if not b else abs(a) % abs(b)*(-1 if a < 0 else 1)
    raise ValueError("unsupported instruction "+op)


class Program:
    """Linked code plus its initialized data, placed at the linked addresses."""

    def __init__(self, raw):
        elf = ELFFile(io.BytesIO(raw))
        self.base = bytearray(RAM)
        self.code, self.read, self.write = {}, [(ARENA,ARENA+OBJECTS*OBJECT),(SP-STACK,SP+INCOMING)], []
        self.write += self.read
        for p in elf.iter_segments():
            if p["p_type"] != "PT_LOAD" or not p["p_memsz"]:
                continue
            lo, hi = p["p_vaddr"], p["p_vaddr"]+p["p_memsz"]
            if hi > ARENA:
                raise ValueError("linked image overlaps the sampled objects")
            data = p.data()
            if p["p_flags"] & 1:
                self.code.update((lo+i,int.from_bytes(data[i:i+4],"little")) for i in range(0,len(data)&~3,4))
            else:
                self.base[lo:lo+len(data)] = data
                self.read.append((lo,hi))
                if p["p_flags"] & 2:
                    self.write.append((lo,hi))
        self.ops = {}

    def run(self, entry, regs, mem, steps):
        """Return an outcome with the visited edges and initial-memory reads.

        `return` needs natural alignment and accesses inside the stack, the
        sampled objects or linked data. `fault` also fails in the Lean machine.
        `violation` is a disallowed access that the flat Lean RAM would permit.
        `null` reaches address 0. That is the return sentinel of the Lean
        machine, so this needs a separate control. The caller's address here is
        `CALLER`, whatever `regs` holds for ra. A `ret` to 0 is therefore seen
        as a null transfer too, for example `mv ra, a1; ret` with a1 = 0.
        """
        x = list(regs)
        x[1] = CALLER
        written, reads, seen, edges = set(), {}, set(), set()
        pc = at = entry
        def done(status, why="", at=None):
            return dict(status=status,why=why,at=at,steps=n,reads=list(reads),pcs=seen,edges=edges,regs=x,mem=mem)
        n = 0
        while n < steps:
            if pc == 0:
                return done("null","transfer through a null pointer",at)
            if pc == CALLER:
                if x[0] or any(x[i] != regs[i] for i in SAVED):
                    return done("fault","ABI frame")
                return done("return")
            ins = self.ops.get(pc)
            if ins is None:
                if pc not in self.code:
                    return done("fault","transfer outside code",pc)
                ins = self.ops[pc] = decode(self.code[pc])
                if ins is None or ins[0] in ("fence","ecall","ebreak"):
                    self.ops.pop(pc)
                    return done("fault","unsupported instruction",pc)
            n += 1
            at = pc
            seen.add(pc)
            op, a = ins
            after = pc+4
            if op in BRANCH:
                u, v = x[a[0]], x[a[1]]
                if op in ("blt","bge"): u, v = s32(u), s32(v)
                if {"beq":u==v,"bne":u!=v,"blt":u<v,"bge":u>=v,"bltu":u<v,"bgeu":u>=v}[op]:
                    after = pc+a[2] & MASK
                edges.add((pc,after))
            elif op in WIDTH:
                load = op[0] == "l"
                k = WIDTH[op]
                p = x[a[1] if load else a[0]]+a[2] & MASK
                if p+k > RAM:
                    return done("fault","access outside RAM",pc)
                if p % k or not any(lo <= p and p+k <= hi for lo,hi in (self.read if load else self.write)):
                    return done("violation","unaligned" if p % k else "access outside live objects",pc)
                if load:
                    v = int.from_bytes(mem[p:p+k],"little")
                    if op in ("lb","lh") and v >> (8*k-1): v -= 1 << 8*k
                    if a[0]: x[a[0]] = v & MASK
                    if not all(q in written for q in range(p,p+k)): reads[p] = None
                else:
                    mem[p:p+k] = (x[a[1]] & (1 << 8*k)-1).to_bytes(k,"little")
                    written.update(range(p,p+k))
            else:
                if op == "jal": v, after = pc+4, pc+a[1] & MASK
                elif op == "jalr":
                    v, after = pc+4, x[a[1]]+a[2] & 0xfffffffe
                    if after not in (0,CALLER): edges.add((pc,after))
                elif op == "lui": v = a[1] << 12
                elif op == "auipc": v = pc+(a[1] << 12)
                else: v = compute(op,x[a[1]],a[2] if op.endswith("i") or op == "sltiu" else x[a[2]])
                if a[0]: x[a[0]] = v & MASK
            pc = after
        return done("long","step limit",pc)


class Sampler:
    """Linked objects, counts and strings, with no knowledge of the function."""

    def __init__(self, seed):
        self.r = random.Random(seed)
        self.pool = [self.object(k) for k in ("struct","struct","struct","small","bytes","text","zero") for _ in range(32)]

    def pointer(self):
        p = ARENA+OBJECT*self.r.randrange(OBJECTS)
        return p if self.r.random() < .8 else p+4*self.r.randrange(OBJECT//8)

    def word(self):
        r, u = self.r, self.r.random()
        if u < .35: return self.pointer()
        if u < .65: return r.randrange(33)
        if u < .80: return 0
        if u < .85: return r.choice((1,MASK,SIGN,SIGN-1,255,65535))
        return r.getrandbits(32)

    def object(self, kind):
        r = self.r
        if kind == "zero": return bytes(OBJECT)
        if kind == "bytes": return r.randbytes(OBJECT)
        if kind == "text":
            text = bytes(r.choice(b"abcdefgz 0129_-./=\"[]{}\n") for _ in range(OBJECT))
            n = r.randrange(OBJECT)
            return text[:n]+bytes(OBJECT-n)
        words = [r.randrange(33) if kind == "small" else self.word() for _ in range(OBJECT//4)]
        return struct.pack(f"<{len(words)}I",*words)

    def state(self):
        r = self.r
        regs = [r.getrandbits(32) for _ in range(32)]
        regs[0], regs[1], regs[2] = 0, 0, SP
        def argument():
            return self.pointer() if r.random() < .5 else self.word()
        regs[10:18] = [argument() for _ in range(8)]
        arena = b"".join(r.choices(self.pool,k=OBJECTS))
        return regs, arena, struct.pack(f"<{INCOMING//4}I",*[argument() for _ in range(INCOMING//4)])


def collect(program, entry, *, seed=0, samples=200, attempts=4000, steps=2048, controls=20, memory=True):
    """Draw a fixed sequence. No wall-clock limit, so a seed fixes the sample."""
    source, counts = Sampler(seed), Counter()
    good, bad, null = [], [], []
    for _ in range(attempts):
        if len(good) >= samples:
            break
        regs, arena, stack = source.state()
        mem = bytearray(program.base)
        mem[ARENA:ARENA+len(arena)] = arena
        mem[SP:SP+len(stack)] = stack
        out = program.run(entry,regs,mem,steps)
        counts[out["status"]] += 1
        out.update(start=regs,arena=arena,stack=stack)
        if not memory: del out["mem"]
        if out["status"] == "return": good.append(out)
        elif out["status"] == "fault" and len(bad) < controls: bad.append(out)
        elif out["status"] == "null" and len(null) < controls: null.append(out)
    return good, bad+null, dict(counts)


DRIVER = """import {module}
import RV2Lean.Admission
open Machine.RiscV RV2Lean RV2Lean.Flow RV2Lean.Flow.Layout
namespace AdmissionCheck

def decideEntry (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte) : Bool :=
  admitted {name}.accepts ({fields}) r n bytes

/-- The evaluated question is the predicate exported by the certificate. -/
theorem faithful (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte) :
    decideEntry r n bytes = true ↔ {name}.entryConditions {state} :=
  {proof}

/-- The certificate already proves a return for every observable state. -/
theorem observable (v : Values) (h : {name}.layoutCheck.Observable v) :
    ∃ w, {name}.structured v = some (w,false) ∧
      Total ({machine}) (v.atPC {name}.image.entry) (w.get 10) w.ram w.log := by
  obtain ⟨w,run,ok,_⟩ := {name}.layoutCheck.observable_total {name}.structured_sound v h
  exact ⟨w,run,ok⟩

def u32 (b : ByteArray) (i : Nat) : Nat :=
  (b.get! i).toNat + 256*(b.get! (i+1)).toNat + 65536*(b.get! (i+2)).toNat + 16777216*(b.get! (i+3)).toNat

end AdmissionCheck
open AdmissionCheck in
def main (args : List String) : IO Unit := do
  let base ← IO.FS.readBinFile args[0]!
  let data ← IO.FS.readBinFile args[1]!
  let out ← IO.getStdout
  let mut at_ := 0
  let mut ram := base
  while at_ < data.size do
    let start := at_
    let r : Reg → Nat := fun i => u32 data (start+4*i.val)
    let count := u32 data (start+128)
    let reads := (List.range count).map fun j => u32 data (start+132+4*j)
    at_ := start+132+4*count
    ram := data.copySlice at_ ram {arena} {arena_size}
    at_ := at_+{arena_size}
    ram := data.copySlice at_ ram {sp} {incoming}
    at_ := at_+{incoming}
    let now := ram
    let bytes : Nat → Byte := fun i => ⟨(now.get! i).toNat % 256, Nat.mod_lt _ (by decide)⟩
    let entry := decideEntry r {ram} bytes
    let wide := entry || {name}.accepts (exposed reads r {ram} bytes)
    out.putStrLn s!"{{entry}} {{wide}}"
    out.flush
"""


JOINED = """import {name}
import RV2Lean.Joined
open Machine.RiscV RV2Lean RV2Lean.Flow RV2Lean.Flow.Layout
namespace AdmissionCheck

/-- Without extra words this is the union of the published descriptor domains. -/
def decideEntry (lists : List (List Nat)) (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte) : Bool :=
  Arm.member {name}.arms lists r n bytes

/-- Every reported state lies in the exported domain. The converse is not
    claimed, because the domain asks for some list and only two are tried. -/
theorem faithful (lists : List (List Nat)) (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte)
    (h : decideEntry lists r n bytes = true) : {name}.entryConditions (dense r n bytes) :=
  Arm.member_sound {name}.arms lists r n bytes h
"""


LINKS = 64  # nodes to look ahead in a list, beyond the words that a run read


def offsets(code):
    """Link offsets of the list measures in a certificate."""
    return sorted({int(x) for x in re.findall(r"Measure\.chain \d+ \((-?\d+)\)",code)})


def words(code):
    """Lean text proposing which initial words to observe: every byte read, and
    the rest of each list whose length is a loop measure."""
    every = "ps ++ ps.flatMap fun p => [p+1,p+2,p+3]"
    offs = offsets(code)
    if not offs:
        return "", f"let ps := reads; {every}"
    return f"""def follow (word : Nat → Nat) (off : Int) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p =>
    let q := word p
    let next := addImm q off
    if q = 0 ∨ next+4 > {RAM} then [] else next :: follow word off n next

def lists (word : Nat → Nat) (reads : List Nat) : List Nat :=
  ([{", ".join(map(str,offs))}] : List Int).foldl (fun ps off => (ps ++ ps.flatMap (follow word off {LINKS})).eraseDups) reads

""", f"let ps := lists (sample bytes {{ram}}) reads; {every}"


def joined(code):
    """The namespace of a joined certificate, or None for a single one."""
    found = re.search(r"^-- Joined certificate: \d+ arms?\nnamespace ([A-Z][A-Za-z0-9_]*)$",code,re.M)
    return found and found[1]


def axioms(log, name):
    """The printed dependencies of every joined theorem, and nothing else."""
    found = dict(re.findall(rf"'{name}\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log))
    used = {x.strip() for deps in found.values() for x in deps.split(",") if x.strip()}
    if not {"preserve","tested","retain","domain_inhabited","transform_correct","transform_frame"} <= found.keys():
        raise ValueError("incomplete joined certificate")
    if not used <= {"propext","Classical.choice","Quot.sound"}:
        raise ValueError("unexpected axioms "+", ".join(sorted(used)))


def refusals(code):
    """Refused addresses of each arm. A state is lost only when all arms lose it."""
    parts = re.split(r"^def image : ",code,flags=re.M)[1:] if joined(code) else [code]
    return [{int(x,0) for x in re.findall(r"Flow\.blocked (0x[0-9a-f]+|\d+)",part)} for part in parts]


def driver(code, name, parts=False):
    """Recognize the generated predicate forms. Refuse anything else."""
    if joined(code):
        if "def entryConditions (v : Flow.Values) := Flow.Arm.Covered arms v" not in code:
            raise ValueError("unsupported entry predicate")
        head, tail = DRIVER.split("def u32 ",1)
        helper, found = words(code)
        found = f"({found})"
        tail = tail.replace("decideEntry r {ram} bytes","decideEntry [] r {ram} bytes").replace(
            "{name}.accepts (exposed reads r {ram} bytes)",
            f"decideEntry [reads, {found}] r {{ram}} bytes")
        if parts:
            # Decide the first arm apart: its published and its observable domain.
            tail = tail.replace('out.putStrLn s!"{{entry}} {{wide}}"','out.putStrLn s!"{{firstArm [] r {ram} bytes}} '
                                '{{firstArm [reads] r {ram} bytes}} {{entry}} {{wide}}"')
            tail = ("""def firstArm (lists : List (List Nat)) (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte) : Bool :=
  Arm.member [{name}.arm0] lists r n bytes

def u32 """+tail)
        else:
            tail = "def u32 "+tail
        return (JOINED+"\n"+helper+tail).format(name=name,arena=ARENA,arena_size=OBJECTS*OBJECT,sp=SP,incoming=INCOMING,ram=RAM)
    if "def entryConditions (r : Reg → Nat) (n : Nat) := layoutCheck.domain.needs r n" in code:
        fields, state = "fun _ _ => []", "(dense r n bytes).regs (dense r n bytes).ram.length"
        proof = f"admitted_inputs_iff {name}.layoutCheck r n bytes"
    elif "def entryConditions (v : Flow.Values) := v.get 1 = 0 ∧ accepts (publicLayout v) = true" in code:
        state = "(dense r n bytes)"
        if "def publicLayout (v : Flow.Values) := Flow.Layout.observed fieldAddresses v" in code:
            fields = name+".fieldAddresses"
        elif "def publicLayout (v : Flow.Values) := Flow.Layout.observe (fieldAddresses v.regs) v" in code:
            fields = f"fun r _ => {name}.fieldAddresses r"
        else:
            raise ValueError("unsupported descriptor layout")
        proof = f"admitted_iff {name}.accepts _ r n bytes"
    else:
        raise ValueError("unsupported entry predicate")
    found = re.search(r"theorem transform_correct .*?Total \((.*?)\) \(v\.atPC",code,re.S)
    if not found:
        raise ValueError("no total summary")
    machine = found[1]
    for word in ("image","tick","rom","selected"):
        machine = re.sub(rf"(?<![\w.]){word}(?![\w.])",name+"."+word,machine)
    return DRIVER.format(module=name,name=name,fields=fields,state=state,proof=proof,machine=machine,
                         arena=ARENA,arena_size=OBJECTS*OBJECT,sp=SP,incoming=INCOMING,ram=RAM)


def environment(folder):
    env = json.loads(subprocess.check_output(["lake","env","python3","-c",
        "import json,os,shutil;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"],cwd=ROOT,text=True))
    return env[0],{**os.environ,"LEAN_PATH":f"{folder}{os.pathsep}{env[1]}"}


def packed(states):
    return b"".join(struct.pack(f"<33I{len(s['reads'])}I",*s["start"],len(s["reads"]),*s["reads"])+s["arena"]+s["stack"]
                    for s in states)


def evaluate(module, base, states, *, seconds=120, build_seconds=None, parts=False, olean=None):
    """Recheck the certificate, prove `faithful`, then decide every state.

    A row holds the published and the observable answer. With `parts`, a joined
    certificate gives both for its first arm and then for the whole. `olean` is a
    path: a first call stores the compiled module there and later ones reuse it.
    """
    code = module.read_text()
    name = joined(code) or re.search(r"^namespace ([A-Z][A-Za-z0-9_]*)$",code,re.M)[1]
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        lean, env = environment(folder)
        (folder/(name+".lean")).write_text(code)
        limits = ["-j1","-M6144","-s131072"]
        if olean and olean.exists():
            shutil.copyfile(olean,folder/(name+".olean"))
        else:
            try:
                built = subprocess.run([lean,*limits,"-DwarningAsError=true","-o",folder/(name+".olean"),folder/(name+".lean")],
                                       cwd=folder,env=env,capture_output=True,text=True,timeout=build_seconds)
            except subprocess.TimeoutExpired:
                raise ValueError("certificate check timed out") from None
            if built.returncode:
                raise ValueError("certificate does not check: "+(built.stdout+built.stderr)[:400])
            if joined(code):
                axioms(built.stdout,name)
            if olean:
                shutil.copyfile(folder/(name+".olean"),olean)
        (folder/"Check.lean").write_text(driver(code,name,parts))
        (folder/"base").write_bytes(base)
        (folder/"states").write_bytes(packed(states))
        with (folder/"out").open("wb") as out, (folder/"err").open("wb") as err:
            try:
                status = subprocess.run([lean,*limits,"--run",folder/"Check.lean",folder/"base",folder/"states"],
                                        cwd=folder,env=env,stdout=out,stderr=err,timeout=seconds).returncode
            except subprocess.TimeoutExpired:
                status = "timeout"
        text = (folder/"out").read_text()
        rows = [tuple(x == "true" for x in line.split()) for line in text[:text.rfind("\n")+1].splitlines()]
        if status and "excessive memory consumption" in text+(folder/"err").read_text():
            status = "memory"  # like the time limit, later states stay undecided
            rows = [r for r in rows if len(r) == (4 if parts else 2)]
        if status and status not in ("timeout","memory") or any(len(r) != (4 if parts else 2) for r in rows):
            raise ValueError("evaluator failed: "+(text+(folder/"err").read_text())[:600])
    return rows


def interval(k, n, z=1.96):
    """Wilson score interval under independent draws from the same sampler."""
    if not n: return [0,1]
    p, d = k/n, 1+z*z/n
    c, w = p+z*z/(2*n), z*(p*(1-p)/n+z*z/(4*n*n))**.5
    return [round(max(0,(c-w)/d),4),round(min(1,(c+w)/d),4)]


def summarize(good, bad, rows, refused):
    """Attribute every unadmitted run to one cause, in this order."""
    n = min(len(good),len(rows))
    causes, paths, blocked = Counter(), {}, Counter()
    all_edges, held, wide_edges = set(), set(), set()
    arms = [refused] if isinstance(refused,(set,frozenset)) else refused
    for s,(entry,wide) in zip(good,rows):
        key = frozenset(s["edges"])
        group = paths.setdefault(key,[0,0,0])
        group[0] += 1; group[1] += entry; group[2] += wide
        all_edges |= s["edges"]
        if entry: held |= s["edges"]
        if wide: wide_edges |= s["edges"]
        hits = set().union(*(s["pcs"] & arm for arm in arms)) if all(s["pcs"] & arm for arm in arms) else set()
        if entry: causes["admitted"] += 1
        elif wide: causes["unlisted memory word"] += 1
        elif hits:
            causes["refused path"] += 1
            blocked.update(hits)
        else: causes["checker precision"] += 1
    k, w = causes["admitted"], causes["admitted"]+causes["unlisted memory word"]
    mean = lambda j: round(sum(g[j]/g[0] for g in paths.values())/len(paths),4) if paths else None
    negatives = list(zip(bad,rows[len(good):]))
    faults = [r for s,r in negatives if s["status"] == "fault"]
    nulls = [r for s,r in negatives if s["status"] == "null"]
    return dict(evaluated=n,admitted=k,rate=round(k/n,4) if n else None,rate_95=interval(k,n),
                observable=w,observable_rate=round(w/n,4) if n else None,
                paths=len(paths),path_rate=mean(1),observable_path_rate=mean(2),
                paths_admitted=sum(g[1] > 0 for g in paths.values()),
                paths_observable=sum(g[2] > 0 for g in paths.values()),
                edges=len(all_edges),edges_admitted=len(held),edges_observable=len(wide_edges),
                causes=dict(causes),refused_sites={hex(p):c for p,c in blocked.most_common(8)},
                fault_controls=len(faults),fault_controls_admitted=sum(map(any,faults)),
                null_controls=len(nulls),null_controls_admitted=sum(map(any,nulls)))


def audit(elf, module, *, seed=0, samples=200, attempts=4000, steps=2048, seconds=120):
    raw, code = elf.read_bytes(), module.read_text()
    digest = hashlib.sha256(raw).hexdigest()
    if set(re.findall(r"ELF SHA-256 ([0-9a-f]{64})",code)) != {digest}:
        raise ValueError("certificate was generated from a different ELF")
    if raw[36:40] != bytes(4):
        raise ValueError("only RV32IM soft-float images are supported")
    entry = re.search(r"entry := (0x[0-9a-f]+|\d+)",code)
    if not entry:
        raise ValueError("no entry address in certificate")
    program = Program(raw)
    good, bad, counts = collect(program,int(entry[1],0),seed=seed,samples=samples,attempts=attempts,steps=steps)
    result = dict(elf_sha256=digest,certificate_sha256=hashlib.sha256(code.encode()).hexdigest(),
                  seed=seed,steps=steps,draws=counts)
    if not good and not bad:
        return dict(result,evaluated=0,rate=None,note="no sampled input returned or faulted")
    rows = evaluate(module,program.base,good+bad,seconds=seconds)
    return {**result,**summarize(good,bad,rows,refusals(code))}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("certificate",type=Path,help="module generated by rv2lean from this ELF")
    p.add_argument("--samples",type=int,default=200,help="cleanly returning inputs to evaluate")
    p.add_argument("--attempts",type=int,default=4000)
    p.add_argument("--steps",type=int,default=2048,help="longer runs are counted but not evaluated")
    p.add_argument("--seconds",type=int,default=120)
    p.add_argument("--seed",type=int,default=0)
    p.add_argument("--report",type=Path)
    a = p.parse_args()
    subprocess.run(["lake","build","RV2Lean.Admission","RV2Lean.Joined"],cwd=ROOT,check=True,stdout=sys.stderr)
    result = audit(a.elf,a.certificate,seed=a.seed,samples=a.samples,attempts=a.attempts,steps=a.steps,seconds=a.seconds)
    text = json.dumps(result,indent=2)+"\n"
    if a.report: a.report.write_text(text)
    print(text,end="")
    if result.get("fault_controls_admitted") or result.get("null_controls_admitted"):
        sys.exit("rv2lean: an admitted state does not return in the emulator")


if __name__ == "__main__":
    try:
        main()
    except (ValueError,OSError,subprocess.CalledProcessError) as error:
        sys.exit(f"rv2lean: {error}")
