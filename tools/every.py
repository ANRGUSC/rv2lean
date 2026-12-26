"""Add the stricter return theorem to a finished certificate. Lean decides whether it holds."""
import re

IMPORT = "import RV2Lean.LeafReturn\n"


def leaf(code):
    """Guess whether only the final `ret` uses ra. A wrong guess fails in Lean."""
    ops = re.search(r"theorem checked .*?validate \[(.*?)\]\n",code,re.S)
    if not ops:
        return False
    for op in ops[1].split("."):
        words = re.findall(r"[a-z]+|\(?-?\d+\)?",op.strip(" ,()"))
        if not words or not words[0].isalpha():
            continue
        name, args = words[0], [int(a.strip("()")) for a in words[1:]]
        if name == "jalr":
            if args != [0,1,0]:
                return False
            continue
        regs = (args[:1] if name in ("lui","auipc","jal") else
                args[:3] if name in ("add","sub","sll","slt","sltu","xor","srl","sra","or","and",
                                     "mul","mulh","mulhsu","mulhu","div","divu","rem","remu") else args[:2])
        if 1 in regs:
            return False
    return True


def witness(code, checks, ns=""):
    """The layout of the certificate's own witness, and the lemma that turns it into a state."""
    regs, accepts = ns+"witnessRegs", ns+"accepts"
    if "def windows :" in code:
        return (f"(Flow.Layout.exposed {ns}windows.starts {regs} 1048576 {ns}witnessByte)",
                f"Return.inhabited_windows {ns}windows {ns}layoutCheck ({checks}) {regs} 1048576 {ns}witnessByte")
    if "def witnessMemory :" in code:
        return (f"({ns}witnessMemory.layout {ns}fieldAddresses {regs} 1048576)",
                f"Return.inhabited_pattern {accepts} ({checks}) {ns}witnessMemory {ns}fieldAddresses {regs} 1048576")
    if "def fieldAddresses" in code:
        return (f"(Flow.Layout.zeroFields ({ns}fieldAddresses {regs}) {regs} 1048576)",
                f"Return.inhabited_zero {accepts} ({checks}) {ns}fieldAddresses {regs} 1048576")
    return (f"(Flow.Layout.inputs {regs} 1048576)",
            f"Return.inhabited_inputs {accepts} ({checks}) {regs} 1048576")


def attach_joined(code, name):
    """Add the theorem to a joined module. Any arm may follow the caller's address."""
    head = code.index(f"\nnamespace {name}\nopen RV2Lean")
    end = code.index(f"\nend {name}\n",head)
    joined = code[head:end]
    order = re.search(r"^def arms : .*? := \[(.*?)\]$",joined,re.M)[1].split(", ")
    found = re.findall(r"^def (arm\d+) : Flow\.Arm (\S+) :=\n  ⟨(\w+)\.structured, .*?, (Sparse\.machine|machine) \w+\.image, ",joined,re.M)
    of = {arm:(ns,tick) for arm,_,ns,tick in found}
    if not of or set(order) - {a+x for a in of for x in ("","Listed")}:
        raise ValueError("unexpected joined module")
    entry = found[0][1]
    theorem = re.search(r"theorem transform_correct \(rom : Image\) (.*?)\n.*?covered_total rom (.*) v h$",joined,re.M|re.S)
    given, loaded = theorem[1], theorem[2]
    text = "\n"
    listing = lambda ns,tick: f"Return.{'listing' if tick=='machine' else 'sparseListing'} {ns}.image"
    for arm,(ns,tick) in of.items():
        proof = f"Return.listed {ns}.image (by decide)" if tick=="machine" else f"Return.sparseListed {ns}.image (by decide +kernel)"
        text += f"""theorem {arm}_reads : Return.Listed ({tick} {ns}.image) Return.im ({listing(ns,tick)}) :=
  {proof}
"""
    parts = ", ".join(f"⟨{a}, _, {a.removesuffix('Listed')}_reads⟩" for a in order)
    ns, tick = of[order[0]]
    start = code.index(f"\nnamespace {ns}\n")
    first = code[start:code.index(f"\nend {ns}\n",start)]
    checks = f"Return.keeps Return.im ({listing(ns,tick)}) {entry}"
    shown, lemma = witness(first,checks,ns+".")
    fields = (f"{ns}.fieldAddresses" if "def fieldAddresses : Flow.Layout.Descriptors" in first else
              f"(fun r _ => {ns}.fieldAddresses r)" if "def fieldAddresses" in first else "(fun _ _ => [])")
    text += f"""
def traced : List (Flow.Arm.Traced {entry}) := [{parts}]

/-- Some arm accepts some finite list of initial words, and on that arm every
    path ends in a jump to the address that the caller left in ra. -/
def callerConditions (v : Flow.Values) := Flow.Arm.Kept traced v

theorem caller_entry (v : Flow.Values) (h : callerConditions v) : entryConditions v :=
  Flow.Arm.Kept.covered h

/-- The function returns to every caller with the joined result. Memory differs
    between callers only in bytes that held the caller's address. -/
theorem returns_to_every_caller (rom : Image) {given}
    (v : Flow.Values) (h : callerConditions v) :
    ∃ saved : Nat → Bool, Return.ToEveryCaller (machine rom) 4 (v.atPC {entry})
      ((transform v).get 10) (transform v).ram (transform v).log saved ∧
      ∃ a ∈ traced, ∃ ps, saved = Return.leftover Return.im a.entries {entry} (Flow.Layout.observe ps v) :=
  Flow.Arm.kept_every_caller (as := traced) rom {loaded} v h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem caller_ok : {checks}
    {shown} = true := by
  decide +kernel

theorem every_caller_inhabited : ∃ v, callerConditions v := by
  obtain ⟨v,h,k⟩ := {lemma} rfl {ns}.witness_ok caller_ok
  exact ⟨v,Flow.Arm.kept_of_arm (as := traced) (a := ⟨arm0, _, arm0_reads⟩) (by simp [traced]) {fields} h k⟩
"""
    mark = re.search(r"^import .+\n",code,re.M)
    out = code[:end]+text+code[end:]+"".join(f"#print axioms {name}.{t}\n" for t in ("returns_to_every_caller","every_caller_inhabited"))
    return out[:mark.start()]+"import RV2Lean.JoinedReturn\n"+out[mark.start():]


def attach(code, name):
    """Return the module with `returns_to_every_caller` and how it was obtained.

    A leaf gets the theorem on the whole domain. Other code gets one more
    decidable premise, `callerConditions`, and a proof that some entry state
    satisfies both. Raise ValueError for a certificate without a total result.
    """
    end = f"end {name}\n"
    if not code.endswith(end):
        raise ValueError("unexpected module end")
    packed, sparse = "def image : C.Image" in code, "def image : Sparse.Code" in code
    tick = ("C.machine" if packed else "Sparse.machine" if sparse else "machine")+" image"
    isa, align = ("Return.imc",2) if packed else ("Return.im",4)
    listing = "Return."+("cListing" if packed else "sparseListing" if sparse else "listing")+" image"
    proof = ("Return.cListed image" if packed else
             "Return.sparseListed image (by decide +kernel)" if sparse else "Return.listed image (by decide)")
    text = f"""
theorem listed : Return.Listed ({tick}) {isa} ({listing}) :=
  {proof}
"""
    alone = leaf(code)
    if alone:
        text += f"""
theorem quiet : Return.leaf ({listing}) = true := by decide +kernel
"""
    use = "Return.leaf_every_caller listed quiet"
    if "theorem scalar_correct (x y z : Nat) (s : State) :" in code and alone:
        given = "scalar_correct x y z s" if packed else "Return.total_of_correct (scalar_correct x y z s)"
        text += f"""
/-- The function returns to every caller with the same value, memory and events. -/
theorem returns_to_every_caller (x y z : Nat) (s : State) :
    EveryCaller ({tick}) {align} (enter image.entry x y z s) (scalar x y z)
      (fun _ => s.memory) (fun _ => s.events) :=
  {use} rfl (by decide : image.entry ≠ 0) ({given})
"""
        kind = "leaf"
    elif "theorem array_correct (left xs right : List Byte) (s : State) (z : Nat)" in code and alone:
        text += f"""
/-- The function returns to every caller with the same value, memory and events. -/
theorem returns_to_every_caller (left xs right : List Byte) (s : State) (z : Nat)
    (mem : s.memory = left ++ (xs ++ right)) (bound : left.length + xs.length < modulus) :
    EveryCaller ({tick}) {align} (enter image.entry left.length xs.length z s)
      (array xs).1 (fun _ => left ++ ((array xs).2 ++ right)) (fun _ => s.events ++ visits left.length xs) :=
  {use} rfl (by decide : image.entry ≠ 0) (array_correct left xs right s z mem bound)
"""
        kind = "leaf"
    elif "theorem transform_correct (v : Flow.Values) (h : entryConditions v" in code:
        inputs = "h : entryConditions v.regs v.ram.length)" in code
        pre = "entryConditions v.regs v.ram.length" if inputs else "entryConditions v"
        layout = "(Flow.Layout.inputs v.regs v.ram.length)" if inputs else "(publicLayout v)"
        value = "((transform v h).get 10)"
        if alone:
            text += f"""
/-- On its whole domain, the function returns to every caller with the same result. -/
theorem returns_to_every_caller (v : Flow.Values) (h : {pre}) :
    EveryCaller ({tick}) {align} (v.atPC image.entry) {value}
      (fun _ => (transform v h).ram) (fun _ => (transform v h).log) :=
  Return.leaf_every_caller (s := v.atPC image.entry) listed quiet h.1 (by decide : image.entry ≠ 0) (transform_correct v h)
"""
            kind = "leaf"
        else:
            checks = f"Return.keeps {isa} ({listing}) image.entry"
            text += f"""
/-- The run from this state ends in a jump to the address that the caller left
    in ra. Only the public layout is inspected. -/
def callerConditions (v : Flow.Values) := {checks} {layout} = true

/-- The function returns to every caller with the same result. Memory differs
    between callers only in bytes that held the caller's address. -/
theorem returns_to_every_caller (v : Flow.Values) (h : {pre}) (k : callerConditions v) :
    Return.ToEveryCaller ({tick}) {align} (v.atPC image.entry) {value}
      (transform v h).ram (transform v h).log
      (Return.leftover {isa} ({listing}) image.entry {layout}) :=
  Return.every_caller listed v image.entry _ h.1 k (transform_correct v h)
"""
            if inputs:
                text = text.replace("image.entry _ h.1 k","image.entry [] h.1 k")
            shown, lemma = witness(code,checks)
            text += f"""
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem caller_ok : {checks}
    {shown} = true := by
  decide +kernel

/-- The two conditions are met by the certificate's own witness. -/
theorem every_caller_inhabited : ∃ v : Flow.Values, {pre} ∧ callerConditions v :=
  {lemma} rfl witness_ok caller_ok
"""
            kind = "checked"
        if sparse:
            extra, keep = ("","") if alone else (" (k : callerConditions v)"," k")
            shape = (f"EveryCaller (machine rom) 4 (v.atPC image.entry) {value}\n"
                     "      (fun _ => (transform v h).ram) (fun _ => (transform v h).log)" if alone else
                     f"Return.ToEveryCaller (machine rom) 4 (v.atPC image.entry) {value}\n"
                     "      (transform v h).ram (transform v h).log\n"
                     f"      (Return.leftover {isa} ({listing}) image.entry {layout})")
            text += f"""
/-- The same for any program that contains these instruction bytes. -/
theorem every_caller_loaded (rom : Image) (loaded : Sparse.Loaded image rom)
    (v : Flow.Values) (h : {pre}){extra} :
    {shape} :=
  {"Return.EveryCaller.loaded" if alone else "Return.ToEveryCaller.loaded"} loaded.step (returns_to_every_caller v h{keep})
"""
    else:
        raise ValueError("no total result that the every-caller theorem can use")
    first = re.search(r"^import .+\n",code,re.M)
    return code[:first.start()]+IMPORT+code[first.start():].removesuffix(end)+text+"\n"+end, kind


def certify(code, name, *, joined=False, seconds=1800):
    """Attach the theorem and check the whole module. Raise ValueError if Lean refuses."""
    from pathlib import Path
    import subprocess
    import sys
    import tempfile
    from budget import ROOT, bounded
    module, kind = (attach_joined(code,name),"checked") if joined else attach(code,name)
    subprocess.run(["lake","build","RV2Lean.JoinedReturn" if joined else "RV2Lean.LeafReturn"],
                   cwd=ROOT,check=True,stdout=sys.stderr)
    shown = [t for t in ("returns_to_every_caller","every_caller_inhabited") if "theorem "+t in module]
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"Candidate.lean"
        # A joined module prints its axioms itself.
        path.write_text(module if joined else module+"".join(f"#print axioms {name}.{t}\n" for t in shown))
        command = ["lake","env","lean","-j1","-M6144","-s131072","-DwarningAsError=true",str(path)]
        try:
            trial = bounded(command,seconds)
        except subprocess.TimeoutExpired:
            raise ValueError("the every-caller check ran out of time") from None
    log = (trial.stdout+trial.stderr).replace(str(path),"Candidate.lean")
    if trial.returncode:
        if "is false" in log:
            raise ValueError("the witness run does not end in a jump to its caller's address")
        raise ValueError("no every-caller theorem: "+log[:600])
    if len(re.findall(r"every_caller\w*' (?:depends on axioms|does not depend on any axioms)",log)) != len(shown):
        raise ValueError("the axioms of the every-caller theorems were not printed")
    for used in re.findall(r"depends on axioms: \[(.*?)\]",log,re.S):
        if not set(re.split(r",\s*",used)) <= {"propext","Classical.choice","Quot.sound"}:
            raise ValueError("unexpected axioms: "+used)
    return module, kind
