"""Join two witnessed RV32IM summaries. No probe result is a theorem premise."""
import re
from firmware import require

def merge(original, alternate, name, other, *, share=False):
    """Generate inclusion, strictness, totality and footprint obligations.

    The caller must authenticate both sources against the same ELF. The kernel
    checks the same entry, each instruction image and their common ROM premise.
    """
    def arm(src, ns, label):
        sparse="def image : Sparse.Code where" in src
        fields="def fieldAddresses : Flow.Layout.Descriptors" in src
        require("theorem transform_frame " in src and "theorem domain_inhabited " in src,
                "expected witnessed layout certificate")
        desc=ns+".fieldAddresses" if fields else "(fun _ _ => [])"
        tick="Sparse.machine" if sparse else "machine"
        decl=f"""def {label} : Flow.Arm {name}.image.entry :=
  ⟨{ns}.structured, {ns}.layoutCheck, {desc}, {tick} {ns}.image, {ns}.structured_sound⟩
"""
        return decl, ("Sparse.Loaded" if sparse else "Covers")+" "+ns+".image rom", fields
    a,ha,fa=arm(original,name,"prior")
    b,hb,fb=arm(alternate,other,"extra")
    old=name+".entryConditions "+("v" if fa else "v.regs v.ram.length")
    mem=other+".witnessMemory" if fb else "(⟨0, []⟩ : Flow.Layout.Pattern)"
    fresh=other+".witness_ok" if share and fb else "(by decide +kernel)"
    require("def windows :" not in alternate,"window witnesses need a separate strictness lemma")
    imports="".join(dict.fromkeys(re.findall(r"^import .+\n",original+alternate,re.M)))
    body=re.sub(r"^import .+\n","",original+"\n"+alternate,flags=re.M)
    return imports+"import RV2Lean.Portfolio\n"+body+f"""
namespace Combined
open RV2Lean Machine.RiscV
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
{a}{b}
def entryConditions := prior.union extra
def transform := prior.select extra

theorem preserve (v : Flow.Values) (h : {old}) : entryConditions v := Or.inl h

theorem retain (v : Flow.Values) (h : {old}) :
    transform v (preserve v h) = {name}.transform v h ∧
    prior.footprint extra v = prior.writes v :=
  prior.retain extra v h

theorem strict : ∃ v, entryConditions v ∧ ¬({old}) :=
  prior.strict extra {mem} {other}.witnessRegs 1048576 rfl
    (by decide +kernel) {fresh}

theorem transform_correct (rom : Image) (a : {ha}) (b : {hb})
    (v : Flow.Values) (h : entryConditions v) :
    Total (machine rom) (v.atPC {name}.image.entry)
      ((transform v h).get 10) (transform v h).ram (transform v h).log :=
  prior.correct extra rom a.step b.step v h

theorem transform_frame (v : Flow.Values) (h : entryConditions v)
    (i : Nat) (sep : Flow.Layout.Outside (prior.footprint extra v) i) :
    (transform v h).ram[i]? = v.ram[i]? :=
  prior.frame_union extra v h i sep
end Combined
"""+"".join("#print axioms Combined."+s+"\n" for s in
            ("preserve","retain","strict","transform_correct","transform_frame"))

def join(sources, names, output, descriptors=()):
    """Join witnessed certificates of one entry on their observable domains.

    `sources[0]` keeps priority. Every source text is emitted unchanged, so its
    published theorem still holds beside the joined one. The only premises of
    the joined theorems are the instruction bytes of the arms. `descriptors`
    adds each arm once more with this longer fixed list of words.
    """
    require(len(sources)==len(names)==len(set(names)) and names and output not in names,"arms need distinct names")
    arms, premises = [], []
    for i,(src,ns) in enumerate(zip(sources,names)):
        require("theorem transform_frame " in src and "theorem domain_inhabited " in src and "def layoutCheck " in src,
                "expected witnessed layout certificate")
        sparse = "def image : Sparse.Code where" in src
        require(sparse or "def image : Image where" in src,"unsupported instruction image")
        fields = (f"{ns}.fieldAddresses" if "def fieldAddresses : Flow.Layout.Descriptors" in src else
                  f"(fun r _ => {ns}.fieldAddresses r)" if "def fieldAddresses (r : Reg → Nat) : List Nat" in src else None)
        require(fields or "def fieldAddresses" not in src,"unsupported descriptor layout")
        arms.append((f"arm{i}",ns,fields))
        premises.append((f"l{i}",("Sparse.Loaded " if sparse else "Covers ")+ns+".image rom"))
    entry = names[0]+".image.entry"
    state = lambda fields,v: v if fields else f"{v}.regs {v}.ram.length"
    text = "".join(f"""def {a} : Flow.Arm {entry} :=
  ⟨{ns}.structured, {ns}.layoutCheck, {fields or "(fun _ _ => [])"}, {"Sparse.machine" if p.startswith("Sparse") else "machine"} {ns}.image, {ns}.structured_sound⟩
""" for (a,ns,fields),(_,p) in zip(arms,premises))
    order = [a for a,_,_ in arms]
    proofs = [h for h,_ in premises]
    if descriptors:
        listed = ", ".join(descriptors)
        r, word = "r" if "(r " in listed else "_r", "readWord" if "readWord " in listed else "_readWord"
        text += f"""def descriptors : Flow.Layout.Descriptors := fun {r} {word} => [{listed}]
"""
        for a in list(order):
            text += f"def {a}Listed : Flow.Arm {entry} := {{{a} with fields := descriptors}}\n"
            order.append(a+"Listed")
        proofs *= 2
    given = " ".join(f"({h} : {p})" for h,p in premises)
    loaded = "(Flow.Arm.loaded_nil rom)"
    for h in reversed(proofs):
        loaded = f"(Flow.Arm.loaded_cons {h}.step {loaded})"
    first, fields = names[0], arms[0][2]
    text += f"""def arms : List (Flow.Arm {entry}) := [{", ".join(order)}]

/-- Some arm accepts some finite list of initial words. -/
def entryConditions (v : Flow.Values) := Flow.Arm.Covered arms v
def transform (v : Flow.Values) := Flow.Arm.pick arms v

/-- A sufficient test that reads a fixed list of words for each arm. -/
def test (v : Flow.Values) : Bool := Flow.Arm.test arms v
theorem tested (v : Flow.Values) (h : test v = true) : entryConditions v := Flow.Arm.covered_of_test h

"""
    for i,(a,ns,f) in enumerate(arms):
        text += f"""theorem preserve{i or ""} (v : Flow.Values) (h : {ns}.entryConditions {state(f,"v")}) : entryConditions v :=
  Flow.Arm.covered_of_accepts (as := arms) (a := {a}) (by simp [arms]) h

"""
    text += f"""theorem retain (v : Flow.Values) (h : {first}.entryConditions {state(fields,"v")}) :
    transform v = {first}.transform v h :=
  Flow.Arm.pick_first arm0 _ v h

theorem domain_inhabited : ∃ v, entryConditions v := by
  obtain ⟨v,h⟩ := {first}.domain_inhabited
  exact ⟨v,preserve v h⟩

theorem transform_correct (rom : Image) {given}
    (v : Flow.Values) (h : entryConditions v) :
    Total (machine rom) (v.atPC {entry})
      ((transform v).get 10) (transform v).ram (transform v).log :=
  Flow.Arm.covered_total rom {loaded} v h

/-- Any accepted observation of any arm bounds the memory that can change. -/
theorem transform_frame (rom : Image) {given}
    (v : Flow.Values) (link : v.get 1 = 0) (a : Flow.Arm {entry}) (mem : a ∈ arms) (ps : List Nat)
    (ok : a.cert.accepts (Flow.Layout.observe ps v) = true) (i : Nat)
    (sep : Flow.Layout.Outside (a.cert.writes (Flow.Layout.observe ps v)) i) :
    (transform v).ram[i]? = v.ram[i]? :=
  Flow.Arm.covered_frame rom {loaded} v link mem ps ok i sep
"""
    imports = "".join(dict.fromkeys(re.findall(r"^import .+\n","\n".join(sources),re.M)))
    body = re.sub(r"^import .+\n","","\n".join(sources),flags=re.M)
    audited = ["preserve"+str(i or "") for i in range(len(arms))]+["tested","retain","domain_inhabited","transform_correct","transform_frame"]
    return (f"{imports}import RV2Lean.Joined\n{body}\n-- Joined certificate: {len(arms)} arm{'s'*(len(arms)>1)}\n"
            f"namespace {output}\nopen RV2Lean Machine.RiscV\n{text}end {output}\n"
            +"".join(f"#print axioms {output}.{t}\n" for t in audited))


def authenticate(raw,text,address,dual):
    """Compare every selection to the one executable segment, including entry."""
    from realize import image
    (base,entry,_,data),_=image(raw)
    selections=re.findall(r'def image : (Sparse.Code|Image) where(.*?)text := \[(.*?)\]',text,re.S)
    require(len(selections)==1+dual and entry==address,'wrong number of selections or entry')
    for typ,header,cells in selections:
        require(int(re.search(r'entry := (0x\w+)',header)[1],0)==entry,'bad entry')
        cell=r'\(\s*0x[0-9a-f]+(?:\s*,\s*0x[0-9a-f]+){3}\s*\)'
        require(re.fullmatch(r'\s*'+cell+r'(?:\s*,\s*'+cell+r')*\s*',cells),
                'unexpected instruction syntax')
        payload=bytes(int(b,16) for b in re.findall(r'0x([a-f0-9]+)',cells))
        if typ=='Image':
            start=int(re.search(r'base := (0x\w+)',header)[1],0)
            pcs=list(range(start,start+len(payload),4))
        else:
            pcs=[int(p,0) for p in re.search(r'locations := \[(.*?)\]',header,re.S)[1].split(',')]
        require(len(pcs)*4==len(payload) and sorted(set(pcs))==pcs and entry in pcs and
                all(p%4==0 and base<=p<base+len(data) and data[p-base:p-base+4]==payload[4*i:4*i+4]
                    for i,p in enumerate(pcs)),'instruction mismatch')
    require(not re.search(r'\b(sorry|admit|axiom|native_decide)\b|#eval',text),'invalid generated proof')


def audit(log):
    expected={'Combined.'+n for n in ('preserve','retain','strict','transform_correct','transform_frame')}
    allowed={'propext','Classical.choice','Quot.sound'}
    seen=set()
    for name,deps in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log):
        used={s.strip() for s in deps.split(',') if s.strip()}
        require(used<=allowed,'unexpected axioms for '+name)
        seen.add(name)
    require(seen==expected,'incomplete union audit')
