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
