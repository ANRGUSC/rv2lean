#!/bin/bash
# Exercise guarded calls, loop invariants, public words and joined footprints.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/auto.S -o build/contracts.o
ld.lld-19 --no-relax -m elf32lriscv -T examples/link.ld -e apply_both build/contracts.o -o build/contracts.elf
run=(bin/rv2lean build/contracts.elf)
"${run[@]}" build/Pair.lean --symbol apply_both --auto --report build/pair.json --require-summary
python3 - <<'PY'
import json,re
from pathlib import Path
r=json.load(open("build/pair.json"))
assert len(r["indirect"])==2 and len(set(r["indirect"].values()))==1
(name,)=r["flow"]["contracts"].values()
p=Path("build/Pair.lean")
s=p.read_text()
assert s.count(name+".sound ")==2 and s.count("def "+name+" :")==1
(loop,)=re.findall(r"^def (loop_\w+) ",s,re.M)
# The actual countbits loop writes a0 and t1 and preserves sp for every input.
p.write_text(s+f"""
example (ret : Nat) {{v w : Flow.Values}} {{b : Bool}}
    (h : Pair.{loop} ret v = some (w,b)) : w.get 2 = v.get 2 :=
  Pair.{loop}_invariant ret h 2 rfl
example : (Pair.layout_{loop} 0).effect.stable 10 = false := by decide +kernel
example : (Pair.structured ⟨fun r => if r = 2 then 16 else if r = 10 then 255 else 0,
    List.replicate 16 0, []⟩).map (fun x => x.1.get 10) = some 4 := by decide +kernel
#print axioms Pair.transform_correct
""")
# A forged target in the functional description must fail against original bytes.
bad,n=re.subn(r"(Flow.guardTarget \(fun v => addImm \(v.get 5\).*?\) )0x[0-9a-f]+",r"\g<1>0x1000",s,count=1)
assert n==1
Path("build/BadTarget.lean").write_text(bad)
PY
lake env lean -DwarningAsError=true build/Pair.lean
if lake env lean build/BadTarget.lean > build/bad-target.log 2>&1; then exit 1; fi
grep -q 'error:' build/bad-target.log

# A dynamic function pointer needs an explicit destination. The link and
# effective target, including JALR's bit-zero clearing, are checked by Lean.
site=0x$(riscv64-unknown-elf-nm build/contracts.elf | awk '$3=="callback_site"{print $1}')
dest=0x$(riscv64-unknown-elf-nm build/contracts.elf | awk '$3=="countbits"{print $1}')
callback=(build/Callback.lean --symbol callback --auto)
if "${run[@]}" "${callback[@]}" >build/no-target.log 2>&1; then exit 1; fi
grep -q 'unsupported indirect' build/no-target.log
printf '{"size":32,"sp":32,"args":[8,%d]}\n' "$((dest+1))" > build/callback.json
"${run[@]}" "${callback[@]}" --target "$site=countbits" --layout build/callback.json --require-summary
cat >> build/Callback.lean <<LEAN
example : Callback.accepts ⟨32,32,[8,$dest],[]⟩ = true := by decide +kernel
example : Callback.accepts ⟨32,32,[8,$dest+4],[]⟩ = false := by decide +kernel
example : (Callback.structured ⟨fun r => if r = 2 then 32 else if r = 11 then $dest+4 else 0,
    List.replicate 32 0, []⟩).isNone := by decide +kernel
LEAN
lake env lean -DwarningAsError=true build/Callback.lean
for wrong in "$site=countbits $site=countbits" "0x0=countbits"; do
  extra=()
  for target in $wrong; do extra+=(--target "$target"); done
  if "${run[@]}" "${callback[@]}" "${extra[@]}" >build/invalid-target.log 2>&1; then exit 1; fi
done

"${run[@]}" build/Join.lean --symbol join_store --auto --require-summary
cat >> build/Join.lean <<'LEAN'
def joined : Flow.Layout := ⟨64,64,[8,20],[]⟩
example : Join.accepts joined = true := by decide +kernel
example : Flow.Layout.within (Join.layoutCheck.writes joined) [(20,8),(60,4)] = true := by decide +kernel
example : Flow.Layout.within (Join.layoutCheck.writes joined) [(20,4),(60,4)] = false := by decide +kernel
example : Flow.Layout.within (Join.layoutCheck.writes joined) [(24,4),(60,4)] = false := by decide +kernel
example : Join.accepts ⟨64,64,[8,56],[]⟩ = false := by decide +kernel
#print axioms Join.transform_frame
LEAN
lake env lean -DwarningAsError=true build/Join.lean
"${run[@]}" build/UnsafeJoin.lean --symbol unsafe_join --auto --report build/unsafe-join.json
grep -q 'guarded structured' build/unsafe-join.json
"${run[@]}" build/Fields.lean --symbol uncertain --auto --require-summary
cat >> build/Fields.lean <<'LEAN'
def sample (ptr : Nat) : Flow.Values :=
  ⟨fun r => if r = 2 then 32 else if r = 10 then 4 else 0,
    Stride.put (List.replicate 32 0) 4 4 ptr, []⟩
example : Fields.accepts (Fields.publicLayout (sample 8)) = true := by decide +kernel
example : Fields.accepts (Fields.publicLayout (sample 64)) = false := by decide +kernel
example : (Fields.structured (sample 8)).map (fun x => Stride.fetch x.1.ram 8 4) =
    some 2 := by decide +kernel
#print axioms Fields.domain_inhabited
#print axioms Fields.transform_correct
#print axioms Fields.transform_frame
LEAN
lake env lean -DwarningAsError=true build/Fields.lean
