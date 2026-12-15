#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
cc=(clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c)
ld=(ld.lld-19 --no-relax -m elf32lriscv)
"${cc[@]}" tests/dispatch.S -o build/dispatch.o
"${ld[@]}" -Ttext=0x20000 -e choose build/dispatch.o -o build/dispatch.elf
run=(bin/rv2lean build/dispatch.elf --auto)
symbol() {
  riscv64-unknown-elf-nm build/dispatch.elf | awk -v name="$1" '$3==name {print "0x"$1}'
}
site=$(symbol call_site)
tailpc=$(symbol tail_site)
plus=$(symbol plus_one)
save=$(symbol save_word)
table=$(symbol handlers)
targets=(--target "$site=save_word" --target "$site=plus_one")
"${run[@]}" build/Choose.lean --symbol choose --explore --require-summary --report build/choose.json
"${run[@]}" build/Indirect.lean --symbol indirect "${targets[@]}" --explore --require-summary --report build/indirect.json
"${run[@]}" build/Tail.lean --symbol from_record --target "$tailpc=plus_one" --target "$tailpc=save_word" \
  --explore --require-summary --report build/tail.json
printf '{"size":64,"sp":64,"args":[6,%d,16]}\n' "$((save+5))" >build/dispatch-layout.json
"${run[@]}" build/Explicit.lean --symbol indirect "${targets[@]}" --layout build/dispatch-layout.json --require-summary
python3 - <<'PY'
import json
from pathlib import Path
for name in ("choose","indirect","tail"):
    r=json.load(open("build/"+name+".json"))
    assert not r["flow"]["blocked"] and r["witness"]["transfers"]
    (targets,)=r["indirect"].values()
    assert len(targets)==2 and isinstance(targets,list)
    if name!="tail":
        assert set(r["flow"]["contracts"])==set(targets)
    if name=="choose":
        assert next(iter(r["tables"].values()))["entries"]==3
        assert len(r["witness"]["patches"])==4
    if name=="tail":
        assert r["witness"]["patches"] and r["witness"]["fields"]
s=Path("build/Choose.lean").read_text()
assert 'Flow.Sound.select' in s
# Tamper with the split in the function alone, leaving the certificate unchanged.
bad=s.replace(') < 0x',') > 0x',1)
assert bad!=s
Path("build/BadSplit.lean").write_text(bad)
PY
cat >>build/Choose.lean <<LEAN
def tableLayout (index target : Nat) : Flow.Layout :=
  ⟨1048576,1048576,[6,index,16],[($table+4*index,target)]⟩
example : Choose.accepts (tableLayout 0 $plus) = true := by decide +kernel
example : Choose.accepts (tableLayout 0 $save) = true := by decide +kernel
example : Choose.accepts (tableLayout 1 $save) = true := by decide +kernel
example : Choose.accepts (tableLayout 1 ($save+4)) = false := by decide +kernel
example : Choose.accepts ⟨1048576,1048576,[6,0,16],[]⟩ = false := by decide +kernel
example : Flow.Layout.within (Choose.layoutCheck.writes (tableLayout 0 $plus)) [(1048572,4)] = true := by decide +kernel
example : Flow.Layout.within (Choose.layoutCheck.writes (tableLayout 0 $save)) [(1048572,4)] = false := by decide +kernel
#print axioms Choose.transform_correct
LEAN
cat >>build/Indirect.lean <<LEAN
def trial (p : Nat) := (Indirect.structured ⟨fun r =>
    if r = 2 then 64 else if r = 10 then 6 else if r = 11 then p else if r = 12 then 16 else 0,
    List.replicate 64 0,[]⟩).map (fun x => x.1.get 10)
example : trial ($plus+5) = some 7 := by decide +kernel
example : trial ($save+4) = some 6 := by decide +kernel
example : trial ($plus+6) = none := by decide +kernel
example : trial ($save+8) = none := by decide +kernel
example : Indirect.accepts ⟨64,64,[6,$save+4,60],[]⟩ = false := by decide +kernel
LEAN
for name in Choose Indirect; do lake env lean -DwarningAsError=true "build/$name.lean"; done
if lake env lean build/BadSplit.lean >build/bad-split.log 2>&1; then exit 1; fi
grep -q 'error:' build/bad-split.log

# Compose two independent generated proofs over disjoint instruction images.
"${cc[@]}" tests/auto.S -o build/linked.o
"${ld[@]}" -T examples/link.ld -e callback build/linked.o -o build/linked.elf
run=(bin/rv2lean build/linked.elf --auto)
"${run[@]}" build/Open.lean --open-calls --symbol callback --report build/open.json
"${run[@]}" build/Helper.lean --export-contract --symbol countbits
if "${run[@]}" build/Bad.lean --open-calls --symbol callback --require-summary >build/bad-open.log 2>&1; then exit 1; fi
grep -q 'conditional' build/bad-open.log
cat build/Open.lean >build/Linked.lean
sed '/^import /d' build/Helper.lean >>build/Linked.lean
cat tests/Linked.lean.in >>build/Linked.lean
lake env lean -DwarningAsError=true build/Linked.lean
