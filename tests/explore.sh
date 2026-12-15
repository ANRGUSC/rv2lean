#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/explore.S -o build/explore.o
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e through_slot build/explore.o -o build/explore.elf
run=(bin/rv2lean build/explore.elf --auto --explore --require-summary)
"${run[@]}" build/Table.lean --symbol through_slot --report build/table.json
"${run[@]}" build/Table.lean --symbol through_slot --check
"${run[@]}" build/Tags.lean --symbol nested_tag --report build/tags.json
"${run[@]}" build/Focused.lean --symbol nested_tag --focus
for args in "--symbol indirect_only" "--symbol longer --search-steps 512" "--symbol longer --search-steps 0"; do
  if "${run[@]}" build/NoProof.lean $args >build/declined.log 2>&1; then exit 1; fi
  grep -Eq '^rv2lean: (no total summary|--search-steps)' build/declined.log
done
"${run[@]}" build/Longer.lean --symbol longer --search-steps 1024
python3 - <<'PY'
import json,subprocess
from pathlib import Path
symbols={s[2]:int(s[0],16) for line in subprocess.check_output(
    ["riscv64-unknown-elf-nm","build/explore.elf"],text=True).splitlines() if len(s:=line.split())==3}
slot,fn = symbols["dispatch_slot"],symbols["increment"]
r=json.load(open("build/table.json"))
assert r["certificate"]=="total descriptors + whole state"
assert r["pointer_slots"]=={hex(slot):hex(fn)}
p=Path("build/Table.lean")
s=p.read_text()
bad=s.replace("0x"+format(fn,"x")+") (Flow.assign 0","0x"+format(fn+4,"x")+") (Flow.assign 0",1)
assert bad!=s
Path("build/Forged.lean").write_text(bad)
p.write_text(s+f"""
def tableLayout (dest : Nat) : Flow.Layout := ⟨1048576,1048576,[32],[({slot},dest)]⟩
example : Table.accepts (tableLayout {fn}) = true := by decide +kernel
example : Table.accepts (tableLayout {fn+1}) = true := by decide +kernel
example : Table.accepts (tableLayout {fn+4}) = false := by decide +kernel
#print axioms Table.domain_inhabited
#print axioms Table.transform_correct
""")
r=json.load(open("build/tags.json"))
assert r["certificate"]=="total restricted-descriptors + whole state"
assert "unresolved JALR" in r["flow"]["blocked"].values()
assert any("readWord" in f for f in r["witness"]["fields"])
PY
cat >>build/Tags.lean <<'LEAN'
def tagLayout (tag : Nat) : Flow.Layout := ⟨64,64,[4,32],[(4,12),(12,tag)]⟩
example : Tags.accepts (tagLayout 0x7fff) = true := by decide +kernel
example : Tags.accepts (tagLayout 0x8000) = false := by decide +kernel
example : Tags.accepts ⟨64,64,[4,32],[(4,12)]⟩ = false := by decide +kernel
example : Tags.accepts ⟨64,64,[4,32],[(4,63),(63,1)]⟩ = false := by decide +kernel
#print axioms Tags.domain_inhabited
#print axioms Tags.transform_frame
LEAN
lake env lean -DwarningAsError=true build/Table.lean
lake env lean -DwarningAsError=true build/Tags.lean
if lake env lean build/Forged.lean >build/forged.log 2>&1; then exit 1; fi
grep -q 'error:' build/forged.log
