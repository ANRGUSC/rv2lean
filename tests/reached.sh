#!/bin/bash
# Import only the RV32IMC code an entry reaches: a switch, a callback and direct pairs through ra and t1.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
cat >build/reached.ld <<'LD'
PHDRS { data PT_LOAD FLAGS(6); ro PT_LOAD FLAGS(4); text PT_LOAD FLAGS(5); }
SECTIONS {
  . = 0x40; .data : { *(.data) } :data
  . = 0x50; .rodata : { *(.rodata) } :ro
  . = 0x20000; .text : { *(.text) } :text
  /DISCARD/ : { *(.riscv.attributes) }
}
LD
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -c tests/reached.S -o build/reached.o
ld.lld-19 --no-relax -m elf32lriscv -T build/reached.ld --defsym=absent=0x30000 -e choose build/reached.o -o build/reached.elf
run=(bin/rv2lean build/reached.elf --state-only --reached)
"${run[@]}" build/Choice.lean --symbol choose --report build/choice.json
"${run[@]}" build/Choice.lean --symbol choose --check
refuse() {
  if "${run[@]}" build/Refused.lean --symbol "$1" >build/refused.log 2>&1; then exit 1; fi
  grep -q "$2" build/refused.log
}
refuse lost "direct transfer or fall-through leaves the executable segment at 0x30000"
refuse odd "unsupported instruction at"
python3 - <<'PY'
import json
from pathlib import Path
from elftools.elf.elffile import ELFFile

r = json.load(open("build/choice.json"))["reached"]
assert [s["kind"] for s in r["indirect"].values()] == ["table", "address taken"]
assert len(r["direct_pairs"]) == 2 and len(set(r["direct_pairs"].values())) == 1 and not r["stops"]
table, callback = [s["targets"] for s in r["indirect"].values()]
assert len(table) == 3
with open("build/reached.elf", "rb") as f:
    elf = ELFFile(f)
    twice = elf.get_section_by_name(".symtab").get_symbol_by_name("twice")[0]["st_value"]
    text = elf.get_section_by_name(".text").data()
    ram = bytearray(0x40)+bytes(0x10)+elf.get_section_by_name(".rodata").data()
    ram[0x40:0x44] = elf.get_section_by_name(".data").data()
assert hex(twice) in callback
source = Path("build/Choice.lean").read_text()
# A changed word and a hidden indirect call must both fail in Lean.
word = source.replace("0x51d, 2, .addi 10 10 7", "0x521, 2, .addi 10 10 7")
assert word != source
Path("build/ChoiceWord.lean").write_text(word)
(site, targets), = [(k, s["targets"]) for k, s in r["indirect"].items() if s["kind"] != "table"]
hidden = source.replace(f",\n    ({site}, taken) ]", " ]")
assert hidden != source
Path("build/ChoiceHidden.lean").write_text(hidden)
gap = text.index(b"\xff"*4096)
octets = lambda b: "["+", ".join(map(str, b))+"]"
Path("build/Choice.lean").write_text(source.replace("import RV2Lean.Reached\n", "import RV2Lean.ReachedRun\n")+f"""
open C.Reached
def ram : Array Byte := #{octets(ram)}
def start (a : Nat) (m : Array Byte) : Fast :=
  ⟨{{pc := Choice.entry, regs := fun r => if r = 2 then 0x40 else if r = 1 then 0x100 else if r = 10 then a else 0, memory := []}}, m⟩
def result (a : Nat) := let x := run Choice.image 0x100 32 (start a ram); (x.1, read x.2.core 10)
example : (List.range 4).map result = [(.returned,7), (.returned,2), (.returned,9), (.returned,3)] := by decide +kernel

/-- A callback outside the listed code stops the run there. -/
def wild := run Choice.image 0x100 32 (start 1 (ram.set! 0x42 3))
example : wild.1 = .outside ∧ wild.2.core.pc = {twice+0x10000:#x} := by decide +kernel

def rom (base pc : Nat) : Option Byte := if pc < base then none else
  ({octets(text[:gap])} ++ List.replicate 4096 (255 : Byte) ++ {octets(text[gap+4096:])})[pc-base]?
theorem loaded : Loaded Choice.image (rom 0x20000) := Loaded.of_check (by decide +kernel)
example : checkLoad Choice.image (rom 0x20002) = false := by decide +kernel

/-- The callback run on the whole text section, with its undecodable words. -/
theorem callback : ∃ t, drive (full (rom 0x20000)) 0x100 32 (start 1 ram).state = .returned t ∧ read t 10 = 2 := by
  have h := run_correct Choice.image 0x100 32 (start 1 ram)
  rw [show (run Choice.image 0x100 32 (start 1 ram)).1 = .returned by decide +kernel] at h
  exact ⟨_,Choice.full_correspondence loaded h,by decide +kernel⟩
#print axioms callback
#print axioms Choice.step_closed
""")
PY
lake build RV2Lean.ReachedRun
lake env lean -DwarningAsError=true build/Choice.lean | tee build/choice.log
if grep -E "ofReduceBool|trustCompiler|sorryAx" build/choice.log; then exit 1; fi
test "$(grep -c "depends on axioms" build/choice.log)" = 2
for bad in ChoiceWord ChoiceHidden; do
  if lake env lean "build/$bad.lean" >build/reached-bad.log 2>&1; then exit 1; fi
  grep -q "error" build/reached-bad.log
done
echo "reached-code import checked"
