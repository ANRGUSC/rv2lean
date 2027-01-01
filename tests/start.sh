#!/bin/bash
# The class start-data of prove-contract: the premise is that ALL writable sections of the file hold their start values, each in full, whichever
# of them the function reads, and nothing about the bytes between them. The proof without that premise is tried first. The judge puts a theorem with any other premise about
# writable data into the class conditional and says why.
# The functions are written for this test: a lamp whose brightness is a step in memory times the turns of a knob, and a door that counts who comes in.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/start
rm -rf "$o"
mkdir -p "$o"
cat > "$o/lamp.c" <<'C'
__attribute__((section(".steps"))) unsigned step = 7;      /* the only data that lamp reads */
__attribute__((section(".other"))) unsigned spare = 9;     /* writable, in the same segment 12 bytes further on, and never read */
unsigned seen;
const unsigned char grain[5000] = {[4321] = 3};            /* a constant part of more than 4096 bytes, which the target writes in two pieces */
unsigned cc2lean_lamp(unsigned char who) { return step * who + 1; }
unsigned cc2lean_door(unsigned char who) { seen += who; return 2u * who + 2 + ((const volatile unsigned char *)grain)[4321]; }     /* reads a start value, but the result doesn't need it */
C
cat > "$o/three.ld" <<'LD'
SECTIONS {
  . = 0x8000; .steps : { *(.steps) } :a
  . = 0x8010; .other : { *(.other) } :a
  . = 0xa000; .bss : { *(.bss .sbss .bss.* .sbss.*) } :c
  . = 0xb000; .rodata : { *(.rodata .rodata.*) } :d
  . = 0x20000; .text : { *(.text .text.*) } :t
  /DISCARD/ : { *(.eh_frame .comment .riscv.attributes .llvm_addrsig .note.*) }
}
PHDRS { a PT_LOAD FLAGS(6); c PT_LOAD FLAGS(6); d PT_LOAD FLAGS(4); t PT_LOAD FLAGS(5); }
LD
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/lamp.c" -o "$o/lamp.o"
ld.lld-19 --no-relax -m elf32lriscv -T "$o/three.ld" -e cc2lean_lamp "$o/lamp.o" -o "$o/lamp.elf"
for n in lamp door; do
  if [ $n = lamp ]; then result='who.toNat * 7 + 1'; else result='2 * who.toNat + 5'; fi
  mkdir "$o/$n"
  echo "{\"id\": \"$n\", \"params\": [{\"name\": \"who\", \"kind\": \"u8\"}], \"returns\": \"u32\"}" > "$o/$n/contract.json"
  cat > "$o/$n/Contract.lean" <<LEAN
import CC2Lean
open CC2Lean
namespace $n
def pre (i : In) : Bool := match i.scalars with
  | [who] => i.regions.isEmpty && who.toNat < 256
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [who] => o.regions.isEmpty && o.ret.toNat == $result
  | _ => false
def contract : Contract := ⟨pre, post⟩
end $n
LEAN
  bin/rv2lean prove-contract "$o/$n" --elf "$o/lamp.elf" --out "$o/$n/out" --limit 200 > "$o/$n.json" || true
done
judge() { python3 benchmarks/contracts/judge.py "$o/$1" "$o/lamp.elf" "$2" > "$o/judge.txt"; }
says() { grep -qF -- "$1" "$2" || { echo "expected $1 in $2" >&2; cat "$2" >&2; exit 1; }; }
# The result of lamp needs one start value. The premise names all three sections.
says '"label": "start-data"' "$o/lamp.json"
says '"any_data": ' "$o/lamp.json"
test "$(grep '^  data := ' "$o/lamp/out/Meetslamp.lean" | grep -oE '⟩, true, (true|false)⟩' | wc -l)" = 3
judge lamp "$o/lamp/out" || { cat "$o/judge.txt" >&2; exit 1; }
says '"class": "start-data"' "$o/judge.txt"
# door reads one too, and is proved for any value of it.
says '"label": "unconditional"' "$o/door.json"
judge door "$o/door/out" || { cat "$o/judge.txt" >&2; exit 1; }
says '"class": "unconditional"' "$o/judge.txt"
# Other premises: the same proof with one section listed but not assumed, with it left out, and with the whole segment, padding included. Lean accepts
# all three theorems, and the judge refuses them the class.
for case in open out whole; do
  d=$o/$case; mkdir "$d"
  python3 - "$o/lamp/out/Meetslamp.lean" "$d/Meetslamp.lean" $case <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
one, part = (re.search(r'⟨⟨%s, \d+, [^⟨⟩]*⟩, true, (true|false)⟩, ' % a, s)[0] for a in ('0x8000', '0x8010'))
new = {'open': part.replace('⟩, true, ', '⟩, false, '), 'out': '', 'whole': ''}[sys.argv[3]]
if sys.argv[3] == 'whole':
    assert s.count(one) == 1
    s = s.replace(one, '⟨⟨0x8000, 20, %#x⟩, true, true⟩, ' % (7 | 9 << 128))
assert s.count(part) == 1
pathlib.Path(sys.argv[2]).write_text(s.replace(part, new))
PY
  cp "$o/lamp/out/Contractlamp.olean" "$d/"
  (cd "$d" && LEAN_PATH="$PWD/../../../.lake/build/lib/lean:$PWD" lean -o Meetslamp.olean Meetslamp.lean > lean.log) || { cat "$d/lean.log" >&2; exit 1; }
  judge lamp "$d" || { cat "$o/judge.txt" >&2; exit 1; }
  says '"class": "conditional"' "$o/judge.txt"
  says 'not exactly the writable sections of the file' "$o/judge.txt"
done
# Other start values than those of the file: the theorem is refused, as before.
d=$o/forged; mkdir "$d"
sed 's/⟨⟨0x8010, \([0-9]*\), 0x[0-9a-f]*⟩, true/⟨⟨0x8010, \1, 0x5⟩, true/' "$o/lamp/out/Meetslamp.lean" > "$d/Meetslamp.lean"
cp "$o/lamp/out/Contractlamp.olean" "$d/"
(cd "$d" && LEAN_PATH="$PWD/../../../.lake/build/lib/lean:$PWD" lean -o Meetslamp.olean Meetslamp.lean > lean.log) || { cat "$d/lean.log" >&2; exit 1; }
if judge lamp "$d"; then echo "a target with other bytes was accepted" >&2; exit 1; fi
says 'differs from the ELF file' "$o/judge.txt"
# A file with a thread-local writable section has no list of sections that says what holds at the start. The proof is still found, and is conditional.
echo '_Thread_local unsigned mine __attribute__((section(".tdata"))) = 4;' > "$o/mine.c"
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/mine.c" -o "$o/mine.o"
sed -e 's/  \. = 0xa000;/  . = 0x9000; .tdata : { KEEP(*(.tdata)) } :a :tls\n  . = 0xa000;/' -e 's/PHDRS { /PHDRS { tls PT_TLS FLAGS(4); /' "$o/three.ld" > "$o/tls.ld"
ld.lld-19 --no-relax -m elf32lriscv -T "$o/tls.ld" -e cc2lean_lamp "$o/lamp.o" "$o/mine.o" -o "$o/tls.elf"
bin/rv2lean prove-contract "$o/lamp" --elf "$o/tls.elf" --out "$o/tls" --limit 200 > "$o/tls.json" || true
says '"label": "conditional"' "$o/tls.json"
says 'thread-local' "$o/tls.json"
python3 benchmarks/contracts/judge.py "$o/lamp" "$o/tls.elf" "$o/tls" > "$o/judge.txt" || { cat "$o/judge.txt" >&2; exit 1; }
says '"class": "conditional"' "$o/judge.txt"
# What is writable is decided by the flags of the load segment. Here the section of the lamp's step has the write flag and lies in a segment without it: the
# step counts as constant, and lamp is unconditional. The porch light reads data of a writable segment in the same file: no list of sections says what
# holds at the start, so its theorem is conditional, with that reason.
sed -e 's/:a$/:r/;' -e 's/\.other : { \*(\.other) } :r/.other : { *(.other) } :a/' -e 's/PHDRS { /PHDRS { r PT_LOAD FLAGS(4); /' -e 's/  \. = 0x8010;/  . = 0x9000;/' "$o/three.ld" > "$o/flags.ld"
echo 'extern unsigned spare; unsigned cc2lean_porch(unsigned char who) { return spare * who + 1; }' > "$o/porch.c"
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/porch.c" -o "$o/porch.o"
ld.lld-19 --no-relax -m elf32lriscv -T "$o/flags.ld" -e cc2lean_lamp "$o/lamp.o" "$o/porch.o" -o "$o/flags.elf"
mkdir "$o/porch"
sed 's/lamp/porch/' "$o/lamp/contract.json" > "$o/porch/contract.json"
sed -e 's/lamp/porch/' -e 's/who\.toNat \* 7 + 1/who.toNat * 9 + 1/' "$o/lamp/Contract.lean" > "$o/porch/Contract.lean"
for case in "lamp unconditional" "porch conditional"; do
  set -- $case
  bin/rv2lean prove-contract "$o/$1" --elf "$o/flags.elf" --out "$o/flags-$1" --limit 200 > "$o/flags-$1.json" || true
  says "\"label\": \"$2\"" "$o/flags-$1.json"
  python3 benchmarks/contracts/judge.py "$o/$1" "$o/flags.elf" "$o/flags-$1" > "$o/judge.txt" || { cat "$o/judge.txt" >&2; exit 1; }
  says "\"class\": \"$2\"" "$o/judge.txt"
done
says 'a writable section is not in one writable data segment' "$o/flags-porch.json"
says 'a writable section is not in one writable data segment' "$o/judge.txt"
echo 'start-data: one premise for all functions, and the judge refuses the class to any other'
