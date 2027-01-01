#!/bin/bash
# prove-contract closes two true contracts over linked bytes and none of three broken ones. A theorem
# that needs the start value of a global is in the class start-data, and a missing symbol is refused. A false contract
# is refuted in Lean from one input, and the judge refuses a refutation of the true one.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/prove-contract
rm -rf "$o"
mkdir -p "$o"
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -fno-inline -ffreestanding -c tests/contract.c -o "$o/split.o"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_split "$o/split.o" -o "$o/split.elf"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_letter "$o/split.o" -o "$o/letter.elf"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_below "$o/split.o" -o "$o/below.elf"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
text = '''import CC2Lean
open CC2Lean
namespace split
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [out] => x.toNat < 2^32 && PRE
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [x], [out], [out'] => o.ret == 2 && out' == splice out 0 (bytes 2 POST)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end split
'''
size = '2 ≤ out.length && out.length ≤ 16'
for case, pre, post in (('good', size, 'x.toNat'),
                        ('wrong', size, '(x.toNat + 1)'),           # another value
                        ('short', 'out.length ≤ 16', 'x.toNat'),    # the region may be too short
                        ('empty', 'x != x', 'x.toNat')):            # no input at all
    d = o / case
    d.mkdir()
    (d / 'Contract.lean').write_text(text.replace('PRE', pre).replace('POST', post))
    (d / 'contract.json').write_text(json.dumps({'id': 'split', 'params': [
        {'name': 'x', 'kind': 'u32'}, {'name': 'out', 'kind': 'region'}], 'returns': 'u32'}))
d = o / 'letter'
d.mkdir()
(d / 'Contract.lean').write_text('''import CC2Lean
open CC2Lean
namespace letter
def letters : List Nat := (List.range 26).map (65 + ·) ++ (List.range 26).map (97 + ·) ++ (List.range 10).map (48 + ·)
def pre (i : In) : Bool := match i.scalars with
  | [d, n] => i.regions.isEmpty && d.toNat < 62 && n.toNat ≤ 100
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [d, n] => o.regions.isEmpty && o.ret.toNat == letters.getD d.toNat 0 + n.toNat
  | _ => false
def contract : Contract := ⟨pre, post⟩
end letter
''')
(d / 'contract.json').write_text(json.dumps({'id': 'letter', 'params': [
    {'name': 'd', 'kind': 'u32'}, {'name': 'n', 'kind': 'u32'}], 'returns': 'u32'}))
d = o / 'below'
d.mkdir()
(d / 'Contract.lean').write_text('''import CC2Lean
open CC2Lean
namespace below
def pre (i : In) : Bool := match i.scalars with
  | [x, y] => i.regions.isEmpty && x.toNat < 2^32 && y.toNat < 1000
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [x, y] => o.regions.isEmpty && o.ret.toNat == (if 2^31 ≤ x.toNat && x.toNat < 2^32 - 3 then 1 else 0) + y.toNat
  | _ => false
def contract : Contract := ⟨pre, post⟩
end below
''')
(d / 'contract.json').write_text(json.dumps({'id': 'below', 'params': [
    {'name': 'x', 'kind': 'i32'}, {'name': 'y', 'kind': 'u32'}], 'returns': 'u32'}))
PY
prove() { bin/rv2lean prove-contract "$o/$1" --elf "$o/${2:-split}.elf" --out "$o/$1/out" --limit 200 > "$o/$1.json"; }
prove good
prove letter letter   # a value from a table without a branch, and a loop that runs up to an input
prove below below     # slti: a signed comparison with an immediate
for case in wrong short empty; do
  if prove "$case"; then echo "$case was proved" >&2; exit 1; fi
  grep -q '"label": "inconclusive"' "$o/$case.json"
done
sed 's/split/other/' "$o/good/contract.json" > "$o/other.tmp"
mkdir "$o/other"; mv "$o/other.tmp" "$o/other/contract.json"; cp "$o/good/Contract.lean" "$o/other/"
if prove other; then echo "a contract without its symbol was proved" >&2; exit 1; fi
grep -q 'no function symbol cc2lean_other' "$o/other.json"
mkdir "$o/count"
cat > "$o/count.c" <<'C'
static unsigned n = 5;
unsigned cc2lean_count(void) { return ++n; }
C
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/count.c" -o "$o/count.o"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -Tdata=0x30000 -e cc2lean_count "$o/count.o" -o "$o/count.elf"
echo '{"id": "count", "params": [], "returns": "u32"}' > "$o/count/contract.json"
cat > "$o/count/Contract.lean" <<'LEAN'
import CC2Lean
open CC2Lean
namespace count
def pre (_ : In) : Bool := true
def post (_ : In) (o : Out) : Bool := o.ret == 6
def contract : Contract := ⟨pre, post⟩
end count
LEAN
if bin/rv2lean prove-contract "$o/count" --elf "$o/count.elf" --out "$o/count/out" --limit 200 > "$o/count.json"; then
  echo "a theorem about the first call only counts as complete" >&2; exit 1
fi
grep -q '"label": "start-data"' "$o/count.json"
# A branch on the number of bits that x needs. RV32IMC has no instruction that counts leading zeros, so the compiler smears the
# highest set bit with shifts and ORs and counts bits with masks and a product. `pre` bounds x by a power, so the trap isn't reached.
# With a bound that is one bit too large it can be, and nothing is proved.
cat > "$o/bits.c" <<'C'
unsigned cc2lean_bits(unsigned x, unsigned k) {
  if (32 - __builtin_clz(x | 1) > k) __builtin_trap();
  return 2 * x + 1;
}
C
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/bits.c" -o "$o/bits.o"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_bits "$o/bits.o" -o "$o/bits.elf"
for case in bits toolong; do
  mkdir "$o/$case"
  echo '{"id": "bits", "params": [{"name": "x", "kind": "u32"}, {"name": "k", "kind": "u32"}], "returns": "u32"}' > "$o/$case/contract.json"
  power='k.toNat'; if [ $case = toolong ]; then power='(k.toNat + 1)'; fi
  cat > "$o/$case/Contract.lean" <<LEAN
import CC2Lean
open CC2Lean
namespace bits
def pre (i : In) : Bool := match i.scalars with
  | [x, k] => i.regions.isEmpty && 0 < k.toNat && k.toNat < 20 && x.toNat < 2 ^ $power
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [x, _] => o.regions.isEmpty && o.ret.toNat == 2 * x.toNat + 1
  | _ => false
def contract : Contract := ⟨pre, post⟩
end bits
LEAN
done
prove bits bits
python3 benchmarks/contracts/judge.py "$o/bits" "$o/bits.elf" "$o/bits/out"
if prove toolong bits; then echo "a function that can trap was proved" >&2; exit 1; fi
grep -q '"label": "inconclusive"' "$o/toolong.json"
# A shift register of 16 bits that takes in a byte through a table of 256 constants. The contract states the register by
# its single moves, as arithmetic on a word that no linear rule reaches. The run splits on the index of the table, that
# path fact fixes one byte of the word, and a table over the other byte is left. `pre` keeps the index below 16, so that
# there are 16 paths. tests/Words.lean has the ends of such paths for a register that moves the other way.
mkdir "$o/wind"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
MASK = 0x4A39
def up(r): return (2 * r ^ (r >> 15) * MASK) & 0xffff
def eight(r):
    for _ in range(8): r = up(r)
    return r
(o / 'wind.c').write_text(f"""#include <stdint.h>
static const uint16_t table[256] = {{{', '.join(hex(eight(i << 8)) for i in range(256))}}};
uint16_t cc2lean_wind(uint16_t r, uint8_t b) {{ return (uint16_t)(r << 8) ^ table[(r >> 8) ^ b]; }}
""")
(o / 'wind/Contract.lean').write_text(f"""import CC2Lean
open CC2Lean
namespace wind
def mask : Nat := {MASK}
/-- The register moves one place up. Doubling pushes its top bit out, and that bit times the mask is added without carries. -/
def move (r : BitVec 16) : BitVec 16 := BitVec.ofNat 16 (2 * r.toNat) ^^^ BitVec.ofNat 16 (r.toNat / 32768 * mask)
def pre (i : In) : Bool := match i.scalars with
  | [r, b] => i.regions.isEmpty && r.toNat < 2^12 && b.toNat < 2^4
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [r, b] => o.regions.isEmpty && o.ret.toNat == (Nat.repeat move 8 ((BitVec.setWidth 16 b <<< 8) ^^^ BitVec.setWidth 16 r)).toNat
  | _ => false
def contract : Contract := ⟨pre, post⟩
end wind
""")
(o / 'wind/contract.json').write_text(json.dumps({'id': 'wind', 'params': [
    {'name': 'r', 'kind': 'u16'}, {'name': 'b', 'kind': 'u8'}], 'returns': 'u16'}))
PY
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/wind.c" -o "$o/wind.o"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -Tdata=0x30000 -e cc2lean_wind "$o/wind.o" -o "$o/wind.elf"
bin/rv2lean prove-contract "$o/wind" --elf "$o/wind.elf" --out "$o/wind/out" --limit 200 > "$o/wind.json"
python3 benchmarks/contracts/judge.py "$o/wind" "$o/wind.elf" "$o/wind/out"
# Four levels, each graded on a scale without a branch, and the grades packed in one word. The contract states a grade by
# cases. The levels have 2^32 values together, their grades 5^4.
mkdir "$o/levels"
cat > "$o/levels.c" <<'C'
#include <stdint.h>
static uint32_t over(uint32_t b, uint32_t t) { return (t - b) >> 31; }
static uint32_t grade(uint32_t b) { return over(b, 11) + over(b, 59) + over(b, 132) + over(b, 200); }
uint32_t cc2lean_levels(const uint8_t *b) {
  return grade(b[0]) | grade(b[1]) << 5 | grade(b[2]) << 10 | grade(b[3]) << 15;
}
C
cat > "$o/levels/Contract.lean" <<'LEAN'
import CC2Lean
open CC2Lean
namespace levels
def grade (b : BitVec 8) : Nat :=
  if b.toNat < 12 then 0 else if b.toNat < 60 then 1 else if b.toNat < 133 then 2 else if b.toNat < 201 then 3 else 4
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [b] => b.length == 4
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions with
  | [[a, b, c, d]] => o.regions == i.regions && o.ret.toNat == grade a + 32 * grade b + 1024 * grade c + 32768 * grade d
  | _ => false
def contract : Contract := ⟨pre, post⟩
end levels
LEAN
echo '{"id": "levels", "params": [{"name": "b", "kind": "region"}], "returns": "u32"}' > "$o/levels/contract.json"
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/levels.c" -o "$o/levels.o"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_levels "$o/levels.o" -o "$o/levels.elf"
bin/rv2lean prove-contract "$o/levels" --elf "$o/levels.elf" --out "$o/levels/out" --limit 200 > "$o/levels.json"
python3 benchmarks/contracts/judge.py "$o/levels" "$o/levels.elf" "$o/levels/out"
# A meter of three words, with a label behind it that stays, that adds a count times a constant. The sum of 64 bits carries into the third word, and the compiler finds
# that carry by comparing the high words, with a branch for the case that they are equal. The contract speaks about one number of 96 bits.
# With another constant in the contract nothing is proved. `dial` depends on the low three bits of two words only.
cat > "$o/meter.c" <<'C'
void cc2lean_meter(unsigned total[4], unsigned frames) {
  unsigned long long low = (unsigned long long)total[1] << 32 | total[0];
  unsigned long long sum = low + frames * 48000ull;
  total[0] = sum;
  total[1] = sum >> 32;
  total[2] += sum < low;
}
unsigned cc2lean_dial(unsigned a, unsigned b) { return ((a ^ b) - 3 * b) & 7; }
C
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/meter.c" -o "$o/meter.o"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_meter "$o/meter.o" -o "$o/meter.elf"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_dial "$o/meter.o" -o "$o/dial.elf"
for rate in 48000 48001; do
  d="$o/meter$rate"; mkdir "$d"
  echo '{"id": "meter", "params": [{"name": "total", "kind": "region"}, {"name": "frames", "kind": "u32"}], "returns": "void"}' > "$d/contract.json"
  cat > "$d/Contract.lean" <<LEAN
import CC2Lean
open CC2Lean
namespace meter
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [total] => n.toNat < 2^32 && total.length == 16
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n], [total], [total'] => total' == splice total 0 (bytes 12 (le (slice total 0 12) + n.toNat * $rate))
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end meter
LEAN
done
prove meter48000 meter
python3 benchmarks/contracts/judge.py "$o/meter48000" "$o/meter.elf" "$o/meter48000/out"
if prove meter48001 meter; then echo "a meter with another rate was proved" >&2; exit 1; fi
mkdir "$o/dial"
echo '{"id": "dial", "params": [{"name": "a", "kind": "u32"}, {"name": "b", "kind": "u32"}], "returns": "u32"}' > "$o/dial/contract.json"
cat > "$o/dial/Contract.lean" <<'LEAN'
import CC2Lean
open CC2Lean
namespace dial
def pre (i : In) : Bool := match i.scalars with
  | [a, b] => i.regions.isEmpty && a.toNat < 2^32 && b.toNat < 2^32
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [a, b] => o.regions.isEmpty && o.ret.toNat == (((a.toNat % 8) ^^^ (b.toNat % 8)) + 5 * (b.toNat % 8)) % 8
  | _ => false
def contract : Contract := ⟨pre, post⟩
end dial
LEAN
prove dial dial
python3 benchmarks/contracts/judge.py "$o/dial" "$o/dial.elf" "$o/dial/out"
# The statement is the general one, over the bytes of this file, and uses the three standard axioms.
cat > "$o/Check.lean" <<'LEAN'
import Meetssplit
open RV2Lean.Contract RV2Lean.Meetssplit
example : ∀ i ps s, split.contract.pre i = true → Entry target i ps s →
    ∃ t, Run (tick target.code) (look s 1) s t ∧ Exit target split.contract i ps s t := meets
example : ∃ i ps s, split.contract.pre i = true ∧ Entry target i ps s := inhabited
-- A region may end one byte below the end of the address space, and not at the end.
example (m : List (Fin 256)) (h : m.length = 4294967296) (b : byteAt m 4294967294 = 7) : Regions m [4294967294] [[7#8]] := by
  refine ⟨by decide, .inr (by simp [h]), fun j hj => ?_, trivial⟩
  obtain rfl : j = 0 := by simp at hj; omega
  exact b
example (m : List (Fin 256)) : ¬ Regions m [4294967295] [[7#8]] := fun h => absurd h.1 (by decide)
-- No pointer is null, whatever the length of the region.
example (T : Target) (r : List (BitVec 8)) (s : Machine.RiscV.State) : ¬ Entry T ⟨[], [r]⟩ [0] s := fun e => e.nonnull (by simp)
LEAN
LEAN_PATH="$PWD/.lake/build/lib/lean:$o/good/out" lean -DwarningAsError=true "$o/Check.lean"
python3 - "$o" <<'PY'
import json, sys
r = json.load(open(f'{sys.argv[1]}/good.json'))
assert r['label'] == 'unconditional' and set(r['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
PY
# A separate process judges the compiled theorem. It refuses other bytes, another claim and an extra axiom.
judge() { python3 benchmarks/contracts/judge.py "$o/good" "$o/split.elf" "$o/$1/out"; }
judge good
python3 - "$o" <<'PY'
import pathlib, shutil, sys
o = pathlib.Path(sys.argv[1])
good = (o / 'good/out/Meetssplit.lean').read_text()
a, b = good.index('set_option maxHeartbeats 0 in'), good.index('end RV2Lean.Meetssplit')
fake = 'axiom cheat : False\ntheorem meets : Meets target split.contract := cheat.elim\ntheorem inhabited : ∃ i ps s, split.contract.pre i = true ∧ Entry target i ps s := cheat.elim\n'
claim = good.replace('theorem inhabited : ∃ i ps s, split.contract.pre i = true ∧ Entry target i ps s := by', 'theorem inhabited : True := trivial\ntheorem other : ∃ i ps s, split.contract.pre i = true ∧ Entry target i ps s := by')
for case, text in (('axiom', good[:a] + 'set_option maxHeartbeats 0 in\n' + fake + good[b:]), ('claim', claim.replace('#print axioms inhabited', ''))):
    d = o / case / 'out'
    d.mkdir(parents=True)
    shutil.copy(o / 'good/out/Contractsplit.olean', d)
    (d / 'Meetssplit.lean').write_text(text)
d = o / 'bytes/out'
shutil.copytree(o / 'good/out', d)
# The module on disk is right, and the compiled one is about another entry.
(d / 'Meetssplit.lean').write_text(good.replace('entry := 0x', 'entry := 0x1', 1).split('set_option maxHeartbeats 0 in')[0] + 'set_option maxHeartbeats 0 in\n' + fake + good[b:])
(o / 'bytes.lean').write_text(good)
PY
for case in axiom claim bytes; do
  (cd "$o/$case/out" && LEAN_PATH="$OLDPWD/.lake/build/lib/lean:." lean -o Meetssplit.olean Meetssplit.lean > /dev/null)
done
cp "$o/bytes.lean" "$o/bytes/out/Meetssplit.lean"
for case in axiom claim bytes; do
  if judge "$case" > "$o/$case.judge"; then echo "the judge accepted $case" >&2; exit 1; fi
done
grep -q 'uses the axiom' "$o/axiom.judge"
grep -q 'claims something else' "$o/claim.judge"
grep -q 'differs from the ELF file' "$o/bytes.judge"
# A contract that the bytes do not meet is refuted in Lean from one input: `wrong` asks for another value.
echo '{"split": {"scalars": [4660], "regions": [[7, 8, 9]]}}' > "$o/input.json"
refute() { bin/rv2lean prove-contract "$o/$1" --elf "$o/split.elf" --out "$o/$1/refute" --counterexample "$o/input.json" --limit 200 > "$o/$1.refute.json" || true; }
refuted() { python3 benchmarks/contracts/judge.py "$o/$1" "$o/split.elf" "$o/$2/refute" refuted; }
refute wrong
grep -q '"refuted": true' "$o/wrong.refute.json"
refuted wrong wrong
cat > "$o/Negation.lean" <<'LEAN'
import Refutessplit
open RV2Lean.Contract RV2Lean.Refutessplit
example : ¬ ∀ i ps s, split.contract.pre i = true → Entry target i ps s →
    ∃ t, Run (tick target.code) (look s 1) s t ∧ Exit target split.contract i ps s t := refuted
LEAN
LEAN_PATH="$PWD/.lake/build/lib/lean:$o/wrong/refute" lean -DwarningAsError=true "$o/Negation.lean"
# The same input does not refute the true contract. The command then goes on to the proof.
refute good
grep -q '"refuted": false' "$o/good.refute.json"
grep -q '"label": "unconditional"' "$o/good.refute.json"
# Nor does it in a folder where the false contract was refuted just before: the contract is compiled again each time,
# and no theorem of the earlier run is left for the judge.
cp -r "$o/wrong/refute" "$o/reuse"
bin/rv2lean prove-contract "$o/good" --elf "$o/split.elf" --out "$o/reuse" --counterexample "$o/input.json" --limit 200 > "$o/reuse.json" || true
grep -q '"refuted": false' "$o/reuse.json"
if python3 benchmarks/contracts/judge.py "$o/good" "$o/split.elf" "$o/reuse" refuted > "$o/reuse.judge"; then
  echo "a refutation of the true contract was accepted in a reused folder" >&2; exit 1
fi
# The judge takes the contract from the folder it is given, not from what lies compiled next to the theorem. So it refuses
# the accepted module, with the false contract still compiled beside it, as a refutation of the true contract, and the
# proof of the true contract as a proof of the false one. It also refuses a negation that rests on another axiom, and
# one about a target with a smaller frame.
python3 - "$o" <<'PY'
import pathlib, shutil, sys
o = pathlib.Path(sys.argv[1])
real = (o / 'wrong/refute/Refutessplit.lean').read_text()
head = real[:real.index('set_option maxHeartbeats 0 in')]
fake = 'axiom cheat : False\ntheorem refuted : ¬ Meets target split.contract := cheat.elim\nend RV2Lean.Refutessplit\n'
for case, text in (('forged', head + fake), ('small', head.replace('frame := 4096', 'frame := 0') + fake)):
    d = o / case / 'refute'
    d.mkdir(parents=True)
    shutil.copy(o / 'good/out/Contractsplit.olean', d)
    (d / 'Refutessplit.lean').write_text(text)
shutil.copytree(o / 'wrong/refute', o / 'swap/refute')
shutil.copytree(o / 'good/out', o / 'claimed/out')
PY
if python3 benchmarks/contracts/judge.py "$o/wrong" "$o/split.elf" "$o/claimed/out" > "$o/claimed.judge"; then
  echo "the judge accepted the proof of one contract for another" >&2; exit 1
fi
grep -q 'refused' "$o/claimed.judge"
for case in forged small; do
  (cd "$o/$case/refute" && LEAN_PATH="$OLDPWD/.lake/build/lib/lean:." lean -o Refutessplit.olean Refutessplit.lean > /dev/null)
done
for case in swap forged small; do
  if refuted good "$case" > "$o/$case.judge"; then echo "the judge accepted the refutation $case" >&2; exit 1; fi
done
grep -q 'refused' "$o/swap.judge"
grep -q 'uses the axiom' "$o/forged.judge"
grep -q 'must use the frame' "$o/small.judge"
# Loops whose number of iterations is an argument.
tests/loops.sh
tests/tables.sh
tests/rounds.sh
tests/runs.sh
tests/long.sh
