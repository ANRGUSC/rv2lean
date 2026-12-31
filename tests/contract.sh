#!/bin/bash
# prove-contract closes two true contracts over linked bytes and none of three broken ones. A theorem
# that needs the start value of a global is conditional, and a missing symbol is refused. A false contract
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
grep -q '"label": "conditional"' "$o/count.json"
# A step of a 16-bit checksum through a table of 256 constants. The contract states it by the polynomial, as eight
# shift-and-XOR steps on a word that no linear rule reaches. The run splits on the index of the table, a path fact
# fixes one byte of that word, and what is left of each path is a table over the other byte. `pre` keeps the index
# below 16, so that the test has 16 paths and not 256.
mkdir "$o/fold"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
def step(c): return ((c << 1) ^ 0x8005 if c & 0x8000 else c << 1) & 0xffff
def eight(c):
    for _ in range(8): c = step(c)
    return c
table = ', '.join(f'{eight(i << 8):#06x}' for i in range(256))
(o / 'fold.c').write_text(f'''#include <stdint.h>
static const uint16_t table[256] = {{{table}}};
uint16_t cc2lean_fold(uint16_t s, uint8_t b) {{ return (uint16_t)(s << 8) ^ table[(s >> 8) ^ b]; }}
''')
(o / 'fold/Contract.lean').write_text('''import CC2Lean
open CC2Lean
namespace fold
def step (c : BitVec 16) : BitVec 16 := if c.msb then (c <<< 1) ^^^ 0x8005#16 else c <<< 1
def pre (i : In) : Bool := match i.scalars with
  | [s, b] => i.regions.isEmpty && s.toNat < 2^12 && b.toNat < 2^4
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [s, b] => o.regions.isEmpty && o.ret == (Nat.repeat step 8 (s.truncate 16 ^^^ ((b.truncate 8).zeroExtend 16 <<< 8))).zeroExtend 64
  | _ => false
def contract : Contract := ⟨pre, post⟩
end fold
''')
(o / 'fold/contract.json').write_text(json.dumps({'id': 'fold', 'params': [
    {'name': 's', 'kind': 'u16'}, {'name': 'b', 'kind': 'u8'}], 'returns': 'u16'}))
PY
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/fold.c" -o "$o/fold.o"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -Tdata=0x30000 -e cc2lean_fold "$o/fold.o" -o "$o/fold.elf"
bin/rv2lean prove-contract "$o/fold" --elf "$o/fold.elf" --out "$o/fold/out" --limit 200 > "$o/fold.json"
python3 benchmarks/contracts/judge.py "$o/fold" "$o/fold.elf" "$o/fold/out"
# All 128 bits of x * a + c on 64-bit x and c, from 32-bit products whose carries are comparisons. No solver for linear
# facts closes it as it stands: the machine words and the contract get one normal form as sums of products and quotients.
# And a branch that compares with a count of leading zeros, which RV32IMC computes without a branch from shifts, ORs and a
# population count: `pre` bounds the number, so the branch goes one way.
cat > "$o/words.c" <<'C'
#include <stdint.h>
void cc2lean_wide(uint64_t x, uint64_t c, uint32_t *out) {
  uint64_t lo = (uint32_t)x, hi = x >> 32;
  uint64_t p = lo * 0x4c957f2du, q = lo * 0x5851f42du, r = hi * 0x4c957f2du, s = hi * 0x5851f42du;
  uint64_t t = (p >> 32) + (uint32_t)q + (uint32_t)r;
  uint64_t l = (t << 32) | (uint32_t)p, h = s + (q >> 32) + (r >> 32) + (t >> 32);
  uint64_t z = l + c;
  h += z < l;
  out[0] = z; out[1] = z >> 32; out[2] = h; out[3] = h >> 32;
}
uint32_t cc2lean_width(uint32_t x, uint32_t k) {
  if ((39u - __builtin_clz(x | 1)) >> 3 > k) __builtin_trap();
  return x;
}
C
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$o/words.c" -o "$o/words.o"
mkdir "$o/wide" "$o/width"
cat > "$o/wide/Contract.lean" <<'LEAN'
import CC2Lean
open CC2Lean
namespace wide
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [out] => out.length == 16
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x, c], [out] => out == bytes 16 (0x5851f42d4c957f2d * x.toNat + c.toNat)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end wide
LEAN
echo '{"id": "wide", "params": [{"name": "x", "kind": "u64"}, {"name": "c", "kind": "u64"}, {"name": "out", "kind": "region"}], "returns": "void"}' > "$o/wide/contract.json"
cat > "$o/width/Contract.lean" <<'LEAN'
import CC2Lean
open CC2Lean
namespace width
def pre (i : In) : Bool := match i.scalars with
  | [x, k] => i.regions.isEmpty && 1 ≤ k.toNat && k.toNat ≤ 4 && x.toNat < 256 ^ k.toNat
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [x, _] => o.regions.isEmpty && o.ret.toNat == x.toNat
  | _ => false
def contract : Contract := ⟨pre, post⟩
end width
LEAN
echo '{"id": "width", "params": [{"name": "x", "kind": "u32"}, {"name": "k", "kind": "u32"}], "returns": "u32"}' > "$o/width/contract.json"
for case in wide width; do
  ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_$case "$o/words.o" -o "$o/$case.elf"
  prove $case $case
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$case.elf" "$o/$case/out"
done
# With one byte less, the number may be too long and the function traps. That isn't proved.
mkdir "$o/long"
sed 's/256 ^ k.toNat/256 ^ (k.toNat + 1)/' "$o/width/Contract.lean" > "$o/long/Contract.lean"
cp "$o/width/contract.json" "$o/long/"
if prove long width; then echo "a function that may trap was proved" >&2; exit 1; fi
grep -q '"label": "inconclusive"' "$o/long.json"
# The statement is the general one, over the bytes of this file, and uses the three standard axioms.
cat > "$o/Check.lean" <<'LEAN'
import Meetssplit
open RV2Lean.Contract RV2Lean.Meetssplit
example : ∀ i ps s, split.contract.pre i = true → Entry target i ps s →
    ∃ t, Run (tick target.code) (look s 1) s t ∧ Exit target split.contract i ps s t := meets
example : ∃ i ps s, split.contract.pre i = true ∧ Entry target i ps s := inhabited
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
