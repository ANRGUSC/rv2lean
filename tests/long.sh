#!/bin/bash
# long.sh [CASE...]: loops with a summary where one of these is in the way, and functions whose run is long.
#   beads   a loop reads one byte more than the loop before has filled; that byte was stored by itself
#   dial    a length is shifted up next to a small kind, stored, and read back as the bound of a loop
#   ledger  a long run after a loop that has a summary: the proof takes the run with summaries first
#   jar     a run as long in which no loop has a summary: the proof unrolls, as before
# and three wrong contracts of beads and dial. All functions are written for this test, each from one sentence above.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/long
rm -rf "$o"
mkdir -p "$o"
cat > "$o/long.c" <<'C'
typedef unsigned u; typedef unsigned char b;
/* a string of n beads in rising shades, a clasp of shade 200 behind the last one, and the whole string seen through a tinted glass */
void cc2lean_beads(u n, b shade, b *view) {
  static b string[301];
  for (u i = 0; i < n; i++) string[i] = shade + i;
  string[n] = 200;
  for (u i = 0; i <= n; i++) view[i] = string[i] ^ 21;
}
/* a dial word: the number of lit lamps from bit 3 on, the colour below; the lamps are lit by what the word says */
void cc2lean_dial(u lamps, b colour, b *row) {
  static volatile unsigned short word;
  word = lamps << 3 | 5;
  u w = word;
  for (u i = 0; i < w >> 3; i++) row[i] = colour + (w & 7);
}
/* a mark for each day, then 1600 turns of a mill that no day changes */
u cc2lean_ledger(u days, b mark, u limit, b *book) {
  u x = 7;
  for (u d = 0; d < days; d++) book[d] = mark;
  for (u j = 0; j < 1600; j++) { x = 5 * x + 1; __asm__("" : "+r"(x)); }
  return x;
}
/* yeast in a jar: 16 feedings an hour, each turns x grams into 5x + 1 */
u cc2lean_jar(u hours) {
  u x = 7;
  for (u h = 0; h < hours; h++) for (u j = 0; j < 16; j++) { x = 5 * x + 1; __asm__("" : "+r"(x)); }
  return x;
}
C
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -fno-builtin -ffreestanding -ffunction-sections -c "$o/long.c" -o "$o/long.o"
for f in beads dial ledger jar; do ld.lld-19 --no-relax --gc-sections -m elf32lriscv -Ttext=0x20000 -Tdata=0x30000 -e cc2lean_$f "$o/long.o" -o "$o/$f.elf"; done
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
def mill(n, x=7):
    for _ in range(n): x = (5 * x + 1) % 2 ** 32
    return x
P = lambda *k: [{'name': n, 'kind': t} for n, t in k]
beads = P(('n', 'u32'), ('shade', 'u8'), ('view', 'region')), 'void', '[n, shade], [view]', 'n.toNat ≤ 300 && shade.toNat < 256 && view.length == 301', \
    "view' == (List.range n.toNat).map (fun i => BitVec.ofNat 8 (shade.toNat + i) ^^^ 21) ++ [BitVec.ofNat 8 CLASP] ++ view.drop (n.toNat + 1)"
dial = P(('lamps', 'u32'), ('colour', 'u8'), ('row', 'region')), 'void', '[lamps, colour], [row]', 'lamps.toNat ≤ 300 && colour.toNat < 256 && row.length == 300', \
    "row' == List.replicate (lamps.toNat - LESS) (BitVec.ofNat 8 (colour.toNat + 5)) ++ row.drop (lamps.toNat - LESS)"
ledger = P(('days', 'u32'), ('mark', 'u8'), ('limit', 'u32'), ('book', 'region')), 'u32', '[days, mark, limit], [book]', \
    'days.toNat ≤ limit.toNat && limit.toNat ≤ 16 && mark.toNat < 256 && book.length == 16', \
    f"o.ret.toNat == {mill(1600)} && book' == List.replicate days.toNat (BitVec.ofNat 8 mark.toNat) ++ book.drop days.toNat"
jar = P(('hours', 'u32')), 'u32', '[hours], []', 'hours.toNat ≤ 64', 'o.ret.toNat == feed (16 * hours.toNat) 7'
for case, (params, ret, names, pre, post), at in (
        ('beads', beads, {'CLASP': 200 ^ 21}), ('beads-clasp', beads, {'CLASP': 200}), ('dial', dial, {'LESS': 0}), ('dial-less', dial, {'LESS': 1}),
        ('ledger', ledger, {}), ('jar', jar, {})):
    f, d = case.split('-')[0], o / case
    d.mkdir()
    for a, b in at.items(): post = post.replace(a, str(b))
    out = names.replace(']', "']").split(', [')[1] if '[]' not in names else ']'
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': params, 'returns': ret}))
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {f}
def feed : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => feed n ((5 * x + 1) % 2 ^ 32)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {names} => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | {names}, [{out} => {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end {f}
''')
    # one input that shows that the premises can hold
    import struct
    size = {'beads': 301, 'dial': 300, 'ledger': 16}.get(f)
    sc = {'beads': [2, 3], 'dial': [2, 3], 'ledger': [2, 3, 4], 'jar': [2]}[f]
    (d / 'samples.bin').write_bytes(b''.join(struct.pack('<Q', v) for v in sc) + (struct.pack('<I', size) + bytes(size) if size else b''))
PY
wanted="${*:-beads dial ledger jar beads-clasp dial-less}"
for case in $wanted; do
  f=${case%-*}
  bin/rv2lean prove-contract "$o/$case" --elf "$o/$f.elf" --samples "$o/$case/samples.bin" --out "$o/$case/out" --limit 300 > "$o/$case.json" && ok=yes || ok=no
  echo "$case $ok $(python3 -c 'import json,sys; j=json.load(open(sys.argv[1])); print(j["label"], j["seconds"], j.get("route", "-"))' "$o/$case.json")"
  case $case in
    *-*) [ $ok = no ] || { echo "a wrong contract was proved: $case" >&2; exit 1; } ;;
    *) [ $ok = yes ] || { cut -c1-600 "$o/$case.json" >&2; exit 1; }
       python3 benchmarks/contracts/judge.py "$o/$case" "$o/$f.elf" "$o/$case/out" > "$o/judge.txt" || { cat "$o/judge.txt" >&2; exit 1; } ;;
  esac
  case $case in
    ledger) grep -q '"route": "summaries"' "$o/$case.json" || { echo "ledger took another route" >&2; exit 1; } ;;
    jar) ! grep -q '"route"' "$o/$case.json" || { echo "jar took another route" >&2; exit 1; } ;;
  esac
done
echo 'long runs and loops over what other loops and single stores have left'
