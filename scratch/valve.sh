#!/bin/bash
# scratch: valve_frame of the generator (own example): one table byte for eight inputs, low bits used again
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH; o=build/runs; bash tests/runs.sh none >/dev/null 2>&1; mkdir -p $o/valve
python3 - <<'P'
import json,pathlib
o=pathlib.Path('build/runs'); j=json.loads((o/'examples.json').read_text())['valve_frame']; d=o/'valve'
(d/'contract.json').write_text(json.dumps({'id':'valve_frame','params':[{'name':'x','kind':'u32'},{'name':'cmd','kind':'region','mode':'inout'}],'returns':'u32'}))
(d/'Contract.lean').write_text('import CC2Lean\nopen CC2Lean\nnamespace valve_frame\nset_option maxRecDepth 100000 in\ndef runs : List (Nat × Nat) := ['+', '.join(f'({a}, {v})' for a,v in j['runs'])+f''']
def soil (x : Nat) : Nat := if x ≤ {j['hi']} then runs.foldl (fun acc r => if x < r.1 then acc else r.2) {j['default']} else {j['outside']}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [c] => x.toNat < 2^32 && c.length == 4
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [c] => let k := soil x.toNat; let p := 120 + 35 * k; let a := 8 * k + x.toNat % 8
    o.ret.toNat == p && c == [BitVec.ofNat 8 a, BitVec.ofNat 8 p, BitVec.ofNat 8 (p / 256), BitVec.ofNat 8 (a + p % 256 + p / 256)]
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end valve_frame
''')
P
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -Dvalve_frame=cc2lean_valve_frame -c $o/valve_frame.c -o $o/v.o; ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_valve_frame $o/v.o -o $o/v.elf
bin/rv2lean prove-contract $o/valve --elf $o/v.elf --out $o/valve/out --limit 300 > $o/v.json; python3 -c 'import json; j=json.load(open("build/runs/v.json")); print(j["id"],j["label"],j["seconds"],j["cause"][:60])'
