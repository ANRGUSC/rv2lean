#!/bin/bash
# scratch: the ARM2Lean control seat_zone, built for RV32, with the prover of this branch and with that of a base commit, on one machine
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH; o=build/seat; mkdir -p $o/c; cp scratch/seat/seat_zone.lean $o/c/Contract.lean
echo '{"id": "seat_zone", "params": [{"name": "seat", "kind": "u32"}], "returns": "u32"}' > $o/c/contract.json
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -Dseat_zone=cc2lean_seat_zone -c scratch/seat/seat_zone.c -o $o/s.o; ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_seat_zone $o/s.o -o $o/s.elf
run() { lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > "$ADHOC_OUT/build-$1.txt" 2>&1 || echo "$1 build failed"
  for k in 1 2 3; do bin/rv2lean prove-contract $o/c --elf $o/s.elf --out $o/out --limit 300 > $o/s.json; python3 -c 'import json,sys; j=json.load(open("build/seat/s.json")); print(sys.argv[1],j["id"],j["label"],j["seconds"],j["cause"][:80])' $1 | tee -a "$ADHOC_OUT/seat.txt"; done
  python3 benchmarks/contracts/judge.py $o/c $o/s.elf $o/out > $o/j.txt 2>&1 && echo "$1 judge accepted" | tee -a "$ADHOC_OUT/seat.txt"; }
run head
git fetch -q --depth 1 https://github.com/ANRGUSC/rv2lean "$1" && git checkout -q FETCH_HEAD -- RV2Lean && rm -f RV2Lean/ContractRuns.lean && run base
