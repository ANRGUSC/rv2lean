#!/bin/bash
# build.sh OUT: three images of the same functions. mill: two writable segments, four writable sections, padding. ro: .trim in a read-only segment. rwx: .trim in a writable code segment
set -e
o=$1; here=$(dirname "$0"); C=$(command -v clang-18 || command -v clang-19 || command -v clang); L=$(command -v ld.lld-18 || command -v ld.lld-19 || command -v ld.lld)
mkdir -p "$o"
cp "$here/mill.ld" "$o/mill.ld"
sed 's/b PT_LOAD FLAGS(6)/b PT_LOAD FLAGS(4)/' "$here/mill.ld" > "$o/ro.ld"
sed -e '/\.trim/d' -e 's/^\(.*\.text : .*\)$/\1\n  . = 0x20400; .trim : { *(.trim) } :t/' -e 's/b PT_LOAD FLAGS(6); //' -e 's/FLAGS(5)/FLAGS(7)/' "$here/mill.ld" > "$o/rwx.ld"
$C --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$here/mill.c" -o "$o/mill.o"
for v in mill ro rwx; do $L --no-relax -m elf32lriscv -T "$o/$v.ld" -e cc2lean_weigh "$o/mill.o" -o "$o/$v.elf"; done
