#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$PWD/sysroot/usr/bin:$PATH"
p="$PWD/sysroot/usr/lib/picolibc/riscv64-unknown-elf"
lib="$p/lib/rv32im/ilp32"
sed -E 's/text PT_LOAD;/text PT_LOAD FLAGS(5);/; s/ram_init PT_LOAD;/ram_init PT_LOAD FLAGS(6);/; s/ram PT_LOAD;/ram PT_LOAD FLAGS(6);/' "$p/lib/picolibc.ld" > pilot.ld
root="$PWD"
cd lua
mapfile -t sources < <(printf '%s\n' *.c | grep -Ev '^(ltests|onelua|luac)\.c$')
riscv64-unknown-elf-gcc -march=rv32im -mabi=ilp32 -Os -fno-inline -ffunction-sections -fdata-sections -isystem "$p/include" -nostdlib "$lib/crt0-semihost.o" -T "$root/pilot.ld" -Wl,--gc-sections,--no-relax,--defsym=__flash=0x10000,--defsym=__ram=0x80000,--defsym=__ram_size=0x80000,-Map=../lua.map -Wl,--defsym=rename=sys_semihost_rename,-u,sys_semihost_rename "${sources[@]}" -L "$lib" -Wl,--start-group -lgcc -lc -lsemihost -Wl,--end-group -o ../lua.elf
riscv64-unknown-elf-readelf -hl ../lua.elf
riscv64-unknown-elf-nm -n ../lua.elf | grep -E ' l_alloc$| luaM_free_$| (luaL_newstate|lua_newstate|lua_setallocf|free|realloc)$'
