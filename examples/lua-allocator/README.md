# RV2Lean: actual Lua allocator callback pilot

**Result:** Lean checked a restricted end-to-end return and memory-frame proof for the original RV32IM `luaM_free_` instruction bytes in a complete upstream Lua CLI cross-build, including the actual default Lua allocator callback and Picolibc's non-null free path. No provider contract remains to be supplied as an assumption. This does not add a result to the frozen 985/1,000 benchmark and does not prove Lua, the heap invariant, or every allocator path.

## Provenance

- RV2Lean: ANRGUSC/rv2lean @ `5beccf132e07acb29a9901f01c631b265acf996e`, the measured base for the alternate-link fix. Lean 4.35.0 from its toolchain file.
- Lua CLI: upstream lua/lua tag v5.4.8 @ `6e22fedb74cf0c9b6656e9fce8b7331db847c605`. No changes to Lua or allocator source. GCC 14.2.0 Debian package `14.2.0+19`, binutils `2.44-3+7+b1`, Picolibc Debian `1.8.10-2`.
- The script sets an RV32IM-only build, assigns in-model flash and RAM addresses, and binds the unrelated missing `rename` symbol to Picolibc's existing semihost implementation. It does not inject or substitute a memory allocator.
- Full Lua ELF SHA-256: `5fd2b871d0a4099466b5cac82440a273bad919e00749bc09a2d11ec4e98023a6` in the measured build. The frontend's selected copy changes exactly the ELF e_entry field, not any bytes in a LOAD segment. The proof's 66 selected instruction cells were compared byte for byte with the original full ELF.

## Binding and domain

Source inspection and linked disassembly independently establish that `luaL_newstate` passes `l_alloc` (0x13084), `lua_newstate` stores the pointer in the live global state, and `luaM_free_` loads that slot before an indirect jump at 0x27be0. `l_alloc` routes the size-zero operation to the linked Picolibc `free` (0x44664). This establishes where the shipped binding originates, not that no code could ever change it in a different application.

An independent Unicorn RV32 replay loaded the CLI's ELF, initialized its data image, GP, TP and stack, invoked actual `luaL_newstate` and `lua_close`, and modeled four timing-only semihost operations. The first non-null free with empty initial free-list has block 0x80d60, old size 32, allocator 0x13084, and allocator header 0x30. The replay is a witness for proposing a layout, not a proof of boot, constructor reachability, or the environment. The Lean theorem is quantified over accepted entry registers and RAM, explicitly checks the actual target, and carries no opaque external provider. Four branches are explicitly refused. The loaded theorem's byte correspondence and frame properties do not imply a portable allocator specification or a theorem for all program states.

For every state in the replay-derived layout, the supplemental Lean theorem checks that the freed block becomes the free-list head, its next link is zero, and Lua's GC debt decreases from 2,411 to 2,379. A negative control changing the callback pointer from `0x13084` to `0x13088` is rejected by Lean. The axiom audit lists only the three standard Lean axioms; neither the proof nor the negative control uses `sorryAx` or a native-computation axiom.

## Why one change was needed

Picolibc's compiled `free` uses the GCC `__riscv_save_0` helper via the alternative link register x5/t0. Unmodified RV2Lean found the 66-step trace but incorrectly treated `jr t0` as a jump into the callee's continuation when forming the helper summary; the resulting Lean checker soundly rejected the proposed layout. The patch recognizes only trace-consistent, nested x5 returns as untrusted candidates and feeds them into existing checked alternate-return support. The emitted Lean proof still checks the effective target, decoded instructions, return and frame. No change to Lean semantics.

## Reproduce

Start from the repository root. Use a scratch directory so generated files stay out of the source tree; optionally use a disposable checkout to keep the generated `Pilot.lean` separate. Unpack the pinned Debian packages (`gcc-riscv64-unknown-elf`, `binutils-riscv64-unknown-elf`, `picolibc-riscv64-unknown-elf`) into that scratch directory's `sysroot` using `dpkg-deb -x`. On a disk-constrained system, only the Picolibc headers, linker script and `lib/rv32im/ilp32` are necessary. Put Lean 4.35.0 in PATH. Lua and Picolibc are built or installed separately and are not redistributed here; see [Lua's license](https://www.lua.org/license.html) and the [Picolibc project and licensing](https://github.com/picolibc/picolibc).
```sh
repo="$(pwd)"
scratch=/path/to/disposable/scratch   # already contains sysroot
cp "$repo"/examples/lua-allocator/{build-lua.sh,proof-pilot.py,run-init.py,run-proof.py,verify-bytes.py,Effects.lean} "$scratch/"
git clone --local "$repo" "$scratch/rv2lean"
cd "$scratch"
git clone --depth 1 --branch v5.4.8 https://github.com/lua/lua.git lua
test "$(git -C lua rev-parse HEAD)" = 6e22fedb74cf0c9b6656e9fce8b7331db847c605
python3 -m venv venv
venv/bin/pip install pyelftools==0.33 unicorn==2.1.4
bash build-lua.sh
venv/bin/python run-init.py
venv/bin/python run-proof.py
(cd rv2lean && ../venv/bin/python -m unittest discover -s tests -p 'test_realize.py' -v)
```
To replay the effect and axiom checks from the bundle root:
```sh
(cd rv2lean
 lake env lean -DwarningAsError=true -o ../Pilot.olean Pilot.lean
 lake env bash -c 'LEAN_PATH="$PWD/..:$LEAN_PATH" lean -M2048 -s262144 -DwarningAsError=true --root=.. ../Effects.lean')
```
The proof is generated locally; no generated proof output or binary is checked in. Existing `tests/realize.sh` and `tests/provider_bank.sh` also passed with Clang/LLD 19.1.7. The timed replay (not compiler/toolchain installation) took 1.570 seconds with about 815 MiB maximum child-process RSS.

## Recommendation

Go on a second real application if the goal is closing callbacks in practical closed builds. Generalize the repeatable inputs first: load actual application/binary link layout, recover candidate pointer assignments from code or relocations, and validate the same binding over multiple feasible initialization paths. Separate proof outcomes by path breadth, whether startup provenance was proved, and whether metadata was proposed manually. Do not try to convert absent callback bytes in the old benchmark into original-image proofs by linking example implementations.
