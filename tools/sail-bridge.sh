#!/bin/bash
# Recheck the same model sources against the Sail-generated RV32 Lean model.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$PWD/build/bridge
mkdir -p "$out"/{Logic,Machine/RiscV/Model,Machine/RiscV/Decode}
rev=a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a
src=${1:-$PWD/build/leanrv}
if [[ ! -d $src && $# == 0 ]]; then
  git init "$src"
  git -C "$src" fetch --depth=1 https://github.com/NethermindEth/sail-riscv-lean.git "$rev"
  git -C "$src" checkout --detach FETCH_HEAD
fi
src=$(realpath "$src")
test "$(git -C "$src" rev-parse HEAD)" = "$rev"
git -C "$src" diff --exit-code HEAD -- LeanRV32D lean-toolchain lakefile.toml
(cd vendor && sha256sum -c SHA256SUMS)
if [[ -n ${LEAN426_BIN:-} ]]; then export PATH="$LEAN426_BIN:$PATH"; fi
(cd "$src" && lake build LeanRV32D.InstsEnd)
compiler="$(cd "$src" && lean --print-prefix)/bin/lean"
"$compiler" --version | grep 'version 4.26.0'
export LEAN_PATH="$out:$src/.lake/build/lib/lean"
for mod in Logic/Model Machine/RiscV/Model/Specification Machine/RiscV/Decode/Decode; do
  (cd vendor && "$compiler" -o "$out/$mod.olean" "$mod.lean")
done
mkdir -p "$out"/{RV2Lean,Generated}
"$compiler" --tstack=90000 -DwarningAsError=true -R bridge -o "$out/Correspondence.olean" bridge/Correspondence.lean
"$compiler" --tstack=90000 -DwarningAsError=true bridge/Integer.lean
for mod in Core Ops; do
  "$compiler" --tstack=90000 -o "$out/RV2Lean/$mod.olean" "RV2Lean/$mod.lean"
done
# Lean 4.26 spelling for the two ite lemmas, and only the dependencies
# used by this certificate. Leave the image and the proof terms intact.
sed 's/^import RV2Lean.Rules$/import RV2Lean.Ops/;s/ite_eq_left/if_pos/g;s/ite_eq_right/if_neg/g' \
  Generated/CBigger.lean >"$out/Generated/CBigger.lean"
(cd "$out" && "$compiler" --tstack=90000 -DwarningAsError=true -o Generated/CBigger.olean Generated/CBigger.lean)
"$compiler" --tstack=90000 -DwarningAsError=true bridge/Maximum.lean
