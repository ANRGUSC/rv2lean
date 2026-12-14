#!/bin/bash
# Recheck the same model sources against the Sail-generated RV32 Lean model.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${SAIL_ZCA:-0}" in
  0) out=$PWD/build/bridge ;;
  1) out=$PWD/build/bridge-c ;;
  *) echo 'Set SAIL_ZCA to 0 or 1' >&2; exit 1 ;;
esac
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
(cd artifacts && sha256sum -c SHA256SUMS && cd imc && sha256sum -c SHA256SUMS)
if [[ ${SAIL_ZCA:-0} == 1 ]]; then
  # The pinned translation hardwires Zca off. Archive a clean, separate
  # variant and change exactly the capability bit, never the decoder.
  variant=$out/source
  mkdir -p "$variant"
  git -C "$src" archive "$rev" LeanRV32D lake-manifest.json lakefile.toml lean-toolchain |
    tar -xf - -C "$variant"
  capability="$variant/LeanRV32D/Extensions.lean"
  test "$(grep -cx '  | Ext_Zca => false' "$capability")" = 1
  sed -i 's/^  | Ext_Zca => false$/  | Ext_Zca => true/' "$capability"
  src=$variant
fi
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
check_module() {
  "$compiler" --tstack=90000 -DwarningAsError=true -R bridge -o "$out/$1.olean" "bridge/$1.lean"
}
check_module Maximum
sed 's/ite_eq_left/if_pos/g;s/ite_eq_right/if_neg/g' RV2Lean/Compressed.lean >"$out/RV2Lean/Compressed.lean"
(cd "$out" && "$compiler" --tstack=90000 -o RV2Lean/Compressed.olean RV2Lean/Compressed.lean)
check_module Decoder
check_module Symbolic
if [[ ${SAIL_ZCA:-0} == 1 ]]; then
  for mod in IMCCBigger IMCCMix; do
    sed 's/^import RV2Lean.Rules$/import RV2Lean.Compressed/;s/ite_eq_left/if_pos/g;s/ite_eq_right/if_neg/g' \
      "Generated/$mod.lean" >"$out/Generated/$mod.lean"
    (cd "$out" && "$compiler" --tstack=90000 -DwarningAsError=true -o "Generated/$mod.olean" "Generated/$mod.lean")
  done
  check_module Mixed
  check_module Multiply
  check_module Replay
  python3 tools/sail-corpus.py --half >"$out/Halves.lean"
  (cd "$out" && "$compiler" --tstack=90000 -DwarningAsError=true -o Halves.olean Halves.lean)
fi
python3 tools/sail-corpus.py >"$out/Words.lean"
(cd "$out" && "$compiler" --tstack=90000 -DwarningAsError=true -o Words.olean Words.lean)
if [[ ${SAIL_ZCA:-0} == 1 ]]; then
  python3 tools/sail-corpus.py --images >"$out/Images.lean"
  (cd "$out" && "$compiler" --tstack=90000 -DwarningAsError=true -o Images.olean Images.lean)
  # Only the original byte packets, actions and validation proof are needed.
  sed '/^def lifted /,$d;s/^import RV2Lean.Rules$/import RV2Lean.Compressed/' \
    Generated/IMCCBump.lean >"$out/Generated/IMCCBump.lean"
  echo 'end IMCCBump' >>"$out/Generated/IMCCBump.lean"
  (cd "$out" && "$compiler" --tstack=90000 -DwarningAsError=true -o Generated/IMCCBump.olean Generated/IMCCBump.lean)
  check_module Memory
fi
