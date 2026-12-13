#!/bin/bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -m venv --system-site-packages "$tmp/venv"
"$tmp/venv/bin/python" -m pip install ${PIP_BUILD_ARGS:-} "$repo"
cd "$tmp"
export XDG_CACHE_HOME="$tmp/cache"
cp "$repo/lean-toolchain" .
cat >lakefile.toml <<TOML
name = "consumer"
[[require]]
name = "rv2lean"
path = "$repo"
[[lean_lib]]
name = "Consumer"
TOML
"$tmp/venv/bin/rv2lean" "$repo/artifacts/c_mix.elf" Consumer.lean --require-scalar
lake build RV2Lean Consumer
cat >Proof.lean <<'LEAN'
import RV2Lean
import Consumer
open RV2Lean Machine.RiscV
example (s : State) (x y z : Nat) :
    Correct Consumer.image (enter Consumer.image.entry x y z s) (Consumer.scalar x y z) :=
  Consumer.scalar_correct x y z s
LEAN
lake env lean -DwarningAsError=true Proof.lean
