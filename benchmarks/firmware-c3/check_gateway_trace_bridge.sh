#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
lean -DwarningAsError=true -o "$scratch/GatewayLedger.olean" GatewayLedger.lean
LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}" lean -DwarningAsError=true GatewayTraceBridge.lean
