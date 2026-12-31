#!/bin/bash
# hosted-run helper of agent rv-d22: build the prover, then run the named cases of tests/scans.sh one by one and keep their logs.
# Own examples only; a cohort function never goes through this script.
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > "$ADHOC_OUT/build.txt" 2>&1; r=$?
echo "build $r"; [ $r = 0 ] || { grep -v '^trace' "$ADHOC_OUT/build.txt" | head -c 6000; exit 1; }
mkdir -p build/shim; for p in clang ld.lld; do command -v $p-19 > /dev/null || ln -sf "$(command -v $p-18 || command -v $p)" build/shim/$p-19; done; export PATH=$PWD/build/shim:$PATH
for c in "$@"; do
  tests/scans.sh $c > "$ADHOC_OUT/$c.txt" 2>&1; echo "$c exit $?"
  { echo; echo "== json"; head -c 3000 build/scans/$c.json; f=$(awk -v c="$c" '$1 == c {print $2}' build/scans/cases)
    # the same modules again with the trace of the loop rule
    for m in Probe Meets; do
      src=build/scans/$c/out/$m$f.lean; [ -f "$src" ] || continue
      sed -E "s/^set_option maxRecDepth.*/&\nset_option trace.RV2Lean.loop true/" "$src" > build/scans/$c/out/T$m$f.lean
      echo "== trace $m"; (cd build/scans/$c/out && LEAN_PATH=$OLDPWD/.lake/build/lib/lean:. LEAN_NUM_THREADS=2 timeout 150 lean -M 3000 T$m$f.lean 2>&1 | cut -c1-1200 | head -c 9000)
    done; } >> "$ADHOC_OUT/$c.txt" 2>&1
done
