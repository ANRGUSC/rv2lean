#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
python3 tests/paths.py
python3 benchmarks/corpus/check.py
python3 benchmarks/corpus/contracts.py
python3 benchmarks/corpus/domains.py dev
python3 benchmarks/corpus/domains.py fresh
python3 benchmarks/corpus/dispatch.py --check
python3 benchmarks/corpus/recovery.py --check
python3 benchmarks/corpus/adaptive.py --check
python3 benchmarks/corpus/late.py --check
python3 benchmarks/corpus/memory_retry.py --check
python3 benchmarks/corpus/frontier.py --check
(cd vendor && sha256sum -c SHA256SUMS)
(cd artifacts && sha256sum -c SHA256SUMS)
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 tests/test_lift.py -v
python3 tests/test_cfg.py -v
python3 tests/test_budget.py -v
python3 tests/test_contract_row.py -v
python3 tests/test_frontier.py -v
python3 tests/test_realize.py -v
python3 benchmarks/corpus/history.py
python3 benchmarks/corpus/composition_report.py --check
python3 tests/test_speed.py -v
python3 tests/test_portfolio.py -v
python3 benchmarks/corpus/blind_report.py
tests/broaden.sh
tests/provider_bank.sh
python3 tests/test_rescue.py -v
python3 tests/test_admission.py -v
python3 tests/test_score_wide.py -v
python3 tests/test_r2.py -v
python3 tests/check_compressed.py
tests/coverage.sh
tests/flow.sh
tests/auto.sh
tests/contracts.sh
tests/contract.sh
tests/start.sh
tests/explore.sh
tests/dispatch.sh
tests/sparse.sh
tests/reached.sh
tests/adaptive.sh
tests/every.sh
tests/frontier.sh
tests/reuse.sh
tests/realize.sh
if python3 -c "import z3" 2>/dev/null; then tests/rescue.sh; fi
tests/pipeline.sh
lake env lean -DwarningAsError=true tests/Outcomes.lean
lake env lean tests/Words.lean
lake env lean tests/Classes.lean
lake env lean -DwarningAsError=true tests/Start.lean
lake env lean tests/Ends.lean
lake env lean -DwarningAsError=true tests/EveryCaller.lean
lake env lean -DwarningAsError=true tests/EveryReturn.lean
tools/compile.sh
tools/compile-imc.sh
(cd artifacts/imc && sha256sum -c SHA256SUMS)
(cd artifacts && sha256sum -c SHA256SUMS)
tools/regenerate.sh
git diff --exit-code -- artifacts Generated
lake build
lake env lean -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Logic Machine RV2Lean Spec Generated Examples Advanced
python3 tests/differential.py
