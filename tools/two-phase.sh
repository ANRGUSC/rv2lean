#!/bin/bash
# Link against the unmodified, separately checked-out ANRG transition module.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
export VOTE_SOURCE
VOTE_SOURCE=$(realpath "$1/protocols/two-phase-commit/src/transition.rs")
echo "2adfd53cbc04450e14007583ad3498bc2fcaaa374ef4ccb6d90d1effe1480b7a  $VOTE_SOURCE" | sha256sum --check -
cat >build/round.rs <<'RS'
#![no_std]
include!(env!("VOTE_SOURCE"));
#[no_mangle]
pub extern "C" fn round(p: u32, q: u32, r: u32) -> u32 {
    let (s, _) = on_timer(COORDINATOR, State::fresh(), START);
    let (s, _) = on_frame(COORDINATOR, false, s, P, &vote_frame(p != 0));
    let (s, _) = on_frame(COORDINATOR, false, s, Q, &vote_frame(q != 0));
    let (_, plan) = on_frame(COORDINATOR, false, s, R, &vote_frame(r != 0));
    match plan { Plan::Decide(commit) => commit as u32, _ => 2 }
}
RS
rustc +1.85.0 --edition=2021 --target riscv32imc-unknown-none-elf --crate-type lib -C opt-level=3 -C panic=abort --emit=obj build/round.rs -o build/round.o
ld.lld-19 -m elf32lriscv --build-id=none --gc-sections -T examples/esp32c3.ld -e round build/round.o -o build/round.elf
./bin/rv2lean build/round.elf build/Round.lean --esp32-c3 --require-scalar
lake build Examples
{
  echo 'import Examples'
  cat build/Round.lean
  cat <<'LEAN'

/-- A fresh coordinator, then one well-formed vote each from P,Q,R.
Zero encodes no. Every nonzero word encodes yes. A missing decision would return 2. -/
theorem round_correct (p q r : Spec.U32) (s : State) :
    C.Correct Round.image (enter Round.image.entry p q r s)
      (if p.val ≠ 0 ∧ q.val ≠ 0 ∧ r.val ≠ 0 then 1 else 0) := by
  have h : Round.scalar p q r = (if p.val ≠ 0 ∧ q.val ≠ 0 ∧ r.val ≠ 0 then 1 else 0) := by
    simp only [Round.scalar, Application.bounded]
    split <;> split <;> split <;> split <;> first | rfl | omega
  rw [← h]
  exact Round.scalar_correct _ _ _ _

#print axioms round_correct
LEAN
} >build/RoundProof.lean
lake env lean -DwarningAsError=true build/RoundProof.lean
