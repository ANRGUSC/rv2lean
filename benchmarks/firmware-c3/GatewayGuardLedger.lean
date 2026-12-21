import GatewayGuard

namespace GatewayGuard
open GatewayLedger

-- Rejections do not allocate occurrence IDs. Only a replay with no write
-- into the deque, returning to the caller, may contribute a rejection event.
def record (s : Ledger Nat) (result : Option Observation) : Option (Ledger Nat) := do
  let (.rejected reason, pc, _, _, _, _, _, unchanged) ← result.map summary | none
  guard (unchanged && pc == caller)
  step s (.reject reason)

theorem fiveRejectionsAreDistinct (s : Ledger Nat) :
    record s (producer noSlot 1) = some {s with rejections := s.rejections ++ [.empty]} ∧
    record s (producer fullQueue 1) = some {s with rejections := s.rejections ++ [.full]} ∧
    record s (producer hasRoom 0) =
      some {s with rejections := s.rejections ++ [.producerMutexTimeout]} ∧
    record s (consumer noItems 1) = some {s with rejections := s.rejections ++ [.emptyDrain]} ∧
    record s (consumer oneItem 0) =
      some {s with rejections := s.rejections ++ [.consumerMutexTimeout]} ∧
    record s (producer hasRoom 1) = none ∧ record s (consumer oneItem 1) = none := by
  unfold record
  rw [emptyReturnsTrue, fullReturnsFalse, producerTimeout, emptyDrainRefreshesStaleLength,
    consumerTimeout, producerLockEntersPush, consumerLockEntersReader]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GatewayGuard
