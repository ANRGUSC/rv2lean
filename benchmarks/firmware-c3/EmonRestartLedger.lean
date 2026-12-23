import Std

/-! Non-binary refinement target for the EmonTx restart observation.
Case splits and numeric limits mirror ESPHome 2026.12.0 emontx.cpp.
Scheduler, byte decoding, ELF correspondence and UART effects remain open. -/
namespace EmonRestartLedger

def digits (bs : List Nat) : List Nat :=
  ((bs.takeWhile (fun b => 48 ≤ b && b ≤ 57)).take 9).map (· - 48)

def decimal (xs : List Nat) : Nat := xs.foldl (fun a d => 10*a+d) 0

theorem digit_bound (bs : List Nat) (d : Nat) (h : d ∈ digits bs) : d < 10 := by
  rcases List.mem_map.mp h with ⟨x, hx, rfl⟩
  have first := List.mem_of_mem_take hx
  have inPrefix : (decide (48 ≤ x) && decide (x ≤ 57)) = true :=
    List.all_eq_true.mp List.all_takeWhile x first
  simp at inPrefix
  omega

theorem fold_bounded (xs : List Nat) (acc : Nat)
    (h : ∀ x ∈ xs, x < 10) :
    xs.foldl (fun a d => 10*a+d) acc < (acc+1)*10^xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons d ds ih =>
    have hd : d < 10 := h _ (by simp)
    have smaller := ih (10*acc+d) (fun x hx => h x (by simp [hx]))
    have le : 10*acc+d+1 ≤ (acc+1)*10 := by omega
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    apply Nat.lt_of_lt_of_le smaller
    calc
      (10*acc+d+1)*10^ds.length ≤ ((acc+1)*10)*10^ds.length := Nat.mul_le_mul_right _ le
      _ = (acc+1)*(10^ds.length*10) := by
        rw [Nat.mul_assoc, Nat.mul_comm 10 (10^ds.length)]

theorem parsed_counter_fits_u32 (bs : List Nat) :
    decimal (digits bs) < 2^32 := by
  have small := fold_bounded (digits bs) 0 (digit_bound bs)
  have width : (digits bs).length ≤ 9 := by simp [digits]; omega
  have limit : 10 ^ (digits bs).length ≤ 10^9 := Nat.pow_le_pow_right (by decide) width
  unfold decimal
  simp only [Nat.zero_add, Nat.one_mul] at small
  exact Nat.lt_of_lt_of_le small (Nat.le_trans limit (by decide))

structure Observer where
  previous : Nat
  active : Bool
  paused : Bool
  timer : Bool
  uart : List Nat
  deriving DecidableEq, Repr

/-- The restart-specific branch only, i.e. not the independent increasing
counter retry branch or initial boot logic. -/
def onRestartReading (st : Observer) (count : Nat) : Observer :=
  if st.active && !st.paused && 0 < count && count ≤ st.previous then
    { st with previous := count, timer := true, uart := st.uart ++ [10] }
  else st

def serviceVersionTimer (st : Observer) : Observer :=
  if st.timer && !st.paused then
    { st with timer := false, uart := st.uart ++ [118,10] }
  else st

theorem queued_then_emitted (st : Observer) (count : Nat)
    (active : st.active = true) (unpaused : st.paused = false)
    (positive : 0 < count) (nonincreasing : count ≤ st.previous) :
    (onRestartReading st count).timer = true ∧
    (onRestartReading st count).previous = count ∧
    (serviceVersionTimer (onRestartReading st count)).uart = st.uart ++ [10,118,10] := by
  simp [onRestartReading, serviceVersionTimer, active, unpaused, positive, nonincreasing]

example : decimal (digits [57,57,57,57,57,57,57,57,57,57,58]) = 999999999 := by decide
example :
    (serviceVersionTimer (onRestartReading ⟨43,true,false,false,[]⟩ 42)).uart = [10,118,10] := by decide

end EmonRestartLedger
