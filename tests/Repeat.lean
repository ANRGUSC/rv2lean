import RV2Lean.Repeat

/-! A loop that calls itself needs a smaller measure each time. -/
open Machine.RiscV RV2Lean RV2Lean.Flow RV2Lean.Flow.Layout

def start (n : Nat) : Layout := ⟨64,64,[n],[]⟩

/-- A repeat from the same state has the same rank, so nothing accepts it. -/
example : ((Cert.cycle 10 0 (fun x _ => x) (fun _ c => c)).check (start 5).initial).isNone = true := by
  decide +kernel

/-- Count a0 down to zero and return, with a second exit at 40. -/
def countdown : Cert (Flow.cycle (fun v => v.get 10) fun k =>
    Flow.fork (fun v => v.get 10 = 0) Flow.leave
      (Flow.fork (fun v => v.get 10 = 40) (Flow.seq (Flow.assign 10 fun _ => 7) Flow.leave)
        (Flow.seq (Flow.assign 10 fun v => v.get 10 - 1) k))) :=
  Cert.cycle 10 0 (fun x _ => x) fun _ c =>
    .fork 10 0 (fun x _ => x = 0) .leave
      (.fork 10 0 (fun x _ => x = 40) (.seq (.assign 10 0 0 fun _ _ => 7) .leave)
        (.seq (.assign 10 10 0 fun x _ => x - 1) c))

example : countdown.postReg (start 5) 10 = .known 0 ∧ countdown.postReg (start 45) 10 = .known 7 := by
  decide +kernel

#print axioms Flow.Sound.cycle
#print axioms Flow.Layout.Cert.cycle
