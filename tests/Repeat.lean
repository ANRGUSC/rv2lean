import RV2Lean.Repeat

/-! A loop that calls itself needs a smaller measure each time. -/
open Machine.RiscV RV2Lean RV2Lean.Flow RV2Lean.Flow.Layout

def start (n : Nat) : Layout := ⟨64,64,[n],[]⟩

/-- A repeat from the same state has the same rank, so nothing accepts it. -/
example : ((Cert.cycle (.regs 10 0 fun x _ => x) (fun _ c => c)).check (start 5).initial).isNone = true := by
  decide +kernel

/-- Count a0 down to zero and return, with a second exit at 40. -/
def countdown : Cert (Flow.cycle (fun v => v.get 10) fun k =>
    Flow.fork (fun v => v.get 10 = 0) Flow.leave
      (Flow.fork (fun v => v.get 10 = 40) (Flow.seq (Flow.assign 10 fun _ => 7) Flow.leave)
        (Flow.seq (Flow.assign 10 fun v => v.get 10 - 1) k))) :=
  Cert.cycle (.regs 10 0 fun x _ => x) fun _ c =>
    .fork 10 0 (fun x _ => x = 0) .leave
      (.fork 10 0 (fun x _ => x = 40) (.seq (.assign 10 0 0 fun _ _ => 7) .leave)
        (.seq (.assign 10 10 0 fun x _ => x - 1) c))

example : countdown.postReg (start 5) 10 = .known 0 ∧ countdown.postReg (start 45) 10 = .known 7 := by
  decide +kernel

/-- Follow a0 := *(a0+4) to the null link. The addresses go up and down. -/
def last : Cert (Flow.cycle (Flow.chain 10 4) fun k =>
    Flow.fork (fun v => v.get 10 = 0) Flow.leave
      (Flow.seq (Flow.assign 11 fun v => v.get 10) (Flow.seq (Flow.load 10 4 (fun v => addImm (v.get 10) 4) id) k))) :=
  Cert.cycle (.chain 10 4) fun _ c =>
    .fork 10 0 (fun x _ => x = 0) .leave (.seq (.assign 11 10 0 fun x _ => x) (.seq (.wordLoad 10 10 4) c))

def linked (final : Nat) : Layout := ⟨64,64,[8],[(12,32),(36,16),(20,final)]⟩

example : last.postReg (linked 0) 11 = .known 16 := by decide +kernel
set_option maxRecDepth 100000 in
/-- A list that returns to its first node has no length, hence no measure. -/
example : (last.check (linked 8).initial).isNone = true := by decide +kernel
/-- A missing link word is unknown, not null. -/
example : (last.check ({linked 0 with words := [(12,32)]} : Layout).initial).isNone = true := by decide +kernel

#print axioms Flow.Sound.cycle
#print axioms Flow.Layout.Cert.loopBy
#print axioms Flow.Layout.Cert.cycle
