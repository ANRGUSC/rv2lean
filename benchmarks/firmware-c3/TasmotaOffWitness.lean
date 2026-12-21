import TasmotaOffCheckpoints
import TasmotaOffFrame

/-!
The initial relay bit may be either state. `command` also quantifies over
every extension of the fixture's RAM, preserving defined bytes, mappings
and the initial CPU. The case-insensitive lookup is executed on the linked
image, and the theorem currently covers one canonical spelling.
Device provisioning, the service ABI and the one unaligned read remain
explicit model assumptions.
-/
namespace TasmotaOff
open RV2Lean Machine.RiscV Tasmota

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

private theorem throughReturn {n a b} (h : TasmotaOff.advance n a = some b)
    (done : b.board.cpu.pc = 0) : run (n+1) a = some b := by
  induction n generalizing a with
  | zero =>
    cases Option.some.inj h
    simp [run,done]
  | succ n ih =>
    rw [TasmotaOff.advance] at h
    rw [run]
    by_cases hz : a.board.cpu.pc = 0
    · rw [hz] at h; contradiction
    · cases hs : step a with
      | none => simp [guard,hz,hs] at h
      | some m =>
        simp [guard,hz,hs] at h ⊢
        exact ih h

def count (wasOn : Bool) := if wasOn then 3510 else 3461

/-- The only supplied command is the NUL-terminated string. Neither the
index nor the payload starts at the value needed to switch this relay off. -/
theorem commandBytes (wasOn : Bool) :
    (List.range 11).mapM (fun i => C3.load (entry wasOn) (request+i) 1) =
      some (("Power1 OFF".toList.map Char.toNat) ++ [0]) ∧
    C3.load (entry wasOn) 0x3fc8fa38 4 = some 0xffffffff ∧
    C3.load (entry wasOn) 0x3fc8fa40 4 = some 0xffffffff := by
  cases wasOn <;> decide +kernel

def misaligned : Event → Bool
  | .load p n | .store p n _ => p % n != 0
  | .fence .. => false

theorem baseRejectsCompareRead (b : C3.Board) : C3.load b 0x3fcc0fb1 4 = none := by
  rfl

/-- The complete CPU access log has exactly one unaligned memory access.
The two runs take different lengths because of a device-group callback. -/
theorem terminal (wasOn : Bool) :
    ∃ t, run (count wasOn + 1) (initial wasOn) = some t ∧
    summary t = verdict wasOn ∧ t.board.cpu.events.filter misaligned = [.load 0x3fcc0fb1 4] := by
  cases wasOn
  · exact ⟨off20,throughReturn (n := 1860 + 1601) (compose (cmdChain false) offChain) rfl,
       by decide +kernel, by decide +kernel⟩
  · exact ⟨on20,throughReturn (n := 1860 + 1650) (compose (cmdChain true) onChain) rfl,
       by decide +kernel, by decide +kernel⟩

def driverRead : Event → Bool
  | .load p _ => 0x3c177010 ≤ p && p < 0x3c177010 + 41*4
  | _ => false

def scan : List Event := (List.range 41).map fun i => .load (0x3c177010 + 4*i) 4

/-- Verify two complete pointer-table traversals, not just the projected
GPIO log. The linked pulse timer writes zero even if power was already off. -/
theorem callbackEffects (wasOn : Bool) (b : C3.Board) (ram : Extends (entry wasOn) b) :
    ∃ t, run (count wasOn + 1) {board := b} = some t ∧
      t.board.cpu.events.filter driverRead = scan ++ scan ∧
      .store (globalBase + 8) 4 0 ∈ t.board.cpu.events ∧
      C3.load t.board (globalBase + 8) 4 = some 0 ∧ t.gpio = [(5,0)] := by
  have inc : Includes (initial wasOn) {board := b} := ⟨ram,rfl,rfl,rfl⟩
  let last := if wasOn then on20 else off20
  have h : run (count wasOn + 1) (initial wasOn) = some last := by
    cases wasOn
    · exact throughReturn (n := 1860 + 1601) (compose (cmdChain false) offChain) rfl
    · exact throughReturn (n := 1860 + 1650) (compose (cmdChain true) onChain) rfl
  obtain ⟨t,ht,r⟩ := inc.run h
  refine ⟨t,ht,?_,?_,r.state.load ?_,?_⟩
  · rw [← r.state.cpu]; unfold last; cases wasOn <;> decide +kernel
  · rw [← r.state.cpu]; unfold last; cases wasOn <;> decide +kernel
  · unfold last; cases wasOn <;> decide +kernel
  · rw [← r.gpio]; cases wasOn <;> rfl

theorem replay (wasOn : Bool) :
    (run (count wasOn + 1) (initial wasOn)).map summary = some (verdict wasOn) := by
  obtain ⟨t,runEq,hv,_⟩ := terminal wasOn
  exact Option.map_eq_some_iff.mpr ⟨t,runEq,hv⟩

private theorem Includes.verdict_eq {a b : Log} {wasOn} (r : Includes a b)
    (h : summary a = verdict wasOn) : summary b = verdict wasOn := by
  simp only [summary,verdict,Prod.mk.injEq] at h ⊢
  obtain ⟨hg,hr,hc,hsp,hpc,hio,ht,hp,hpow⟩ := h
  exact ⟨r.gpio.symm.trans hg, r.route.symm.trans hr, r.calls.symm.trans hc,
    by rwa [← r.state.cpu], by rwa [← r.state.cpu], r.state.io.symm.trans hio,
    r.state.load ht, r.state.load hp, r.state.load hpow⟩

/-- The whole GPIO trace is exactly one inactive write on pin 5, so no
other pin is written in the modeled execution. The dispatch trace observes
the OFF token, the Power code, and finally (device=1, power=0, source=0). -/
theorem command (wasOn : Bool) (b : C3.Board) (ram : Extends (entry wasOn) b) :
    ∃ t, run (count wasOn + 1) {board := b} = some t ∧
      summary t = verdict wasOn ∧ t.board.cpu.events.filter misaligned = [.load 0x3fcc0fb1 4] ∧
      t.gpio = [(5,0)] ∧
      (∀ pin level, (pin,level) ∈ t.gpio → pin = 5 ∧ level = 0) := by
  have inc : Includes (initial wasOn) {board := b} := ⟨ram,rfl,rfl,rfl⟩
  obtain ⟨s,hs,ok,events⟩ := terminal wasOn
  obtain ⟨t,ht,rel⟩ := inc.run hs
  have hv := rel.verdict_eq ok
  have pins := congrArg Prod.fst hv
  change t.gpio = [(5,0)] at pins
  exact ⟨t,ht,hv,by rwa [← rel.state.cpu],pins,by simp [pins]⟩

theorem anyAdditionalRegions (wasOn : Bool) (ram : List DataSegment) :
    (run (count wasOn + 1)
      {board := {entry wasOn with regions := (entry wasOn).regions ++ ram}}).map summary =
      some (verdict wasOn) := by
  obtain ⟨t,h,e,_⟩ := command wasOn _ (extend _ ram)
  exact Option.map_eq_some_iff.mpr ⟨t,h,e⟩

/-- Independent parser replay at GetStateNumber. The caller has already
removed the separator. Exercise every ASCII case pattern of OFF through
the token table and linked strcasecmp without any service transitions. -/
def stateToken (o f g : Bool) : Option (Nat × Nat × List Nat × List (Nat × Nat)) := do
  let hex := (if o then "6f" else "4f") ++ (if f then "66" else "46") ++
    (if g then "6600" else "4600")
  let b : C3.Board := {
    cpu := {pc := 0x42001532, memory := [], regs := fun r =>
      if r = 2 then sp else if r = 10 then request else 0}
    regions := [⟨⟨sp-256,256,true⟩,""⟩, ⟨⟨request,4,false⟩,hex⟩] ++ drom }
  let t ← run 240 {board := b}
  return (read t.board.cpu 10, read t.board.cpu 2, t.calls, t.gpio)

theorem stateTokenCases (o f g : Bool) :
    stateToken o f g = some (0,sp,[],[]) := by
  cases o <;> cases f <;> cases g <;> decide +kernel

#print axioms stateTokenCases
#print axioms callbackEffects
#print axioms command
#print axioms anyAdditionalRegions
end TasmotaOff
