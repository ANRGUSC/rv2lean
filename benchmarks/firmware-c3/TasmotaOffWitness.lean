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

def count (wasOn : Bool) := if wasOn then 2402 else 2391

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
  · exact ⟨off4,throughReturn (n := 1860 + 531) (compose (cmdChain false) offChain) rfl,
       by decide +kernel, by decide +kernel⟩
  · exact ⟨on4,throughReturn (n := 1860 + 542) (compose (cmdChain true) onChain) rfl,
       by decide +kernel, by decide +kernel⟩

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

#print axioms command
#print axioms anyAdditionalRegions
end TasmotaOff
