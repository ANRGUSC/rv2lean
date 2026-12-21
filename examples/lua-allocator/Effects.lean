import Pilot
import RV2Lean.Observation

open Machine.RiscV RV2Lean
namespace Pilot
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def sampleLayout := witnessMemory.layout fieldAddresses witnessRegs 1048576

theorem sample_inhabited : ∃ v, sampleLayout.Entry v :=
  witnessMemory.entry fieldAddresses witnessRegs 1048576 rfl

theorem sample_effect (v : Flow.Values) (h : sampleLayout.Entry v) :
    let out := summary sampleLayout witness_ok v h
    mask (Stride.fetch out.ram 0x8006c 4) = 0x80d60 ∧
    mask (Stride.fetch out.ram 0x80d60 4) = 0 ∧
    mask (Stride.fetch out.ram 0x80734 4) = 0x94b := by
  exact ⟨layoutCheck.result_word witness_ok v h 0x8006c (by decide) (by decide +kernel),
         layoutCheck.result_word witness_ok v h 0x80d60 (by decide) (by decide +kernel),
         layoutCheck.result_word witness_ok v h 0x80734 (by decide) (by decide +kernel)⟩

def wrongMemory : Flow.Layout.Pattern :=
  ⟨witnessMemory.fill, witnessMemory.patches.map (fun x => (x.1, if x.1 = 0x80728 then 136 else x.2))⟩

theorem rejects_wrong_callback :
    accepts (wrongMemory.layout fieldAddresses witnessRegs 1048576) = false := by
  decide +kernel

end Pilot

#print axioms Pilot.transform_loaded
#print axioms Pilot.transform_frame
#print axioms Pilot.domain_inhabited
#print axioms Pilot.sample_effect
#print axioms Pilot.rejects_wrong_callback
