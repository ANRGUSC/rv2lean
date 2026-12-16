import RV2Lean.Windows
import RV2Lean.Observation
import RV2Lean.Link

open RV2Lean RV2Lean.Flow.Layout
namespace TestRealize

def blank : Store := (inputs (fun _ => 0) 8192).initial

-- Offset 7 crosses pages. A write 1024 bytes away aliases the same
-- radix key, and a byte overwrite invalidates the old overlapping word.
def sampleWrites (w : Store → Nat → Nat → Word → Store) : Store :=
  w (w (w blank 7 4 (.known 0x11223344)) 1031 4 (.known 0xaabbccdd)) 8 1 (.known 0xff)

example : (sampleWrites Store.paged).cell 7 = .unknown := by decide +kernel
example : Store.readBytes 4 id (sampleWrites Store.paged) 7 = .known 0x1122ff44 := by decide +kernel
example : (sampleWrites Store.paged).cell 1031 = .known 0xaabbccdd := by decide +kernel

example : [4,5,6,7,8,9,10,11,12,1030,1031,1032,1033,1034].all (fun i =>
    let s := sampleWrites Store.paged
    let t := sampleWrites Store.forward
    decide (s.cell i = t.cell i ∧ s.byteAt i = t.byteAt i)) = true := by decide +kernel

example : (Store.paged (sampleWrites Store.paged) 1032 1 .unknown).byteAt 1032 = none :=
  by decide +kernel

example : Windows.starts [(3,2),(4,2),(19,0)] = [3,4,4,5] := by decide +kernel
example : ((Windows.store [(7,2)] (fun _ => 0) 8192 id).cell 9) = .unknown := by decide +kernel
example : Sparse.disjoint ⟨16,[16,20],[]⟩ ⟨20,20,[(0,0,0,0)]⟩ = false := by decide +kernel

-- Exercise both banks when an unaligned word straddles the 64 KiB boundary.
def boundary := Store.paged (inputs (fun _ => 0) 131072).initial 65534 4 (.known 0x12345678)
example : boundary.byteAt 65535 = some 0x56 := by decide +kernel
example : boundary.byteAt 65536 = some 0x34 := by decide +kernel
example : (boundary.paged 65536 1 (.known 0xab)).cell 65534 = .unknown := by decide +kernel
example : Store.readBytes 4 id (boundary.paged 65536 1 (.known 0xab)) 65534 =
    .known 0x12ab5678 := by decide +kernel

-- A byte effect can be observed on every accepted input. A partial
-- overwrite gives no information about its unknown neighbour.
def regs (r : Machine.RiscV.Reg) := if r = 10 then 4096 else if r = 11 then 66 else 0
def bytes := inputs regs 8192
def storeB := Cert.pagedStore 1 10 11 0 (by decide)

example : storeB.postBytes bytes 4096 2 = .unknown := by decide +kernel
example (v : Flow.Values) (h : bytes.Entry v) :
    Machine.RiscV.mask (Stride.fetch (storeB.result (l := bytes) (by decide +kernel) v h).ram
      4096 1) = 66 :=
  storeB.result_bytes (by decide +kernel) v h _ _ (by decide) (by decide +kernel)

end TestRealize
