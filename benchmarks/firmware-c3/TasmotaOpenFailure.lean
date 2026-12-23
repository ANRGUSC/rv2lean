import TasmotaMatrix

/-!
TS-D with the filesystem mounted at every boot and every save. The earlier
counterexample needs a filesystem that is unavailable during a save and
readable after reset. This one needs a single failed open of the settings
file. The linked TfsSaveFile then returns false before any write, so the
previous file is complete and unchanged. SettingsSave discards that result
and commits the new record to NVS. The next boot reads the older file.

The failed open is an environment reply at the FS::open boundary. This file
does not show that it occurs on a device. The storage, checksum and omitted
setup contracts are those of TasmotaPersist.
-/
namespace TasmotaPersist.OpenFailure
open RV2Lean Machine.RiscV
open Tasmota (settings returned)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- The linked file helper when File is false after open. It must report the
failure, release the empty handle and return zero. No write or close call is
modeled here, so reaching either one rejects the trace. -/
def fileSaveFails (b : C3.Board) : Option C3.Board := do
  let f ← call 0x4203d5ce 0x42002cde b
  let _ ← Tasmota.filesystem f 0x4203d5ce
  guard (C3.load f 0x3fc9ba18 1 == some 3)
  let (openFile,obj) ← fileOpen f true
  let log ← call 0x42002040 0x4203d61a (returned openFile 0)
  guard (read log.cpu 10 == 2)
  let release ← call 0x4207a808 0x4203d62a (returned log 0)
  guard (read release.cpu 10 == obj + 20)
  let ret ← untilPC 0x42002cde 24 (returned release 0)
  guard (read ret.cpu 10 == 0)
  return ret

/-- The second save. The machine is the one booted from the first record
with the filesystem mounted. NVS set and commit both succeed. -/
def save (first : Media) (p q : Nat) : Option Media := do
  let (ram,src,gen,old) ← boot (← mount true) first true
  guard (src == 2 && gen == 1 && old == p)
  let b ← prepare ram 2 q
  let f ← fileSaveFails b
  let (n,nvs) ← nvsSave f first.nvs true
  let log ← call 0x42002040 0x42002d0c n
  guard (read log.cpu 12 == 2 && read log.cpu 13 == 4096)
  let rtc ← call 0x42000428 0x42002d1e (returned log 0)
  let intOn ← call 0x42068390 0x42002d24 (returned rtc 0)
  guard (read intOn.cpu 10 == 0)
  let done ← untilPC 0 24 (returned intOn 0)
  guard (read done.cpu 2 == Tasmota.sp && C3.load done 0x3fc9ba1c 4 == some (crc 2 q))
  return ⟨first.file,nvs⟩

private theorem saves : (List.range 6).all (fun q =>
    save oldBoth 0 q == some (Matrix.committed false q)) = true := by decide +kernel

/-- Every supported second policy is committed completely to NVS, while the
file still holds the complete first generation. -/
theorem secondCommitted {q : Nat} (bound : q < 6) :
    save oldBoth 0 q = some (Matrix.committed false q) :=
  eq_of_beq (List.all_eq_true.mp saves q (List.mem_range.mpr bound))

/-- Two saves and a reset. The filesystem is mounted throughout. -/
def run (p q : Nat) : Option (Nat × Nat × Nat) := do
  let first ← saveOne p
  let second ← save first p q
  reboot second true

/-- Boot selects the first generation from the file for every second value. -/
theorem staleFile {q : Nat} (bound : q < 6) : run 0 q = some (2,1,0) := by
  have h := (Matrix.policyMatrix bound false true)
  have boots : reboot (Matrix.committed false q) true = some (2,1,0) := by
    have two := h.2
    simp only [twoWrites,firstCommit,Option.bind_eq_bind,Option.bind_some,h.1] at two
    exact two
  simp only [run,firstCommit,Option.bind_eq_bind,Option.bind_some,secondCommitted bound,boots]

/-- The boot policy equals the last committed policy exactly when the new
value repeats the old one. -/
theorem latestIff {q : Nat} (bound : q < 6) :
    ((run 0 q).map fun r => r.2.2) = some q ↔ q = 0 := by
  rw [staleFile bound]; simp [eq_comm]

/-- The latest-policy specification with a fixed, always-mounted filesystem.
It asks for a completely committed NVS record of the second policy and a
successful boot from the valid settings path. -/
def LatestWhenMounted : Prop :=
  ∀ (a b : Nat) (first second : Media) source generation selected,
    a < 6 → b < 6 → saveOne a = some first → save first a b = some second →
    second.nvs.map recordFields = some (fields 2 b) →
    reboot second true = some (source,generation,selected) → selected = b

/-- A change of mount state is not needed to refute the specification. -/
theorem mountedRefuted : ¬ LatestWhenMounted := by
  intro valid
  have second := secondCommitted (q:=3) (by decide)
  have record : (Matrix.committed false 3).nvs.map recordFields = some (fields 2 3) :=
    committedValues.2
  have boots : reboot (Matrix.committed false 3) true = some (2,1,0) := by
    have r := staleFile (q:=3) (by decide)
    simpa only [run,firstCommit,Option.bind_eq_bind,Option.bind_some,second] using r
  exact absurd (valid 0 3 oldBoth _ 2 1 0 (by decide) (by decide) firstCommit second record boots)
    (by decide)

/-- Control. If the file write and the NVS commit both succeed, either boot
source gives the second policy. The failure needs a skipped file write. -/
theorem bothWritten {q : Nat} (bound : q < 6) (seen : Bool) :
    twoWrites true seen true 0 q = some (if seen then 2 else 1, 2, q) := by
  rw [(Matrix.policyMatrix bound true seen).2]
  cases seen <;> rfl

#print axioms staleFile
#print axioms latestIff
#print axioms mountedRefuted
#print axioms bothWritten
end TasmotaPersist.OpenFailure
