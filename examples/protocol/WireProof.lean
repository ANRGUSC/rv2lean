import RecordProof
import RV2Lean.Wire
import Parse
import Timer
import Ready
import Receive
import Encode

open RV2Lean RV2Lean.Protocol RV2Lean.Protocol.Wire Machine.RiscV

namespace WireContract
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem parser (x y : Fin 256) :
    Parse.scalar x.val y.val 0 = Wire.code (Wire.parse x.val y.val) := by
  have hx : mask x.val = x.val := Nat.mod_eq_of_lt (by unfold modulus; omega)
  have hy : mask y.val = y.val := Nat.mod_eq_of_lt (by unfold modulus; omega)
  simp only [Parse.scalar,hx,hy,Wire.parse,show mask (addImm 0 1) = 1 from rfl,
    show mask (addImm 0 2) = 2 from rfl, show mask (addImm 0 3) = 3 from rfl]
  by_cases big : y.val > 1
  · rw [ite_eq_right (by omega : ¬ 1 ≥ y.val), ite_eq_left big]; rfl
  rw [ite_eq_left (by omega : 1 ≥ y.val), ite_eq_right big]
  have small : y.val = 0 ∨ y.val = 1 := by omega
  rcases small with h|h <;> rw [h] <;>
    by_cases a : x.val = 3 <;> by_cases b : x.val = 2 <;> by_cases c : x.val = 1 <;>
    simp only [a,b,c,ne_eq,not_true_eq_false,not_false_eq_true,ite_true,ite_false,
      true_and,false_and] <;> rfl

theorem decode_all (x y : Fin 256) (cpu : State) :
    Correct Parse.image (enter Parse.image.entry x.val y.val 0 cpu)
      (Wire.code (Wire.parse x.val y.val)) := by
  rw [← parser]
  exact Parse.scalar_correct _ _ _ _

theorem start (cpu : State) :
    Correct Timer.image (enter Timer.image.entry 0 0 0 cpu) 3 :=
  Timer.scalar_correct 0 0 0 cpu

def Codec (p : Packet) (cpu : State) :=
  let x := (encode p).1
  let y := (encode p).2
  Correct Encode.image (enter Encode.image.entry x y 0 cpu) (x + 256*y) ∧
  Correct Parse.image (enter Parse.image.entry x y 0 cpu) (Wire.code (some p))

theorem codec (p : Packet) (cpu : State) : Codec p cpu := by
  have small : (encode p).1 < 256 ∧ (encode p).2 < 256 := by
    cases p with
    | prepare => decide
    | vote b | decision b => cases b <;> decide
  constructor
  · have h : Encode.scalar (encode p).1 (encode p).2 0 = (encode p).1 + 256*(encode p).2 := by
      cases p with
      | prepare => rfl
      | vote b | decision b => cases b <;> rfl
    rw [← h]
    exact Encode.scalar_correct _ _ _ _
  · have h := decode_all ⟨_,small.1⟩ ⟨_,small.2⟩ cpu
    rw [roundtrip] at h
    exact h

theorem prepare (s : PeerState) (w : Bool) (cpu : State) :
    Correct Ready.image (enter Ready.image.entry s.ready.toNat w.toNat (tag s.decision) cpu)
      (packPeer (react w s .prepare)) := by
  have h : Ready.scalar s.ready.toNat w.toNat (tag s.decision) = packPeer (react w s .prepare) := by
    obtain ⟨r,d⟩ := s
    cases d with
    | none => cases r <;> cases w <;> rfl
    | some b => cases r <;> cases w <;> cases b <;> rfl
  rw [← h]
  exact Ready.scalar_correct _ _ _ _

theorem receive (s : PeerState) (w b : Bool) (cpu : State) :
    Correct Receive.image (enter8 Receive.image.entry s.ready.toNat w.toNat (tag s.decision)
      b.toNat 0 0 0 0 cpu) (packPeer (react w s (.decision b))) := by
  have h : Receive.scalar s.ready.toNat w.toNat (tag s.decision) b.toNat 0 0 0 0 =
      packPeer (react w s (.decision b)) := by
    obtain ⟨r,d⟩ := s
    cases d with
    | none => cases r <;> cases w <;> cases b <;> rfl
    | some c => cases r <;> cases w <;> cases b <;> cases c <;> rfl
  rw [← h]
  exact Receive.scalar_correct _ _ _ _ _ _ _ _ _

/-- Separate ABI calls. Output tags, input placement and peer rotation are
explicit. The caller is responsible for transferring results between calls. -/
def Checked (w : Will) (s : World) (ev : Wire.Event) (cpu : State) : Prop :=
  match ev with
  | .loss => True
  | .prepare i =>
    Codec .prepare cpu ∧
    Correct Ready.image (enter Ready.image.entry (s.ready i).toNat (w i).toNat
      (tag (s.net.reported i)) cpu) (packPeer (react (w i) (peer s i) .prepare))
  | .vote i b =>
    Codec (.vote b) cpu ∧
    Correct Vote.image (VoteContract.Input s.net.coord i b cpu)
      (pack (Wire.step w s ev).net.coord i (announce s.net.coord i b))
  | .decision i b =>
    Codec (.decision b) cpu ∧
    Correct Receive.image (enter8 Receive.image.entry (s.ready i).toNat (w i).toNat
      (tag (s.net.reported i)) b.toNat 0 0 0 0 cpu)
      (packPeer (react (w i) (peer s i) (.decision b)))

theorem every_step (w : Will) (s : World) (ev : Wire.Event) (cpu : State) :
    Checked w s ev cpu := by
  cases ev with
  | loss => trivial
  | prepare i => exact ⟨codec _ _,prepare (peer s i) (w i) cpu⟩
  | vote i b => exact ⟨codec _ _,VoteContract.any_peer _ _ _ _⟩
  | decision i b => exact ⟨codec _ _,receive (peer s i) (w i) b cpu⟩

def Certified (w : Will) (e : Stream) :=
  (∀ cpu, Correct Timer.image (enter Timer.image.entry 0 0 0 cpu) 3) ∧
  (∀ n cpu, Checked w (world w e n) (e n) cpu)

theorem distributed (w : Will) (e : Stream) (auth : Authentic w e) :
    Certified w e ∧
    (∀ n m i j a b, (world w e n).net.reported i = some a →
      (world w e m).net.reported j = some b → a = b) ∧
    (Delivered e → ∃ n b, (b = true ↔ ∀ i, w i = true) ∧ ∀ m ≥ n,
      (world w e m).net.coord.decision = some b ∧
      ∀ i, (world w e m).net.reported i = some b) :=
  ⟨⟨start,fun _ => every_step _ _ _⟩,Wire.agreement _ _ auth,converges _ _ auth⟩

/-- A delayed commit from a prior instance and the new instance's abort
are both valid encodings. Isolating instances is an essential assumption. -/
def stale : List Wire.Event :=
  [.prepare .P,.prepare .Q,.prepare .R,.vote .P true,.vote .Q false,.vote .R true,
   .decision .P true,.decision .Q false]

def mixed := fun i : Peer => i != .Q

theorem stale_replay (cpu : State) :
    let s := stale.foldl (Wire.step mixed) boot
    s.net.coord.decision = some false ∧ s.net.reported .P = some true ∧
    s.net.reported .Q = some false ∧
    Correct Receive.image (enter8 Receive.image.entry 1 1 2 1 0 0 0 0 cpu)
      (packPeer (⟨true,some true⟩, .report true)) ∧
    Correct Receive.image (enter8 Receive.image.entry 1 0 2 0 0 0 0 0 cpu)
      (packPeer (⟨true,some false⟩, .report false)) :=
  ⟨rfl,rfl,rfl,receive ⟨true,none⟩ true true cpu, receive ⟨true,none⟩ false false cpu⟩

open Lean
run_meta do
  for n in [``distributed, ``every_step, ``decode_all, ``stale_replay,
      ``Parse.correspondence, ``Timer.correspondence, ``Encode.correspondence,
      ``Ready.correspondence, ``Receive.correspondence, ``Vote.correspondence] do
    let axs ← collectAxioms n
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "Unexpected dependency for {n} in {axs}"
    logInfo m!"{n} uses {axs}"
end WireContract
