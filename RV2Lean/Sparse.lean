import RV2Lean.Explore

/-! Executable code at a finite set of original PCs. Missing fetches leave the
    selection. A returning execution transfers to any ordinary image containing
    the selected bytes, including images with arbitrary code in the gaps. -/
open Machine.RiscV
namespace RV2Lean.Sparse

structure Code where
  entry : Nat
  locations : List Nat
  text : List Cell

def locate (pcs : List Nat) (pc : Nat) : Option Nat :=
  if pc < modulus ∧ pc % 4 = 0 ∧ pcs[pcs.idxOf pc]? = some pc then
    some (pcs.idxOf pc)
  else none

def fetch (code : Code) (pc : Nat) : Option Cell :=
  (locate code.locations pc).bind fun i => code.text[i]?

def machine (code : Code) (s : State) : Option State := do
  let bytes ← fetch code s.pc
  let op ← decode (word bytes)
  exec op s

def dispatch (pcs : List Nat) (plan : Plan) (s : State) : Option State := do
  let i ← locate pcs s.pc
  let action ← plan[i]?
  action s

structure Checked (code : Code) (plan : Plan) : Prop where
  shape : code.locations.length = code.text.length
  valid : Valid ⟨0,code.entry,code.text⟩ plan

theorem specialize {code : Code} {plan : Plan} (h : Checked code plan) :
    machine code = dispatch code.locations plan := by
  funext s
  unfold machine fetch dispatch
  cases hl : locate code.locations s.pc with
  | none => rfl
  | some i =>
    have hi := congrArg (fun xs => xs[i]?) h.valid
    change (code.text.map expand)[i]? = (plan.map some)[i]? at hi
    simp only [List.getElem?_map] at hi
    cases hc : code.text[i]? with
    | none =>
      cases hp : plan[i]? <;> simp_all
    | some c =>
      cases hp : plan[i]? with
      | none => simp [hc,hp] at hi
      | some a =>
        cases hd : decode (word c) with
        | none => simp [hc,hp,expand,hd] at hi
        | some op =>
          simp [hc,hp,expand,hd] at hi
          subst a
          simp [hc,hp,hd]

theorem atI {pc : Nat} {pcs : List Nat} {v : Flow.Values} {z : Option State} {plan : Plan}
    (guard : locate pcs pc = some (pcs.idxOf pc))
    (h : (plan[pcs.idxOf pc]?).bind (fun a => a (v.atPC pc)) = z) :
    dispatch pcs plan (v.atPC pc) = z := by
  unfold dispatch
  rw [show (v.atPC pc).pc = pc from rfl, guard]
  exact h

/-- Only instruction bytes are constrained. In particular, nothing is assumed
    about the data RAM, the semantics of a helper, or termination. -/
def Loaded (code : Code) (rom : Image) : Prop :=
  ∀ pc bytes, fetch code pc = some bytes →
    (index rom.base pc).bind (fun i => rom.text[i]?) = some bytes

/-- A finite check of the loading premise, independent of ELF parsing. -/
def checkLoad (code : Code) (rom : Image) : Bool :=
  code.locations.all fun pc =>
    decide ((index rom.base pc).bind (fun i => rom.text[i]?) = fetch code pc)

theorem Loaded.of_check {code : Code} {rom : Image} (h : checkLoad code rom = true) :
    Loaded code rom := by
  intro pc bytes found
  have mem : pc ∈ code.locations := by
    unfold fetch locate at found
    split at found
    next guard =>
      obtain ⟨hidx, eq⟩ := List.getElem?_eq_some_iff.mp guard.2.2
      exact eq ▸ List.getElem_mem hidx
    next => contradiction
  have same := of_decide_eq_true (List.all_eq_true.mp h pc mem)
  exact same.trans found

theorem Loaded.step {code : Code} {rom : Image} (h : Loaded code rom) {s t : State}
    (hs : machine code s = some t) : RV2Lean.machine rom s = some t := by
  unfold machine at hs
  cases hb : fetch code s.pc with
  | none => simp [hb] at hs
  | some bytes =>
    have eq := h s.pc bytes hb
    cases hi : index rom.base s.pc with
    | none => simp [hi] at eq
    | some i =>
      simp only [hi, Option.bind_some] at eq
      simpa [RV2Lean.machine,hi,eq,hb] using hs

theorem returned_of_steps {a b : Action} (h : ∀ {s t}, a s = some t → b s = some t)
    {s t : State} {n stop : Nat} (run : drive a stop n s = .returned t) :
    drive b stop n s = .returned t := by
  induction n generalizing s with
  | zero => exact run
  | succ n ih =>
    rw [drive] at run ⊢
    split at run
    · contradiction
    next healthy =>
      rw [ite_eq_right healthy]
      split at run
      next done => rw [ite_eq_left done]; exact run
      next more =>
        rw [ite_eq_right more]
        cases hs : a s with
        | none => simp [hs] at run
        | some u =>
          rw [h hs]
          exact ih (by simpa [hs] using run)

theorem total_of_steps {a b : Action} (h : ∀ {s t}, a s = some t → b s = some t)
    {s v m log} (run : Total a s v m log) :
    Total b s v m log := by
  obtain ⟨n,ok⟩ := run
  cases hs : drive a 0 n s with
  | returned t => exact ⟨n,by rw [returned_of_steps h hs]; rwa [hs] at ok⟩
  | _ => simp [hs,observe] at ok

theorem Loaded.returned {code : Code} {rom : Image} (h : Loaded code rom)
    {s t : State} {n stop : Nat} (run : drive (machine code) stop n s = .returned t) :
    drive (RV2Lean.machine rom) stop n s = .returned t :=
  returned_of_steps h.step run

theorem Loaded.total {code : Code} {rom : Image} (h : Loaded code rom)
    {s v m log} (run : Total (machine code) s v m log) :
    Total (RV2Lean.machine rom) s v m log :=
  total_of_steps h.step run

end RV2Lean.Sparse
