import FirmwareBytes
import EmonHistory

/-! Construct both MSG boards from arbitrary supported byte strings. The
second board retains the first committed count. Other fields use explicit
active-mode fixtures, so the handoff does not model intervening code. -/
namespace FirmwareObservation
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartScan
open EmonRestartLedger EmonRestartPrefix EmonTimer EmonEntry EmonHistory FirmwareBytes
open EmonBinary (obj sp uart)
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def common : List DataSegment :=
  [⟨⟨obj+0x422,2,true⟩,"0000"⟩,
   ⟨⟨obj+20,1,false⟩,"00"⟩, ⟨⟨obj+23,3,true⟩,"010000"⟩,
   ⟨⟨obj+8,4,false⟩,"d852c93f"⟩, ⟨⟨uart,4,false⟩,"10340c3c"⟩,
   uartVtable,versionString,⟨⟨Checked.bottom,64,true⟩,""⟩]

def ram (j : Bool) (bs : List Nat) (v : Nat) := common ++
  [segment (obj+28) (pack v),segment (line+width j) (bs++[0])]

abbrev board (j bs v other) := observation j bs (ram j bs v) other

theorem active (j bs v other) : Memory (board j bs v other) Checked.bottom obj uart := by
  cases j <;> refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  all_goals
    intro i hi h
    simp only [C3.mapped,Bool.and_eq_true,List.any_eq_true]
    refine ⟨by simp [Nat.add_mod,h,show Checked.bottom%4 = 0 by decide],
      ⟨⟨Checked.bottom,64,true⟩,""⟩,by simp [board,observation,caller,ram,common],?_⟩
    simp [show Checked.bottom + 64 ≤ modulus by decide,hi]


def front (j : Bool) :=
  [⟨⟨obj+22,1,true⟩,"02"⟩,⟨⟨sp,32,true⟩,String.ofList (List.replicate 64 '0')⟩,
   jsonPrefix,textPrefix,header j] ++ common

def apart (ds : List DataSegment) (p n : Nat) : Bool :=
  ds.all fun d => d.region.base+d.region.size ≤ p || p+n ≤ d.region.base

theorem skip {ds p n i} (h : apart ds p n = true) (hi : i < n) :
    mappedByte ds (p+i) = none := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [apart,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    have out : ¬(p+i ≥ d.region.base ∧ p+i < d.region.base+d.region.size) := by omega
    have miss : d.atAddress (p+i) = none := by
      simp [DataSegment.atAddress,guard,out]
    have rest := ih h.2
    simp [mappedByte,miss] at rest ⊢
    exact rest

theorem get {j bs v other i x} (fits : width j + List.length bs ≤ 1024)
    (index : bs[i]? = some x) (small : x < 256) :
    C3.load (board j bs v other) (line+width j+i) 1 = some x := by
  have hi : i < bs.length := (List.getElem?_eq_some_iff.mp index).choose
  let p := line + width j
  let buf := segment p (bs++[0])
  have a : p+bs.length+1 ≤ modulus := by
    have : line + 1025 ≤ modulus := by decide
    unfold p; omega
  apply single _ small
  · have first : mappedByte (front j) (p+i) = none :=
      skip (n:=1024-width j) (by cases j <;> decide +kernel) (by omega)
    have second : (segment (obj+28) (pack v)).atAddress (p+i) = none := by
      have h : obj+28+4 ≤ p+i := by
        change obj+28+4 ≤ obj+32+width j+i
        omega
      simp [DataSegment.atAddress,segment,pack,guard,Nat.not_lt.mpr h]
    have byte : buf.atAddress (p+i) = some (C3.tx x) :=
      atIndex p _ i x (by rwa [List.getElem?_append_left hi]) small
    change mappedByte (front j ++ [segment (obj+28) (pack v),buf]) (p+i) = _
    unfold mappedByte at first ⊢
    rw [List.findSome?_append,first]
    simp [second,byte]
  · simp only [C3.mapped,Bool.and_eq_true,List.any_eq_true]
    refine ⟨by simp [Nat.mod_one],buf,by simp [board,observation,caller,ram,buf,p],?_⟩
    simp [buf,segment,p] at a ⊢
    omega

theorem previous (j bs v other) (bound : v < 4294967296) :
    C3.load (board j bs v other) (obj+28) 4 = some v := by
  refine FirmwareBytes.word (by cases j <;> rfl) bound ?_
  intro i x h
  have ok : x < 256 := by
    have hx := List.mem_of_getElem? h
    simp [pack] at hx
    omega
  have idx : i < 4 := (List.getElem?_eq_some_iff.mp h).choose
  have eq := atIndex (obj+28) (pack v) i x h ok
  have first : mappedByte (front j) (obj+28+i) = none :=
    skip (n:=4) (by cases j <;> decide +kernel) idx
  change mappedByte (front j ++ [segment (obj+28) (pack v),segment (line+width j) (bs++[0])]) (obj+28+i) = _
  unfold mappedByte at first ⊢
  rw [List.findSome?_append,first]
  simp [eq]


theorem reads {b : C3.Board} {p : Nat} {bs : List Nat}
    (atByte : ∀ i x, bs[i]? = some x → x < 256 ∧ C3.load b (p+i) 1 = some x) :
    Bytes b p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨small,val⟩ := atByte 0 x rfl
    refine ⟨small,val,ih ?_⟩
    intro i v hv
    simpa [Nat.add_assoc,Nat.add_comm 1] using atByte (i+1) v (by simpa using hv)

theorem inputs {j bs v other} (fits : width j + List.length bs ≤ 1024)
    (byte : ∀ x ∈ bs, x < 256) :
    Bytes (board j bs v other) (line+width j) bs := by
  apply reads
  intro i x hx
  have h := byte x (List.mem_of_getElem? hx)
  exact ⟨h,get fits hx h⟩

/-- Any two supported nonincreasing positive MSG observations from a
quiescent zero-counter board. The first run reaches its counter store.
The next starts at the documented caller boundary with that same word.
Registration precedes command emission, which requires timer service. -/
theorem pair (j k : Bool) (a b : List Nat) (s t : State) (env : ABI)
    (firstFits : width j + a.length ≤ 1024) (nextFits : width k + b.length ≤ 1024)
    (fa : ∀ x ∈ a, x < 256) (fb : ∀ x ∈ b, x < 256)
    (pos : 0 < decimal (digits b)) (le : decimal (digits b) ≤ decimal (digits a)) :
    ∃ c, Path (board j a 0 s) c ∧ Point c 0x4201105e ∧
      C3.load c (obj+28) 4 = some (decimal (digits a)) ∧
      C3.load (board k b (decimal (digits a)) t) (obj+28) 4 = C3.load c (obj+28) 4 ∧
      Refresh env (lineLayout k b nextFits) (board k b (decimal (digits a)) t) uart
        (decimal (digits b)) := by
  have quiet : C3.load (board j a 0 s) (obj+25) 1 = some 0 := by cases j <;> rfl
  obtain ⟨c,path,site,store,go⟩ := EmonHistory.serialized (json:=j) (ram:=ram j a 0)
    (other:=s) env a firstFits (inputs firstFits fa) (previous _ _ _ _ (by decide))
    (Nat.lt_of_lt_of_le pos le) quiet (active _ _ _ _)
  have same := (previous k b _ t (parsed_counter_fits_u32 a)).trans store.symm
  exact ⟨c,path,site,store,same,go k b _ t nextFits (inputs nextFits fb)
    same pos le (active _ _ _ _)⟩

/-- The serviced case is realizable for every such pair, independently
of the conforming ABI. The callback uses a different stack and argument.
This exhibits one service state, without assuming that timeouts run. -/
theorem servicedPair (j k : Bool) (a b : List Nat) (s t : State) (env : ABI)
    (firstFits : width j + a.length ≤ 1024) (nextFits : width k + b.length ≤ 1024)
    (fa : ∀ x ∈ a, x < 256) (fb : ∀ x ∈ b, x < 256)
    (pos : 0 < decimal (digits b)) (le : decimal (digits b) ≤ decimal (digits a)) :
    ∃ c req timer, Path (board j a 0 s) c ∧ Point c 0x4201105e ∧
      C3.load c (obj+28) 4 = some (decimal (digits a)) ∧
      C3.load (board k b (decimal (digits a)) t) (obj+28) 4 = C3.load c (obj+28) 4 ∧
      Path (board k b (decimal (digits a)) t) req ∧ Registered env req timer obj uart ∧
      Service timer Checked.later Checked.callbackBase obj uart ∧
      Command env Checked.later uart := by
  obtain ⟨c,first,pt,stored,same,req,timer,path,_,reg,run⟩ :=
    pair j k a b s t env firstFits nextFits fa fb pos le
  have scheduled : Scheduled timer obj := by
    obtain ⟨_,_,_,_,h⟩ := reg
    exact h
  have invoke := Checked.serviced scheduled
  exact ⟨c,req,timer,first,pt,stored,same,path,reg,invoke,run _ _ invoke⟩

#print axioms pair
#print axioms servicedPair
end FirmwareObservation
