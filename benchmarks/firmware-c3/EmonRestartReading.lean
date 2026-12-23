import EmonRestartPrefix

/-!
EM-D MSG observations for arbitrary suffix bytes and previous unsigned
counter. A quiescent, complete line is represented at the length test
following the parser prologue. The line address is the EM-D fixture address.
Stack, object, remaining memory, unused registers and counter values are
parameters. External scheduler and UART effects are separate obligations.
-/
namespace EmonRestartReading
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartDigits
open EmonRestartCall EmonRestartScan EmonRestartLedger EmonRestartReturn EmonRestartPrefix
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem consume {m json n ram other b ticks}
    (p : Path (before m json n ram other) b)
    (body : (steps b ticks).map EmonRestartPrefix.observe = some (accepted m json n ram other)) :
    ∃ c, Path (before m json n ram other) c ∧ EmonRestartPrefix.observe c = accepted m json n ram other := by
  cases hr : steps b ticks with
  | none => rw [hr] at body; contradiction
  | some c => exact ⟨c,.seq p (path hr), by simpa [hr] using body⟩

theorem matching (m : Layout) (json : Bool) (n : Nat) (ram other)
    (enough : width json < n) (fits : n < modulus) :
    ∃ c, Path (before m json n ram other) c ∧ EmonRestartPrefix.observe c = accepted m json n ram other := by
  let b := before m json n ram other
  have rn : read b.cpu 18 = n := Nat.mod_eq_of_lt fits
  have rk : read b.cpu 12 = 7 := rfl
  have jump : Path b (atPC b (if 7 ≥ n then 0x42011060 else 0x4201100c)) := by
    apply go (b:=b) (pc:=0x42011008) ⟨rfl,rfl⟩ .prefix 4 (.bgeu 12 18 88)
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.choose,rk,rn,branch,C.fall,atPC]
    split <;> rfl
  by_cases length : 7 ≥ n
  · rw [ite_eq_left length] at jump
    have text : json = false := by cases json <;> simp [width] at enough ⊢; omega
    let x := atPC b 0x42011060
    let y := reg x 15 4 0x42011062
    have p : Path x y := go (b:=x) (pc:=0x42011060) ⟨rfl,rfl⟩ .short 2 (.addi 15 0 4)
      (by decide +kernel) (by decide +kernel) rfl
    have ry : read y.cpu 18 = n := rn
    have r4 : read y.cpu 15 = 4 := rfl
    have hn : 4 < n := by simpa [text,width] using enough
    have q : Path y (short b) := by
      apply go (b:=y) (pc:=0x42011062) ⟨rfl,rfl⟩ .short 4 (.bltu 15 18 (-62))
        (by decide +kernel) (by decide +kernel)
      simp only [C3.execute,C.execute,C.choose,r4,ry,ite_eq_left hn,branch,Option.map_some,
        show y.cpu.pc = 0x42011062 from rfl,show unsigned (Int.ofNat 0x42011062 + (-62)) =
        0x42011024 by decide +kernel]
      rfl
    apply consume (.seq jump (.seq p q)) (ticks:=26)
    unfold b
    rw [text]
    exact textShort _ _ _ _
  · rw [ite_eq_right length] at jump
    cases json with
    | false => exact consume jump (textLong _ _ _ _)
    | true => exact consume jump (jsonLong _ _ _ _)

theorem equalLoad {b c : C3.Board} (reg : c.regions = b.regions) (wr : c.writes = b.writes)
    (p n : Nat) : C3.load c p n = C3.load b p n := by
  simp only [C3.load,C3.mapped,C3.byteAt,reg,wr]
  rfl

theorem equalBytes {b c : C3.Board} (reg : c.regions = b.regions) (wr : c.writes = b.writes)
    {p xs} (h : Bytes b p xs) : Bytes c p xs := by
  induction xs generalizing p with
  | nil => exact trivial
  | cons x xs ih =>
    exact ⟨h.1,(equalLoad reg wr _ _).trans h.2.1,ih h.2.2⟩

/-- For both exact MSG prefixes, the physical tests and the loaded
previous counter imply a call to request_version at its linked entry. -/
theorem compiledReading {m : Layout} {json : Bool} {n old : Nat} {ram other} (bs : List Nat)
    (source : line + width json = m.src)
    (size : n = width json + bs.length) (extent : m.src+bs.length = m.limit)
    (input : Bytes (before m json n ram other) m.src bs)
    (previous : C3.load (before m json n ram other) (m.obj+28) 4 = some old)
    (wp : C3.mapped (before m json n ram other) (m.sp+8) 4 true = true)
    (wr : C3.mapped (before m json n ram other) (m.sp+12) 4 true = true)
    (bound : old < modulus) (positive : 0 < decimal (digits bs))
    (restart : decimal (digits bs) ≤ old) :
    ∃ c, Path (before m json n ram other) c ∧ Frame m (before m json n ram other) c ∧
      AtRequest m c (decimal (digits bs)) := by
  have buf := m.buffer
  have stack := m.stack
  have obj := m.object
  have length : width json < n := by
    cases bs with
    | nil => simp [decimal,digits] at positive
    | cons x xs => rw [List.length_cons] at size; omega
  have fits : n < modulus := by change n < 4294967296; omega
  obtain ⟨b,p,h⟩ := matching m json n ram other length fits
  simp only [EmonRestartPrefix.observe,accepted,Prod.mk.injEq] at h
  obtain ⟨pc,halt,trap,sp,ob,beginLine,ptr,len,regions,writes⟩ := h
  have same : b.writes = (before m json n ram other).writes := writes
  have mapped : ∀ a, C3.mapped b a 4 true = C3.mapped (before m json n ram other) a 4 true :=
    fun a => by simp only [C3.mapped,regions]
  have entry : Entry m b := by
    refine ⟨⟨pc,by simp [live,halt,trap]⟩,?_,?_,ptr.trans source,?_,
      (mapped _).trans wp,(mapped _).trans wr⟩
    · exact sp.trans (Nat.mod_eq_of_lt (by change m.sp < 4294967296; omega))
    · exact ob.trans (Nat.mod_eq_of_lt (by change m.obj < 4294967296; omega))
    · rw [beginLine,len,mask,Nat.mod_eq_of_lt fits,size,← Nat.add_assoc,source,extent]
  have f : Frame m (before m json n ram other) b := ⟨regions,fun a w _ => equalLoad regions same a w⟩
  obtain ⟨c,q,g,req⟩ := compiledRestart bs entry (equalBytes regions same input) extent
    ((equalLoad regions same _ _).trans previous) bound positive restart
  exact ⟨c,.seq p q,f.trans g,req⟩

#print axioms compiledReading
/-! Nonvacuity at the same EM-D line address. The three boards exercise
the short text, long text fallback and exact JSON-positive paths. -/
namespace Examples

def initial : State := ⟨0,fun _ => 0,[],[],false,none⟩

def ram (src n : Nat) (hex previous : String) : List DataSegment :=
  [⟨⟨src,n,true⟩,hex⟩, ⟨⟨EmonBinary.obj+28,4,true⟩,previous⟩,
   ⟨⟨EmonBinary.obj+20,1,false⟩,"00"⟩,
   ⟨⟨EmonBinary.obj+22,4,true⟩,"02010000"⟩,
   ⟨⟨EmonBinary.obj+8,4,false⟩,"d852c93f"⟩,
   ⟨⟨EmonBinary.uart,4,false⟩,"10340c3c"⟩,
   uartVtable,versionString,
   ⟨⟨EmonBinary.sp-64,96,true⟩,String.ofList (List.replicate 192 '0')⟩]

private def visible (b : C3.Board) (p : Nat) : List Nat → Bool
  | [] => true
  | x::xs => x < 256 && C3.load b p 1 == some x && visible b (p+1) xs

private theorem visibleSound {b p xs} (input : visible b p xs = true) : Bytes b p xs := by
  induction xs generalizing p with
  | nil => exact trivial
  | cons x xs ih =>
    simp [visible] at input
    exact ⟨input.1.1,input.1.2,ih input.2⟩

def shortLayout : Layout :=
  ⟨EmonBinary.sp,EmonBinary.obj,line+4,line+6,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
def fallbackLayout : Layout :=
  ⟨EmonBinary.sp,EmonBinary.obj,line+4,line+14,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
def jsonLayout : Layout :=
  ⟨EmonBinary.sp,EmonBinary.obj,line+7,line+10,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def shortInput := before shortLayout false 6 (ram (line+4) 2 "3432" "2b000000") initial
def fallbackInput := before fallbackLayout false 14
  (ram (line+4) 10 "39393939393939393930" "ffc99a3b") initial
def jsonInput := before jsonLayout true 10 (ram (line+7) 3 "34327d" "2a000000") initial

theorem shortRequest : ∃ c, Path shortInput c ∧ Frame shortLayout shortInput c ∧
    AtRequest shortLayout c 42 :=
  compiledReading (m:=shortLayout) (json:=false) (n:=6) (old:=43)
    (ram:=ram (line+4) 2 "3432" "2b000000") (other:=initial) [52,50]
    rfl rfl rfl (visibleSound (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cutoffRequest : ∃ c, Path fallbackInput c ∧ Frame fallbackLayout fallbackInput c ∧
    AtRequest fallbackLayout c 999999999 :=
  compiledReading (m:=fallbackLayout) (json:=false) (n:=14) (old:=999999999)
    (ram:=ram (line+4) 10 "39393939393939393930" "ffc99a3b") (other:=initial)
    [57,57,57,57,57,57,57,57,57,48]
    rfl rfl rfl (visibleSound (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem jsonRequest : ∃ c, Path jsonInput c ∧ Frame jsonLayout jsonInput c ∧
    AtRequest jsonLayout c 42 :=
  compiledReading (m:=jsonLayout) (json:=true) (n:=10) (old:=42)
    (ram:=ram (line+7) 3 "34327d" "2a000000") (other:=initial) [52,50,125]
    rfl rfl rfl (visibleSound (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms shortRequest
#print axioms cutoffRequest
#print axioms jsonRequest
end Examples
end EmonRestartReading
