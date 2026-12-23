import RV2Lean.ESP32C3

/-! Construct a C3 data segment from arbitrary bytes and read it back using
the same hex decoder used for linked data. All indices are byte offsets. -/
namespace FirmwareBytes
open RV2Lean Machine.RiscV

def digit (x : Nat) := Char.ofNat (if x < 10 then 48+x else 87+x)
def encode : List Nat → List Char
  | [] => []
  | x :: xs => digit (x/16) :: digit (x%16) :: encode xs

def segment (p : Nat) (xs : List Nat) : DataSegment :=
  ⟨⟨p,xs.length,true⟩,String.ofList (encode xs)⟩

@[simp] theorem length (xs) : (encode xs).length = 2 * xs.length := by
  induction xs <;> simp_all [encode] <;> omega

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
private theorem one : ∀ x : Fin 256,
    (segment 0 [x.val]).atAddress 0 = some (C3.tx x.val) := by decide +kernel

theorem head (p x xs) (bound : x < 256) :
    (segment p (x::xs)).atAddress p = some (C3.tx x) := by
  have h := one ⟨x,bound⟩
  simpa [DataSegment.atAddress,segment,encode,guard] using h

theorem tail (p x xs i) :
    (segment p (x::xs)).atAddress (p+(i+1)) =
      (segment (p+1) xs).atAddress ((p+1)+i) := by
  simp [DataSegment.atAddress,segment,encode,guard, Nat.mul_add, Nat.add_assoc,
    show i+1 = 1+i by omega]
  simp only [show p + (1 + i) - (p + 1) = i by omega,
    show (1 + i < xs.length + 1) ↔ (i < xs.length) by omega,
    show (1+(1+2*xs.length) ≤ 2*i+2) ↔ (2*xs.length ≤ 2*i) by omega,
    show 2 + 2*i = 2*i + 2 by omega, show 2 + (2*i+1) = 2*i+1+2 by omega,
    List.getElem?_cons_succ]

theorem atIndex (p : Nat) (xs : List Nat) (i x : Nat) (ok : xs[i]? = some x) (bound : x < 256) :
    (segment p xs).atAddress (p+i) = some (C3.tx x) := by
  induction xs generalizing p i with
  | nil => simp at ok
  | cons y ys ih =>
    cases i with
    | zero => simp at ok; subst y; exact head p x ys bound
    | succ i => rw [tail]; exact ih _ i (by simpa using ok)


def pack (v : Nat) := [v%256,(v/256)%256,(v/65536)%256,(v/16777216)%256]

theorem unpack (v : Nat) (h : v < 4294967296) :
    v%256 + ((v/256)%256*256 + ((v/65536)%256*65536 + (v/16777216)%256*16777216)) = v := by
  omega

theorem single {b : C3.Board} {p x : Nat} (mapped : C3.mapped b p 1 false = true)
    (bound : x < 256) (byte : C3.byteAt b p = some (C3.tx x)) :
    C3.load b p 1 = some x := by
  simp [C3.load,mapped,guard,List.range_succ,byte,C3.tx,Nat.mod_eq_of_lt bound]

theorem four {b : C3.Board} {p w x y z : Nat} (mapped : C3.mapped b p 4 false = true)
    (read : ∀ i n, [w,x,y,z][i]? = some n → C3.byteAt b (p+i) = some (C3.tx n)) :
    C3.load b p 4 = some (w%256 + (x%256*256 + (y%256*65536 + z%256*16777216))) := by
  have a := read 0 w rfl
  have c := read 1 x rfl
  have d := read 2 y rfl
  have e := read 3 z rfl
  simp only [C3.load,mapped,guard,show List.range 4 = [0,1,2,3] by rfl,
    List.mapM_cons,List.mapM_nil,a,c,d,e,Option.map_some,Option.bind_eq_bind,Option.bind_some,
    ↓reduceIte,Option.pure_def,Option.some.injEq]
  rw [show ∀ u v m n : Nat, [u,v,m,n].sum = u+(v+(m+n)) from
    fun _ _ _ _ => by simp]
  change w%256 * 1 + (x%256*256 + (y%256*65536 + z%256*16777216)) = _
  rw [Nat.mul_one]

theorem word {b : C3.Board} {p v : Nat} (mapped : C3.mapped b p 4 false = true)
    (bound : v < 4294967296)
    (read : ∀ i x, (pack v)[i]? = some x → C3.byteAt b (p+i) = some (C3.tx x)) :
    C3.load b p 4 = some v := by
  unfold pack at read
  have h := four mapped read
  simp only [Nat.mod_mod] at h
  rw [h,unpack v bound]

end FirmwareBytes
