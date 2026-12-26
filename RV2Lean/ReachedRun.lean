import RV2Lean.Reached

/-! Run a reached-code import on concrete inputs. RAM is an array here, since a
    list costs its whole length for each byte. `run_correct` proves that the
    outcome is the one of the lifted code, step for step. -/
open Machine.RiscV
namespace RV2Lean.C.Reached

/-- The memory field of `core` is ignored. -/
structure Fast where
  core : State
  ram : Array Byte

def Fast.state (x : Fast) : State := {x.core with memory := x.ram.toList}

inductive Access where
  | load (d a : Reg) (i : Int) (n : Nat) (f : Nat → Nat)
  | store (a v : Reg) (i : Int) (n : Nat)

def access : Instr → Option Access
  | .lb d a i => some (.load d a i 1 fun x => unsigned (sext 8 x))
  | .lh d a i => some (.load d a i 2 fun x => unsigned (sext 16 x))
  | .lw d a i => some (.load d a i 4 id)
  | .lbu d a i => some (.load d a i 1 id)
  | .lhu d a i => some (.load d a i 2 id)
  | .sb a v i => some (.store a v i 1)
  | .sh a v i => some (.store a v i 2)
  | .sw a v i => some (.store a v i 4)
  | _ => none

def fits (m : Array Byte) (a n : Nat) : Bool := (List.range n).all fun j => mask (a+j) < m.size

def value (m : Array Byte) (a n : Nat) : Nat :=
  ((List.range n).map fun j => ((m[mask (a+j)]?).getD ⟨0,by decide⟩).val * 256^j).sum

def put (m : Array Byte) (a n v : Nat) : Array Byte :=
  (List.range n).foldl (fun m i => m.setIfInBounds (mask (a+i)) ⟨(v / 256^i) % 256, by omega⟩) m

def Fast.step (code : Code) (x : Fast) : Option Fast :=
  match find code x.core.pc with
  | none => none
  | some r =>
    match access r.op with
    | none => (execute r.width r.op x.core).map (⟨·,x.ram⟩)
    | some (.load d a i n f) =>
      let p := addr x.core a i
      some (if fits x.ram p n then
        ⟨{write x.core d (f (value x.ram p n)) with
            pc := mask (x.core.pc+r.width), events := x.core.events ++ [.load p n]},x.ram⟩
      else ⟨trapState x.core 1,x.ram⟩)
    | some (.store a v i n) =>
      let p := addr x.core a i
      let w := Machine.RiscV.read x.core v
      some (if fits x.ram p n then
        ⟨{x.core with pc := mask (x.core.pc+r.width), events := x.core.events ++ [.store p n w]},put x.ram p n w⟩
      else ⟨trapState x.core 1,x.ram⟩)

private theorem write_events (s : State) (d : Reg) (v : Nat) : (write s d v).events = s.events := by
  unfold write; split <;> rfl

private theorem load_eq (x : Fast) (a n : Nat) :
    loadLE x.state a n = if fits x.ram a n then some (value x.ram a n) else none := by
  simp only [loadLE,Fast.state,fits,value,Array.length_toList,Array.getElem?_toList]
  rfl

private theorem put_eq (m : Array Byte) (a n v : Nat) : (put m a n v).toList =
    (List.range n).foldl (fun m i => m.set (mask (a+i)) ⟨(v / 256^i) % 256, by omega⟩) m.toList := by
  unfold put
  generalize List.range n = l
  induction l generalizing m with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons]; rw [ih, Array.toList_setIfInBounds]

private theorem read_state (x : Fast) (r : Reg) : Machine.RiscV.read x.state r = Machine.RiscV.read x.core r := rfl
private theorem addr_state (x : Fast) (r : Reg) (i : Int) : addr x.state r i = addr x.core r i := rfl

private theorem write_state (x : Fast) (d : Reg) (v : Nat) :
    write x.state d v = {write x.core d v with memory := x.ram.toList} := by
  unfold write Fast.state; split <;> rfl

private theorem choose_state (x : Fast) (w : Nat) (d : Int) (p : Prop) [Decidable p] :
    choose x.state w d p = (choose x.core w d p).map fun t => Fast.state ⟨t,x.ram⟩ := by
  unfold choose; split <;> rfl

private theorem data_state (x : Fast) (w : Nat) (t : State) :
    data w x.state (some {t with memory := x.ram.toList}) =
      (data w x.core (some t)).map fun t => Fast.state ⟨t,x.ram⟩ := by
  simp only [data,Option.map_some]
  split
  · rfl
  · split <;> rfl

private theorem write_next (x : Fast) (w : Nat) (d : Reg) (v : Nat) :
    data w x.state (some (next (write x.state d v))) =
      (data w x.core (some (next (write x.core d v)))).map fun t => Fast.state ⟨t,x.ram⟩ := by
  rw [write_state]
  exact data_state x w (next (write x.core d v))

private theorem other (w : Nat) (op : Instr) (x : Fast) (h : access op = none) :
    execute w op x.state = (execute w op x.core).map fun t => Fast.state ⟨t,x.ram⟩ := by
  cases op <;> try contradiction
  case beq | bne | blt | bge | bltu | bgeu => exact choose_state x w _ _
  case jal | jalr =>
    simp only [execute,jumpTo,addr_state,write_state,show x.state.pc = x.core.pc from rfl]
    split <;> rfl
  case ecall | ebreak =>
    simp only [execute,exec,data]
    split <;> rfl
  case fence p a b => exact data_state x w {next x.core with events := x.core.events ++ [.fence p a b]}
  case div a b | rem a b =>
    simp only [execute,exec,read_state]
    by_cases z : Machine.RiscV.read x.core b = 0
    · simp only [z,ite_true]
      exact write_next x w _ _
    · simp only [z,ite_false]
      exact write_next x w _ _
  all_goals exact write_next x w _ _

theorem Fast.step_correct (code : Code) (x : Fast) (ok : x.core.trap = none) :
    dispatch code x.state = (x.step code).map Fast.state := by
  unfold dispatch Fast.step
  rw [show x.state.pc = x.core.pc from rfl]
  cases find code x.core.pc with
  | none => rfl
  | some r =>
    simp only [bind,Option.bind_some]
    cases kind : access r.op with
    | none =>
      dsimp only
      rw [other r.width r.op x kind,Option.map_map]
      rfl
    | some a =>
      cases a with
      | load d a i n f =>
        have ex : execute r.width r.op x.state = data r.width x.state
            (loadResult x.state (addr x.core a i) n fun v => next (write x.state d (f v))) := by
          cases op : r.op <;> simp [op,access] at kind <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := kind <;> rfl
        rw [ex]
        cases fit : fits x.ram (addr x.core a i) n with
        | true =>
          simp only [loadResult,load_eq,fit,ite_true,data,next,write_state]
          split
          next e => rw [e]; simp [Fast.state,write_pc,write_events]
          · simp [Fast.state,write_trap,write_events,ok]
        | false =>
          simp only [loadResult,load_eq,fit,data]
          split <;> simp [Fast.state,trapState]
      | store a v i n =>
        have ex : execute r.width r.op x.state = data r.width x.state
            (storeResult x.state (addr x.core a i) n (Machine.RiscV.read x.core v)) := by
          cases op : r.op <;> simp [op,access] at kind <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := kind <;> rfl
        rw [ex]
        have st : storeLE (next x.state) (addr x.core a i) n (Machine.RiscV.read x.core v) =
            if fits x.ram (addr x.core a i) n then
              some {next x.state with memory := (put x.ram (addr x.core a i) n (Machine.RiscV.read x.core v)).toList}
            else none := by
          simp only [storeLE,fits,put_eq,next,Fast.state,Array.length_toList]
          rfl
        unfold storeResult
        rw [st]
        cases fit : fits x.ram (addr x.core a i) n with
        | true =>
          simp only [ite_true,data]
          split
          next e => rw [e]; simp [Fast.state,next]
          · simp [Fast.state,next,ok]
        | false =>
          simp only [data]
          split <;> simp [Fast.state,trapState,fit]

inductive Kind where
  | returned | exhausted | fault | outside
  deriving Repr, DecidableEq

def Kind.outcome : Kind → State → Outcome
  | .returned => .returned
  | .exhausted => .exhausted
  | .fault => .fault
  | .outside => .outside

def run (code : Code) (stop : Nat) : Nat → Fast → Kind × Fast
  | 0, x =>
    if x.core.halted || x.core.trap.isSome then (.fault,x)
    else if x.core.pc = stop then (.returned,x) else (.exhausted,x)
  | n+1, x =>
    if x.core.halted || x.core.trap.isSome then (.fault,x)
    else if x.core.pc = stop then (.returned,x)
    else match x.step code with
      | none => (.outside,x)
      | some y => run code stop n y

/-- The array run and `lifted` end in the same way, in the same state. -/
theorem run_correct (code : Code) (stop n : Nat) (x : Fast) :
    drive (dispatch code) stop n x.state = (run code stop n x).1.outcome (run code stop n x).2.state := by
  induction n generalizing x with
  | zero =>
    simp only [drive,run]
    rw [show x.state.halted = x.core.halted from rfl, show x.state.trap = x.core.trap from rfl,
      show x.state.pc = x.core.pc from rfl]
    split
    · rfl
    · split <;> rfl
  | succ n ih =>
    simp only [drive,run]
    rw [show x.state.halted = x.core.halted from rfl, show x.state.trap = x.core.trap from rfl,
      show x.state.pc = x.core.pc from rfl]
    split
    · rfl
    next healthy =>
      split
      · rfl
      · rw [Fast.step_correct code x (by
          cases h : x.core.trap with
          | none => rfl
          | some _ => simp [h] at healthy)]
        cases x.step code with
        | none => rfl
        | some y => exact ih y

end RV2Lean.C.Reached
