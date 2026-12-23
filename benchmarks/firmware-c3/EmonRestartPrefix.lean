import EmonRestartReturn
import Lean.Elab.Tactic

namespace EmonRestartPrefix
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartDigits
open EmonRestartCall EmonRestartScan EmonRestartLedger EmonRestartReturn
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def line := EmonBinary.line

def header : Bool → DataSegment
  | true => ⟨⟨line,7,true⟩,"7b224d5347223a"⟩
  | false => ⟨⟨line,4,true⟩,"4d53473a"⟩

def width (json : Bool) := if json then 7 else 4

def before (m : Layout) (json : Bool) (n : Nat) (ram : List DataSegment)
    (other : State) : C3.Board :=
  {cpu := {other with pc := 0x42011008, halted := false, trap := none, regs := fun r =>
      if r = 2 then m.sp else if r = 8 then m.obj else if r = 9 then line else
      if r = 18 then n else if r = 12 then 7 else other.regs r}
   regions := jsonPrefix :: textPrefix :: header json :: ram}

def code := [matchPrefix,shortLine,strncmp]

def steps (b : C3.Board) (n : Nat) :=
  C3Segments.run code b (List.replicate n .run)

theorem path {b c : C3.Board} {n} (execution : steps b n = some c) : Path b c := by
  induction n generalizing b with
  | zero =>
    change some b = some c at execution
    cases Option.some.inj execution
    exact .stop
  | succ n ih =>
    rw [steps,List.replicate_succ,C3Segments.run] at execution
    cases he : C3Segments.step code b .run with
    | none => simp [he] at execution
    | some t =>
      refine .seq ?_ (ih (b:=t) (by simpa [steps,he] using execution))
      cases hs : C3Segments.atPC code b.cpu.pc with
      | none => rw [C3Segments.reject_unknown_pc _ _ hs] at he; contradiction
      | some im =>
        rw [C3Segments.route_run _ _ _ hs] at he
        apply Path.one _ he
        unfold C3Segments.atPC at hs
        split at hs
        · rename_i a h
          obtain rfl := Option.some.inj hs
          have inside : a ∈ code.filter (fun im => C3Segments.startsAt im b.cpu.pc) := by rw [h]; simp
          have mem : a ∈ code := (List.mem_filter.mp inside).1
          simp only [code,List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl|rfl
          · exact .prefix
          · exact .short
          · exact .cmp
        · contradiction

def observe (b : C3.Board) :=
  (b.cpu.pc, b.cpu.halted, b.cpu.trap, read b.cpu 2, read b.cpu 8,read b.cpu 9,
    read b.cpu 15,read b.cpu 18,b.regions,b.writes)

def accepted (m : Layout) (json : Bool) (n : Nat) (ram : List DataSegment) (other : State) :=
  (0x4201103e, false, (none:Option Nat), mask m.sp, mask m.obj, line, line+width json,
    mask n,(before m json n ram other).regions,([] : List (Nat × Byte)))

def long (b : C3.Board) := atPC b 0x4201100c
def short (b : C3.Board) := atPC (reg (atPC b 0x42011060) 15 4 0x42011062) 0x42011024

/-- Ask the kernel to check reflexivity directly on these long reductions. -/
local elab "prefix_refl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_,_,rhs) := (← g.getType).eq? | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  Lean.Elab.Tactic.replaceMainGoal []

theorem textShort (m n ram other) :
    (steps (short (before m false n ram other)) 26).map observe =
      some (accepted m false n ram other) := by prefix_refl

theorem textLong (m n ram other) :
    (steps (long (before m false n ram other)) 55).map observe =
      some (accepted m false n ram other) := by prefix_refl

theorem jsonLong (m n ram other) :
    (steps (long (before m true n ram other)) 50).map observe =
      some (accepted m true n ram other) := by prefix_refl

end EmonRestartPrefix
