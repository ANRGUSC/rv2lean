import GatewayJSON
import GatewayFIFO

/-!
Construct a physical history from the linked seven-byte copy and consumer
windows. Split execution exactly at the cursor commits used by GatewayFIFO.
Each successful step returns the actual post-state paired with its Action
proof. Slot addresses are labels throughout this non-reusing block.
-/
namespace GatewayJSONHistory
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayQueueScenario GatewayJSON GatewayFIFO
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

local instance (b c : C3.Board) : Decidable (stable b c) := by
  unfold stable
  infer_instance

local instance (b : C3.Board) : Decidable (ready b) := by
  unfold ready
  infer_instance

def push (b : C3.Board) (slot : Nat) :
    Option { out : C3.Board // Action b none (.push slot) out none } := do
  let setup := setRegs b pushCaller.entry fun r =>
    if r = 2 then stack else if r = 18 then src else 0
  let ctor ← C3.run pushCaller setup (List.replicate 8 .run)
  guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 11 == src && read ctor.cpu 10 == slot)
  let c ← C3Segments.run ([copyCtor, copyOne] ++ json.extraCode) ctor
    (List.replicate (json.copySteps - 3) .run)
  guard (C3.load c slot 4 == some (slot+8) && C3.load c (slot+4) 4 == some json.payload.length &&
    readBytes c (slot+8) json.payload.length == some json.payload &&
    C3.load c (slot+8+json.payload.length) 1 == some 0)
  if h : stable b c ∧ c.cpu.pc = 0x4205555c ∧ ready c ∧ addr c.cpu 8 24 = q+24 ∧
      C3.load c (q+24) 4 = some slot ∧ C3.mapped c (q+24) 4 true = true ∧ slot+24 < modulus then
    match he : C3.run pushPostCopy c [.run,.run,.run] with
    | none => none
    | some out => return ⟨out, by
        obtain ⟨frame, site, live, base, dest, w, room⟩ := h
        exact .push frame site live base dest w room he⟩
  else none

def popAtFront (b : C3.Board) (slot : Nat) :
    Option { out : C3.Board // Action b none (.pop slot) out (some slot) } := do
  let parser ← atParser b
  guard (C3.load parser (stack+104) 4 == some (slot+8) &&
    C3.load parser (stack+108) 4 == some (slot+8+json.payload.length) &&
    readBytes parser (slot+8) json.payload.length == some json.payload)
  let setup := { parser with cpu := { parser.cpu with pc := popCaller.entry } }
  let disposing ← C3Segments.run [popCaller, GatewayQueueLocal.pop] setup (List.replicate 11 .run)
  guard (disposing.cpu.pc == dispose.entry && read disposing.cpu 10 == slot)
  let c ← C3.run dispose disposing (List.replicate 5 .run)
  if h : stable b c ∧ c.cpu.pc = 0x42051e6c ∧ ready c ∧ addr c.cpu 8 8 = q+8 ∧
      C3.load c (q+8) 4 = some slot ∧ C3.load c (q+24) 4 = some (front+48) ∧
      slot < front+48 ∧ C3.mapped c (q+8) 4 true = true ∧ slot+24 < modulus ∧
      C3.load c (addr c.cpu 2 12) 4 = some 0x4205413a then
    match he : C3.run GatewayQueueLocal.pop c [.run,.run,.run,.run] with
    | none => none
    | some out => return ⟨out, by
        obtain ⟨frame, site, live, base, source, last, nonempty, w, room, saved⟩ := h
        exact .pop frame site live base source last nonempty w room saved he⟩
  else none

/-- Continue from the pop's cursor store through its compiled return, then
observe the two result gates with the same external inputs as drainWith. -/
def outcome (b : C3.Board) (slot parseCode : Nat) (result : GatewayLedger.Outcome) :
    Option { out : C3.Board // Action b (some slot) (.outcome slot result) out none } := do
  let ret ← C3.run GatewayQueueLocal.pop b [.run,.run,.run]
  guard (ret.cpu.pc == 0x4205413a)
  let (out, obs) ← classify ⟨ret, slot, slot, []⟩ parseCode 0
  let expected : GatewayTraceBridge.Observed Nat := match result with
    | .parseFailed => .parserFailed slot
    | .attempted ok => .dispatchReturned slot ok
  guard (obs == expected)
  if frame : stable b out then return ⟨out, .classify frame⟩ else none

def path : List (GatewayLedger.Event Nat) :=
  [.push front, .push dst, .pop front, .outcome front (.attempted false),
   .pop dst, .outcome dst .parseFailed]

def witness : Option { out : C3.Board // History json.initial none path out none } := do
  let one ← push json.initial front
  let two ← push one.val dst
  let left ← popAtFront two.val front
  let returned ← outcome left.val front 0 (.attempted false)
  let empty ← popAtFront returned.val dst
  let done ← outcome empty.val dst 1 .parseFailed
  return ⟨done.val, .more one.property (.more two.property (.more left.property
    (.more returned.property (.more empty.property (.more done.property .stop)))))⟩

theorem nonemptyWitness : witness.isSome = true := by rfl

def output := (witness.get nonemptyWitness).val

theorem actualHistory : History json.initial none path output none :=
  (witness.get nonemptyWitness).property

def finalState : GatewayLedger.Ledger Nat :=
  { pushed := [front,dst], removed := [front,dst],
    classified := [(front, .attempted false), (dst, .parseFailed)] }

/-- Specialize the arbitrary-history theorem, without assuming a successful
abstract evaluation. The result relates the drained ledger to actual RAM. -/
theorem compiledJSONFIFO :
    GatewayLedger.coherent finalState ∧ finalState.pushed.Nodup ∧
    Represents front output none finalState ∧
    cursors output (front+48) (front+48) := by
  have initial : cursors json.initial front front := ⟨rfl, rfl⟩
  obtain ⟨t, run, co, fresh, rel⟩ := compiled_fifo initial actualHistory
  have recorded : GatewayLedger.run {} path = some finalState := by decide
  have eq : t = finalState := Option.some.inj (run.symm.trans recorded)
  subst t
  refine ⟨co, fresh, rel, ?_⟩
  obtain ⟨lo, hi, cur, pushes, pops, _⟩ := rel.layout
  have l : lo = front+48 := pops.bounds.1
  have h : hi = front+48 := pushes.bounds.1
  rwa [l, h] at cur

#print axioms nonemptyWitness
#print axioms actualHistory
#print axioms compiledJSONFIFO
end GatewayJSONHistory
