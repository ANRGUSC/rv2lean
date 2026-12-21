import GatewayExecution
import GatewayDequeWitness

/-!
Inhabitation of the full branch-and-store relation. The four commits are
taken from one board history, starting at the last slot of a block. At the
allocator, delete and parser boundaries use the same ABI model as GatewayEdge.
The result carries proof terms for the actual runs and frame obligations.
-/
namespace GatewayPrefixWitness
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayQueueScenario GatewayEdge
open GatewayDeque GatewayDequeWitness GatewayEdgeCommit GatewayExecution

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

local instance (b : C3.Board) : Decidable (GatewayFIFO.ready b) := by
  unfold GatewayFIFO.ready
  infer_instance

local instance (b : C3.Board) (p : Nat) : Decidable (Mutable b p) := by
  unfold Mutable
  infer_instance

private def position (b : C3.Board) (p : Nat) (i : Pos) : Option (PLift (At blocks b p i)) :=
  if h : i.index < 21 ∧ fields b p = view i then
    some ⟨by
      obtain ⟨idx, words⟩ := h
      simp only [fields, view, List.cons.injEq, and_true] at words
      exact ⟨idx, words.1, words.2.1, words.2.2.1, words.2.2.2⟩⟩
  else none

private def unchanged (b c : C3.Board) (p : Nat) : Option (PLift (Frame b c p)) :=
  if h : fields c p = fields b p then
    some ⟨by
      simp only [fields, List.cons.injEq, and_true] at h
      intro a low high aligned
      have addr : a = p ∨ a = p+4 ∨ a = p+8 ∨ a = p+12 := by omega
      rcases addr with rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2⟩
  else none

abbrev Extends (b out : C3.Board) (event : GatewayLedger.Event Pos) :=
  ∀ {es t}, Prefix blocks out es t → Prefix blocks b (event :: es) t

private def pushCommit (v : C3.Board) (i : Pos) :
    Option { p : C3.Board × C3.Board //
      GatewayFIFO.ready p.1 ∧ PushReturn blocks i p.1 p.2 v.cpu.pc } := do
  if choice : v.cpu.pc = 0x42055578 then
    let aux ← C3.run edgeCaller v [.run,.run]
    let sub ← C3.run pushAux aux (List.replicate 14 .run)
    let size ← C3.run distance sub (List.replicate 23 .run)
    let alloc ← C3.run pushAux size (List.replicate 13 .run)
    guard (alloc.cpu.pc == 0x42133694 && read alloc.cpu 10 == 504)
    let ctor ← C3.run pushAux (onAllocation alloc) (List.replicate 4 .run)
    guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 10 == i.slot blocks)
    let c ← C3Segments.run [copyCtor,copyOne] ctor (List.replicate 31 .run)
    match ra : C3.load c (addr c.cpu 2 28) 4, s1 : C3.load c (addr c.cpu 2 20) 4,
        s2 : C3.load c (addr c.cpu 2 16) 4 with
    | some _, some _, some _ =>
      if h : GatewayFIFO.ready c ∧ c.cpu.pc = 0x4205278a ∧ read c.cpu 8 = q ∧
          C3.load c (i.link+4) 4 = some (blocks (i.link+4)) ∧ Mutable c (q+24) ∧
          i.link+4 < modulus ∧ blocks (i.link+4)+504 < modulus ∧
          (addr c.cpu 2 16+4 ≤ q+24 ∨ q+40 ≤ addr c.cpu 2 16) then
        match run : C3.run pushAux c (List.replicate 11 .run) with
        | some out => return ⟨(c,out), by
            obtain ⟨r,pc,base,link,w,n,m,away⟩ := h
            simp only [choice]
            exact ⟨r,.boundary pc base link w n m ra s1 s2 away run⟩⟩
        | none => none
      else none
    | _, _, _ => none
  else
    let ctor ← C3.run pushCaller v [.run]
    guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 10 == i.slot blocks)
    let c ← C3Segments.run [copyCtor,copyOne] ctor (List.replicate 31 .run)
    if h : v.cpu.pc = 0x42055558 ∧ GatewayFIFO.ready c ∧ c.cpu.pc = 0x4205555c ∧
        addr c.cpu 8 24 = q+24 ∧ C3.mapped c (q+24) 4 true = true then
      match run : C3.run pushPostCopy c [.run,.run,.run] with
      | some out => return ⟨(c,out), by
          obtain ⟨target,r,pc,base,w⟩ := h
          simp only [target]
          exact ⟨r,.ordinary pc base w run⟩⟩
      | none => none
    else none

private def put (start : C3.Board) (i : Pos) :
    Option { out : C3.Board // Extends start out (.push i) } := do
  let b ← C3.run pushCaller start [.run,.run]
  let f ← unchanged start b (q+8)
  let g ← unchanged start b (q+24)
  let hi ← position b (q+24) i
  if h : b.cpu.pc = 0x4205554c ∧ GatewayFIFO.ready b ∧ read b.cpu 8 = q ∧
      blocks i.link+504 < modulus then
    match test : C3.run pushCaller b (List.replicate 5 .run) with
    | none => none
    | some v =>
      let pair ← pushCommit v i
      let left ← unchanged b pair.val.1 (q+8)
      let right ← unchanged b pair.val.1 (q+24)
      return ⟨pair.val.2, by
        intro es t rest
        exact .gap f.down g.down (.put hi.down h.1 h.2.1 h.2.2.1 h.2.2.2 test
          left.down right.down pair.property.1 pair.property.2 rest)⟩
  else none

private def popCommit (v : C3.Board) (i : Pos) :
    Option { p : C3.Board × C3.Board //
      GatewayFIFO.ready p.1 ∧ PopReturn blocks i p.1 p.2 v.cpu.pc } := do
  let disposing ← C3.run popFull v [.run]
  guard (disposing.cpu.pc == dispose.entry && read disposing.cpu 10 == i.slot blocks)
  let post ← C3.run dispose disposing (List.replicate 5 .run)
  if choice : v.cpu.pc = 0x42051e7a then
    let del ← C3.run popFull post [.run,.run,.run]
    guard (del.cpu.pc == 0x4213338c && read del.cpu 10 == blocks i.link &&
      read del.cpu 11 == 504)
    let c := {del with cpu := {del.cpu with pc := read del.cpu 1}}
    match ra : C3.load c (addr c.cpu 2 12) 4 with
    | none => none
    | some _ =>
      if h : GatewayFIFO.ready c ∧ c.cpu.pc = 0x42051e88 ∧ read c.cpu 8 = q ∧
          C3.load c (i.link+4) 4 = some (blocks (i.link+4)) ∧ Mutable c (q+8) ∧
          i.link+4 < modulus ∧ blocks (i.link+4)+504 < modulus ∧
          (addr c.cpu 2 12+4 ≤ q+8 ∨ q+24 ≤ addr c.cpu 2 12) then
        match run : C3.run popFull c (List.replicate 10 .run) with
        | some out => return ⟨(c,out), by
            obtain ⟨r,pc,base,link,w,n,m,away⟩ := h
            simp only [choice]
            exact ⟨r,.boundary pc base link w n m ra away run⟩⟩
        | none => none
      else none
  else
    match ra : C3.load post (addr post.cpu 2 12) 4 with
    | none => none
    | some _ =>
      if h : v.cpu.pc = 0x42051e68 ∧ GatewayFIFO.ready post ∧ post.cpu.pc = 0x42051e6c ∧
          addr post.cpu 8 8 = q+8 ∧ C3.mapped post (q+8) 4 true = true then
        match run : C3.run GatewayQueueLocal.pop post [.run,.run,.run,.run] with
        | some out => return ⟨(post,out), by
            obtain ⟨target,r,pc,base,w⟩ := h
            simp only [target]
            exact ⟨r,.ordinary pc base w ra run⟩⟩
        | none => none
      else none

private def take (start : C3.Board) (i : Pos) :
    Option { out : C3.Board // Extends start out (.pop i) } := do
  let parser ← atParser start
  guard (C3.load parser (stack+104) 4 == some (i.slot blocks+8) &&
    C3.load parser (stack+108) 4 == some (i.slot blocks+9) &&
    C3.load parser (i.slot blocks+8) 1 == some 49)
  let call ← C3.run popCaller {parser with cpu := {parser.cpu with pc := popCaller.entry}} [.run,.run]
  let b ← C3.run popFull call [.run,.run,.run]
  let f ← unchanged start b (q+8)
  let g ← unchanged start b (q+24)
  let lo ← position b (q+8) i
  let hi ← position b (q+24) GatewayDequeWitness.finish
  if h : i ≠ GatewayDequeWitness.finish ∧ b.cpu.pc = 0x42051e5c ∧ GatewayFIFO.ready b ∧ read b.cpu 8 = q ∧
      read b.cpu 10 = q ∧ blocks i.link+504 < modulus ∧ addr b.cpu 2 12 ≠ 0x60000000 ∧
      C3.mapped b (addr b.cpu 2 12) 4 true = true then
    match test : C3.run popFull b (List.replicate 5 .run) with
    | none => none
    | some v =>
      let pair ← popCommit v i
      let left ← unchanged b pair.val.1 (q+8)
      let right ← unchanged b pair.val.1 (q+24)
      return ⟨pair.val.2, by
        obtain ⟨ne,pc,r,base,queue,room,ram,w⟩ := h
        intro es t rest
        exact .gap f.down g.down (.take lo.down hi.down ne pc r base queue room ram w test
          left.down right.down pair.property.1 pair.property.2 rest)⟩
  else none

def crossing : Option { out : C3.Board // Prefix blocks edgeBoard path out } := do
  let one ← put edgeBoard first
  let ret ← C3.run pushAux one.val (List.replicate 7 .run)
  let resumed ← C3.run edgeCaller ret [.run]
  guard (resumed.cpu.pc == 0x42055562)
  let start := setRegs resumed pushCaller.entry fun r =>
    if r = 2 then stack else if r = 18 then src else 0
  let f ← unchanged one.val start (q+8)
  let g ← unchanged one.val start (q+24)
  let two ← put start second
  let removed ← take two.val first
  let returned ← C3.run popFull removed.val [.run,.run,.run]
  guard (returned.cpu.pc == 0x4205413a)
  let u ← unchanged removed.val returned (q+8)
  let v ← unchanged removed.val returned (q+24)
  let done ← take returned second
  return ⟨done.val, one.property (.gap f.down g.down (two.property
    (removed.property (.gap u.down v.down (done.property .stop)))))⟩

theorem nonempty : crossing.isSome = true := by rfl

def result := (crossing.get nonempty).val

/-- Apply the general execution theorem using both arms of both operations.
This projection ends immediately after the last cursor store, before
classification. The payload and dispatch witnesses are separate. -/
theorem compiledFourArms :
    Prefix blocks edgeBoard path result ∧
    ∃ t, GatewayLedger.run {} path = some t ∧ GatewayLedger.coherent t ∧
      t.pushed.Nodup ∧ t.removed = [first,second] ∧ t.pending = [] ∧
      Layout blocks first result t := by
  have lo : At blocks edgeBoard (q+8) first := ⟨by decide,rfl,rfl,rfl,rfl⟩
  have hi : At blocks edgeBoard (q+24) first := ⟨by decide,rfl,rfl,rfl,rfl⟩
  have actual : Prefix blocks edgeBoard path result := (crossing.get nonempty).property
  obtain ⟨t,ran,coherent,fresh,layout⟩ := compiledQueue lo hi actual
  have ht : GatewayLedger.run {} path = some
      {pushed := [first,second], removed := [first,second], inflight := [first,second]} := by decide
  obtain rfl := Option.some.inj (ran.symm.trans ht)
  exact ⟨actual, _, ran, coherent, fresh, rfl, rfl, layout⟩

#print axioms compiledFourArms
end GatewayPrefixWitness
