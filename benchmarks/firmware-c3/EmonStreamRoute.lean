import EmonChannel
import EmonAvailability
import EmonBinary32

/-!
EM-D callback and linked key selection. The incoming parsed object uses
one key stored inline and an adjacent integer slot. Execute the three
lookups, including the ArduinoJson pool resolver, with the *same* object.
Only the two ROM calls and the publish_state return are modeled inside
the scan. The JSON deserializer that produced this object is still open.
-/
namespace EmonStreamRoute
open RV2Lean Machine.RiscV EmonBinary EmonChannel EmonWindows EmonStreamWindows
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def pool := 0x3fca6300
def manager := 0x3fca6320
def doc := 0x3fca6360
def objectArg := 0x3fca6380
def closure := 0x3fca6390
def key := variant-8

/-- These are fixture addresses in EM-D's dynamic DRAM range. The
inequalities cover the whole callback stack and the actual sizes mapped
below. They do not assert that a runtime allocator chose these addresses. -/
theorem fixtureRanges :
    0x3fc9a180 ≤ sp-320 ∧ sp+80 ≤ parser ∧ parser+48 ≤ key ∧
    key+16 ≤ pool ∧ pool+16 ≤ manager ∧ manager+48 ≤ doc ∧
    doc+8 ≤ objectArg ∧ objectArg+8 ≤ closure ∧ closure+12 ≤ pool+160 ∧
    pool+160 ≤ 0x3fce0000 := by
  decide +kernel

def region (p n : Nat) : DataSegment :=
  ⟨⟨p,n,true⟩,String.ofList (List.replicate (2*n) '0')⟩

def initial : Option C3.Board := do
  let registeredBoard ← registered
  return {registeredBoard with regions := registeredBoard.regions ++
    [region line 1025,region EmonStream.count 2,region (obj+12) 8,
     region (sp-320) 400,region parser 48,region key 16,region pool 160,
     ⟨⟨obj+8,4,true⟩,"d852c93f"⟩,⟨⟨uart,4,true⟩,"10340c3c"⟩,
     ⟨⟨EmonStream.uartDispatch+8,8,false⟩,"ba8101428c800142"⟩]}

def digits : List Nat := [49,54,55,55,55,50,49,55]
def raw (a b : Nat) : List Nat := [123,34,a,b,34,58] ++ digits ++ [125]

/-- Specialize the general loop to reports of fewer than 64 bytes.
Explicit unfolding avoids reducing well-founded recursion on full boards. -/
def part (b : C3.Board) (xs : List Nat) : Option C3.Board := do
  let a ← EmonStream.poll b xs.length
  let out ← if xs = [] then C3.step EmonStreamWindows.receive a .run else do
    let t ← EmonStream.requestArray a xs
    let v ← EmonStream.walk t xs
    C3.step EmonStreamWindows.receive v .run
  guard (out.cpu.pc == 0x420111e2)
  return EmonStream.pc out 0x42011254

def shortLineRun (b : C3.Board) (xs : List Nat) : Option C3.Board := do
  let x ← part b (xs.take 3)
  let y ← part x []
  let z ← part y ((xs.drop 3).take 6)
  let last := xs.drop 9 ++ [13]
  let a ← EmonStream.poll z (last.length+1)
  let t ← EmonStream.requestArray a (last ++ [10])
  let v ← EmonStream.walk t last
  EmonStream.finish v

section
open EmonStream
private theorem drainSmall (b : C3.Board) (xs : List Nat) (small : xs.length < 64) :
    drain b xs = (if xs = [] then C3.step EmonStreamWindows.receive b .run else do
      let t ← requestArray b xs
      let v ← EmonStream.walk t xs
      C3.step EmonStreamWindows.receive v .run) := by
  rw [drain]
  split
  · rfl
  · simp only [List.take_of_length_le (Nat.le_of_lt small),List.drop_eq_nil_of_le (Nat.le_of_lt small)]
    have zero (v : C3.Board) : drain v [] = C3.step EmonStreamWindows.receive v .run := by
      rw [drain,ite_eq_left rfl]
    simp only [zero]

private theorem reportStep (b : C3.Board) (xs last : List Nat) (rest : List (List Nat))
    (small : xs.length < 64) :
    reports b last (xs::rest) = (part b xs >>= fun v => reports v last rest) := by
  rw [reports]; simp only [drainSmall _ _ small]; by_cases h : xs = [] <;> simp [part,h,Option.bind_assoc]

theorem shortCorrect (b : C3.Board) (a c : Nat) :
    let xs := raw a c
    shortLineRun b xs = reports b (xs.drop 9 ++ [13]) [xs.take 3, [], (xs.drop 3).take 6] := by
  intro xs
  have small : xs.length = 15 := rfl
  have last (v : C3.Board) : receiveBatch v (xs.drop 9 ++ [13]) = (do
      let t ← requestArray v ((xs.drop 9 ++ [13]) ++ [10])
      let w ← EmonStream.walk t (xs.drop 9 ++ [13])
      EmonStream.finish w) := by
    rw [receiveBatch,ite_eq_left (by simp [small])]
  simp only [reportStep (xs:=xs.take 3) _ _ _ (by simp [small]),reportStep (xs:=[]) _ _ _ (by simp),
    reportStep (xs:=(xs.drop 3).take 6) _ _ _ (by simp [small])]
  simp only [shortLineRun,reports,last]

#print axioms shortCorrect
end

def assembled (a b : Nat) : Option C3.Board := do
  let start ← initial
  let armed := {start with cpu := {start.cpu with pc := 0x42011254, regs := fun r =>
    if r = 2 then sp else if r = 8 then obj else start.cpu.regs r}}
  let xs := raw a b
  shortLineRun armed xs

/-- The same board reaches logging, the null raw-callback test and JSON
entry with a key split across polls, an empty poll and a split number. -/
def launched (a b : Nat) : Option C3.Board := do
  let armed ← assembled a b
  guard (armed.cpu.pc == 0x420112da && read armed.cpu 9 == 15 &&
    read armed.cpu 19 == line && C3.load armed EmonStream.count 2 == some 0)
  guard (read armed.cpu 2 == sp)
  let start ← EmonStream.toJSON armed
  guard (start.cpu.pc == callbackLaunch.base)
  let alloc ← C3.run callbackLaunch start (List.replicate 10 .run)
  guard (read alloc.cpu 10 == 12)
  let after ← resume 0x4209da9c closure alloc
  let endCall ← C3.run callbackLaunch after (List.replicate 14 .run)
  guard (endCall.cpu.pc == 0x42013ace && read endCall.cpu 10 == line &&
    read endCall.cpu 11 == 15 && C3.load endCall closure 4 == some obj &&
    C3.load endCall (closure+4) 4 == some line && C3.load endCall (closure+8) 4 == some 15)
  return endCall

/-- Restricted JSON handoff. Extract the actual two key bytes and
copy the eight input digits into the numeric parser buffer. Put the
returning integer directly in slot 1 of the object, next to its key. -/
def objectModel (b : C3.Board) : Option C3.Board := do
  let p := read b.cpu 10
  let arg := read b.cpu 12
  let code ← C3.load b (arg+12) 4
  let a ← C3.load b (p+2) 1
  let c ← C3.load b (p+3) 1
  let text ← (List.range 16).mapM (fun i => C3.load b (p+i) 1)
  guard (text == raw a c ++ [0] && code == iterator.base)
  let input ← (List.range 8).foldlM (fun s i => do
    let x ← C3.load b (p+6+i) 1
    C3.store s (parser+32+i) 1 x) b
  let tokenEntry := {input with cpu := {pc := numericCall.base, memory := [], regs := fun r =>
      if r = 2 then sp-128 else if r = 8 then parser else if r = 9 then 8 else
      if r = 18 then variant else 0}}
  let tokenDone ← run [numericCall, parseToken, integerResult, tokenEpilogue,
    unsignedCase, setInteger] tokenEntry 220
  guard (tokenDone.cpu.pc == 0x42012e5a && C3.load tokenDone variant 4 == some 16777217 &&
    C3.load tokenDone (variant+4) 1 == some 10)
  let s ← C3.store tokenDone objectArg 4 doc
  let s ← C3.store s (objectArg+4) 4 manager
  let s ← C3.store s (doc+4) 1 32
  let s ← C3.store s (manager+44) 4 pool
  let s ← C3.store s (pool+4) 4 key
  let s ← C3.store s key 4 (a+256*c)
  let s ← C3.store s (key+4) 1 2
  let s ← C3.store s (key+6) 2 1
  let s ← C3.store s (variant+6) 2 65535
  return {s with cpu := {pc := code, memory := [], regs := fun r =>
    if r = 2 then sp-64 else if r = 10 then arg else if r = 11 then objectArg else 0}}

def length2 (b : C3.Board) : Option C3.Board := do
  let p := read b.cpu 10
  let a ← C3.load b p 1
  let c ← C3.load b (p+1) 1
  guard (a != 0 && c != 0 && C3.load b (p+2) 1 == some 0)
  resume 0x40000374 2 b

def walk : Nat → C3.Board → Option C3.Board
  | 0, _ => none
  | n+1, b => do
    if b.cpu.pc == 0x420117ce then return b
    let v ← if b.cpu.pc == 0x40000374 then length2 b
      else if b.cpu.pc < findKey.base then C3.step resolveSlot b .run
      else C3.step findKey b .run
    walk n v

def find (b : C3.Board) : Option C3.Board := do
  guard (b.cpu.pc == 0x42011760)
  let call ← C3.run iterator b (List.replicate 7 .run)
  let back ← length2 call
  let enter ← C3.run iterator back (List.replicate 7 .run)
  guard (enter.cpu.pc == findKey.base)
  walk 128 enter

def entered (x y : Nat) : Option C3.Board := do
  let ctx ← launched x y
  let b ← objectModel ctx
  C3.run iterator b (List.replicate 16 .run)


/-- Execute lookup and the linked null test. No record of a publication
exists until the caller reaches publish_state with its actual arguments. -/
def one (b : C3.Board) (bits : Nat) : Option (C3.Board × List (Nat × Nat)) := do
  let observed ← find b
  let gate ← C3.step iterator observed .run
  if gate.cpu.pc == 0x420117de then return (gate, [])
  guard (gate.cpu.pc == 0x420117d0 && read gate.cpu 10 == variant)
  let convert ← C3.run iterator gate [.run,.run]
  let rom ← run [asFloat,unsignedToFloat] convert 22
  guard (read rom.cpu 10 == 16777217)
  let result := EmonBinary32.encode (read rom.cpu 10)
  guard (result == bits)
  let resumed ← resume 0x40000810 result rom
  let converted ← C3.run unsignedToFloat resumed (List.replicate 5 .run)
  guard (converted.cpu.pc == 0x420117d6)
  let published ← C3.run iterator converted [.run,.run,.run]
  let args := (read published.cpu 10, read published.cpu 11)
  let after ← resume 0x42017e3e 0 published
  return (after, [args])

def cursor (b : C3.Board) : Option C3.Board := do
  guard (b.cpu.pc == 0x420117de)
  C3.run iterator b [.run,.run]

def scan (x y bits : Nat) : Option (List (Nat × Nat)) := do
  let b ← entered x y
  let (v,first) ← one b bits
  let pstart ← cursor v
  let (p,second) ← one pstart bits
  let estart ← cursor p
  let (e,third) ← one estart bits
  let stop ← cursor e
  let done ← C3.run iterator stop [.run,.run,.run,.run]
  guard (done.cpu.pc == 0x42011794 && read done.cpu 8 == table+24)
  return first ++ second ++ third


set_option Elab.async false
/-- Under the stated ROM rounding result for 16,777,217, the actual
callback publishes exactly one measurement at the configured sensor. -/
theorem voltage : scan 86 49 0x4b800000 = some [(0x3fc94e78,0x4b800000)] := by decide +kernel


theorem power : scan 80 49 0x4b800000 = some [(0x3fc94e2c,0x4b800000)] := by decide +kernel

theorem energy : scan 69 49 0x4b800000 = some [(0x3fc94de0,0x4b800000)] := by decide +kernel

-- An unconfigured V2 differs from the first key only at its second byte.
#guard scan 86 50 0x4b800000 == some []

#print axioms voltage
#print axioms power
#print axioms energy
end EmonStreamRoute
