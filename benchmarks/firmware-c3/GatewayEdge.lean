import GatewayPopCommit
import GatewayQueueScenario

/-!
Deque block crossings in the development gateway. The map has spare capacity.
The allocator and sized delete are explicit ABI boundaries, with memory and
callee-saved registers preserved. The caller supplies the allocation and an
already initialized, disjoint payload block. No map reallocation is covered.
-/
namespace GatewayEdge
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayQueueScenario
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def distance : C.Image := ⟨0x420523b0, 0x420523b0,
  [.half 0x58 0x45, .half 0xdc 0x45, .half 0x54 0x41,
   .full (0xb3, 0x07, 0xf7, 0x40), .half 0x89 0x87, .full (0x33, 0x37, 0xe0, 0x00),
   .half 0x99 0x8f, .half 0x55 0x47, .full (0xb3, 0x87, 0xe7, 0x02),
   .half 0x18 0x41, .half 0x88 0x45, .half 0x15 0x8f,
   .full (0xb7, 0xb6, 0xaa, 0xaa), .full (0x93, 0x86, 0xb6, 0xaa), .half 0x0d 0x87,
   .full (0x33, 0x07, 0xd7, 0x02), .half 0xba 0x97, .half 0x98 0x41,
   .half 0x19 0x8d, .half 0x0d 0x85, .full (0x33, 0x05, 0xd5, 0x02),
   .half 0x3e 0x95, .half 0x82 0x80]⟩

def popFull : C.Image := ⟨0x42051e56, 0x42051e56,
  [.half 0x41 0x11, .half 0x22 0xc4, .half 0x2a 0x84,
   .half 0x1c 0x48, .half 0x08 0x45, .half 0x06 0xc6,
   .half 0xa1 0x17, .full (0x63, 0x0b, 0xf5, 0x00), .full (0xef, 0xa0, 0x0c, 0xf0),
   .half 0x1c 0x44, .half 0xe1 0x07, .half 0xb2 0x40,
   .half 0x1c 0xc4, .half 0x22 0x44, .half 0x41 0x01,
   .half 0x82 0x80, .full (0xef, 0xa0, 0xec, 0xee), .half 0x48 0x44,
   .full (0x93, 0x05, 0x80, 0x1f), .full (0xef, 0x10, 0x8e, 0x50), .half 0x5c 0x48,
   .full (0x13, 0x87, 0x47, 0x00), .half 0xdc 0x43, .half 0x58 0xc8,
   .full (0x13, 0x87, 0x87, 0x1f), .half 0x5c 0xc4, .half 0x18 0xc8,
   .half 0xd9 0xbf]⟩

def pushAux : C.Image := ⟨0x420526ce, 0x420526ce,
  [.half 0x01 0x11, .half 0x22 0xcc, .half 0x4e 0xc6,
   .half 0x2a 0x84, .half 0xae 0x89, .full (0x93, 0x05, 0x85, 0x00),
   .half 0x61 0x05, .half 0x06 0xce, .half 0x26 0xca,
   .half 0x4a 0xc8, .half 0x52 0xc4, .half 0x56 0xc2,
   .half 0x5a 0xc0, .full (0xef, 0xf0, 0x7f, 0xcc), .full (0xb7, 0xb7, 0xaa, 0x0a),
   .full (0x93, 0x87, 0xa7, 0xaa), .full (0x63, 0x18, 0xf5, 0x00), .full (0x37, 0x85, 0x18, 0x3c),
   .full (0x13, 0x05, 0x85, 0x1e), .full (0xef, 0x10, 0x0e, 0x61), .full (0x03, 0x29, 0x44, 0x02),
   .half 0x04 0x40, .half 0x5c 0x40, .half 0x85 0x46,
   .full (0x33, 0x07, 0x99, 0x40), .half 0x09 0x87, .full (0x33, 0x87, 0xe7, 0x40),
   .full (0x63, 0xee, 0xe6, 0x04), .half 0x4c 0x48, .full (0x33, 0x0a, 0xb9, 0x40),
   .full (0x13, 0x5b, 0x2a, 0x40), .full (0x13, 0x07, 0x2b, 0x00), .full (0x13, 0x16, 0x17, 0x00),
   .full (0x63, 0x72, 0xf6, 0x0a), .half 0x99 0x8f, .half 0x85 0x83,
   .half 0x8a 0x07, .half 0xbe 0x94, .full (0x13, 0x06, 0x49, 0x00),
   .half 0x0d 0x8e, .half 0x91 0x47, .full (0x63, 0xf7, 0xb4, 0x06),
   .half 0x26 0x85, .full (0x63, 0xca, 0xc7, 0x06), .full (0x63, 0x14, 0xf6, 0x00),
   .half 0x9c 0x41, .half 0x9c 0xc0, .half 0x9c 0x40,
   .full (0x33, 0x89, 0x44, 0x01), .half 0x44 0xc8, .half 0x5c 0xc4,
   .full (0x93, 0x87, 0x87, 0x1f), .half 0x1c 0xc8, .full (0x83, 0x27, 0x09, 0x00),
   .full (0x23, 0x22, 0x24, 0x03), .half 0x5c 0xcc, .full (0x93, 0x87, 0x87, 0x1f),
   .half 0x1c 0xd0, .full (0x13, 0x05, 0x80, 0x1f), .full (0xef, 0x00, 0xbe, 0x71),
   .full (0x23, 0x22, 0xa9, 0x00), .half 0x08 0x4c, .half 0xce 0x85,
   .full (0xef, 0x40, 0x7e, 0xa4), .half 0x5c 0x50, .half 0xf2 0x40,
   .half 0xd2 0x44, .full (0x13, 0x87, 0x47, 0x00), .half 0xdc 0x43,
   .half 0x58 0xd0, .half 0x42 0x49, .full (0x13, 0x87, 0x87, 0x1f),
   .half 0x5c 0xcc, .half 0x18 0xd0, .half 0x1c 0xcc,
   .half 0x62 0x44, .half 0xb2 0x49, .half 0x22 0x4a,
   .half 0x92 0x4a, .half 0x02 0x4b, .half 0x05 0x61,
   .half 0x82 0x80]⟩

def edgeCaller : C.Image := ⟨0x42055578, 0x42055578,
  [.full (0x13, 0x05, 0x87, 0x63), .full (0xef, 0xd0, 0x2f, 0x95), .half 0xcd 0xb7]⟩

def oldBlock := 0x3fc82e20
def newBlock := 0x3fc82000
def node := 0x3fc85008

-- Both empty-queue cursors start at the last slot of a 21-object block.
-- The second block is at a *lower* address, so an address sort is incorrect.
def edgeBoard : C3.Board :=
  { cpu := { pc := pushCaller.entry, memory := [],
             regs := fun r => if r = 2 then stack else if r = 18 then src else 0 },
    regions := [
      ⟨⟨q, 8, false⟩, "0050c83f08000000"⟩,
      ⟨⟨q+8, 16, true⟩, "0030c83f202ec83f1830c83f0850c83f"⟩,
      ⟨⟨q+24, 16, true⟩, "0030c83f202ec83f1830c83f0850c83f"⟩,
      ⟨⟨node-8, 32, true⟩, "0000000000000000202ec83f"⟩,
      ⟨⟨oldBlock, 504, true⟩, ""⟩, ⟨⟨newBlock, 504, true⟩, ""⟩,
      ⟨⟨stack-80, 320, true⟩, ""⟩,
      ⟨⟨src, 8, false⟩, "0032c83f01000000"⟩, ⟨⟨srcBytes, 1, false⟩, "31"⟩] }

def throughAllocatorCall : Option C3.Board := do
  let edge ← C3.run pushCaller edgeBoard (List.replicate 7 .run)
  let aux ← C3.run edgeCaller edge (List.replicate 2 .run)
  let sub ← C3.run pushAux aux (List.replicate 14 .run)
  let checkSize ← C3.run distance sub (List.replicate 23 .run)
  C3.run pushAux checkSize (List.replicate 13 .run)

-- Return from the external allocator in the board model.
def onAllocation (b : C3.Board) : C3.Board :=
  {b with cpu := {write b.cpu 10 newBlock with pc := read b.cpu 1}}

def throughPush : Option C3.Board := do
  let alloc ← throughAllocatorCall
  guard (alloc.cpu.pc == 0x42133694 && read alloc.cpu 10 == 504)
  let ctor ← C3.run pushAux (onAllocation alloc) (List.replicate 4 .run)
  guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 10 == front && read ctor.cpu 11 == src)
  let copied ← C3Segments.run [copyCtor, copyOne] ctor (List.replicate 31 .run)
  let ret ← C3.run pushAux copied (List.replicate 18 .run)
  C3.run edgeCaller ret [.run]

def twice : Option C3.Board := do
  let once ← throughPush
  guard (once.cpu.pc == 0x42055562 && C3.load once (node+4) 4 == some newBlock)
  guard (C3.load once front 4 == some (front+8) && C3.load once (front+4) 4 == some 1 &&
    C3.load once (front+8) 1 == some 49 && C3.load once (front+9) 1 == some 0)
  let (second, slot) ← admit once
  guard (slot == newBlock)
  return second

def throughDeleteCall : Option C3.Board := do
  let queued ← twice
  let parser ← atParser queued
  guard (C3.load parser (stack+104) 4 == some (front+8) &&
    C3.load parser (stack+108) 4 == some (front+9))
  let setup := {parser with cpu := {parser.cpu with pc := popCaller.entry}}
  let popBoard ← C3.run popCaller setup [.run,.run]
  let disposing ← C3.run popFull popBoard (List.replicate 9 .run)
  guard (disposing.cpu.pc == dispose.entry && read disposing.cpu 10 == front)
  let drop ← C3.run dispose disposing (List.replicate 5 .run)
  C3.run popFull drop [.run,.run,.run]

def throughPop : Option C3.Board := do
  let deleting ← throughDeleteCall
  guard (deleting.cpu.pc == 0x4213338c && read deleting.cpu 10 == oldBlock &&
    read deleting.cpu 11 == 504)
  -- Sized delete is external. Resume with preserved callee-saved registers
  -- and an unchanged live map, queue object and caller stack.
  let resume := {deleting with cpu := {deleting.cpu with pc := read deleting.cpu 1}}
  C3.run popFull resume (List.replicate 13 .run)

def fields (b : C3.Board) (p : Nat) :=
  [C3.load b p 4, C3.load b (p+4) 4, C3.load b (p+8) 4, C3.load b (p+12) 4]

def drained : Option C3.Board := do
  let after ← throughPop
  guard (after.cpu.pc == 0x4205413a)
  let parser ← atParser after
  guard (C3.load parser (stack+104) 4 == some (newBlock+8) &&
    C3.load parser (stack+108) 4 == some (newBlock+9) &&
    C3.load parser (newBlock+8) 1 == some 49)
  let (out, slot) ← popBoundary parser
  guard (slot == newBlock)
  return out

def snapshot (b : C3.Board) := (b.cpu.pc, fields b (q+8), fields b (q+24))

def oldFields : List (Option Nat) :=
  [some front, some oldBlock, some (oldBlock+504), some node]
def newFields (offset : Nat) : List (Option Nat) :=
  [some (newBlock+offset), some newBlock, some (newBlock+504), some (node+4)]

theorem linkedPushCrossesBlock : throughPush.map snapshot =
    some (0x42055562, oldFields, newFields 0) := by decide +kernel

theorem linkedPopCrossesBlock : throughPop.map snapshot =
    some (0x4205413a, newFields 0, newFields 24) := by decide +kernel

theorem secondPopEmptiesLowerBlock : drained.map snapshot =
    some (0x4205413a, newFields 24, newFields 24) := by decide +kernel

#print axioms linkedPushCrossesBlock
#print axioms linkedPopCrossesBlock
#print axioms secondPopEmptiesLowerBlock
end GatewayEdge
