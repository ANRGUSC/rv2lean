import RV2Lean.C3Segments

namespace GatewayQueueLocal
open Machine.RiscV RV2Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

-- Exact cursor-commit suffix after return from string copying. No constructor claim.
def pushPostCopy : C.Image := ⟨0x4205555c, 0x4205555c,
  [.half 0x1c 0x4c, .half 0xe1 0x07, .half 0x1c 0xcc]⟩

def pop : C.Image := ⟨0x42051e56, 0x42051e56,
  [.half 0x41 0x11, .half 0x22 0xc4, .half 0x2a 0x84, .half 0x1c 0x48,
   .half 0x08 0x45, .half 0x06 0xc6, .half 0xa1 0x17,
   .full (0x63, 0x0b, 0xf5, 0x00), .full (0xef, 0xa0, 0x0c, 0xf0),
   .half 0x1c 0x44, .half 0xe1 0x07, .half 0xb2 0x40, .half 0x1c 0xc4,
   .half 0x22 0x44, .half 0x41 0x01, .half 0x82 0x80]⟩

def dispose : C.Image := ⟨0x4201c568, 0x4201c568,
  [.half 0xaa 0x87, .half 0x08 0x41, .full (0x13, 0x87, 0x87, 0x00),
   .full (0x63, 0x08, 0xe5, 0x00), .half 0x8c 0x47, .half 0x85 0x05,
   .full (0x17, 0x73, 0x11, 0x00), .full (0x67, 0x00, 0x43, 0xe1), .half 0x82 0x80]⟩

def q : Nat := 0x3fc9b638
def front : Nat := 0x3fc83000
def stack : Nat := 0x3fc84010

def initial (pc : Nat) (last : String) : C3.Board :=
  { cpu := {pc, memory := [], regs := fun r => if r = 1 then 0x4205413a else
                                   if r = 2 then stack else if r = 10 || r = 8 then q else 0},
    regions :=
    [⟨⟨q + 8, 4, true⟩, "0030c83f"⟩,
     ⟨⟨q + 16, 4, false⟩, last⟩,
     ⟨⟨q + 24, 4, true⟩, "1830c83f"⟩,
     ⟨⟨front, 4, false⟩, "0830c83f"⟩,
     ⟨⟨stack - 16, 16, true⟩, "00000000000000000000000000000000"⟩] }

def result (b : C3.Board) :=
  (b.cpu.pc, C3.load b (q+8) 4, C3.load b (q+24) 4, b.cpu.events)

theorem pushSuffixAdvancesFinish :
    (C3Segments.run [pushPostCopy] (initial 0x4205555c "6030c83f") (List.replicate 3 .run)).map
      (fun b => (C3.load b (q+8) 4, C3.load b (q+24) 4)) =
      some (some front, some (front + 48)) := by decide +kernel

theorem ssoSameBlockPopAdvancesActualFront :
    (C3Segments.run [pop, dispose] (initial 0x42051e56 "6030c83f") (List.replicate 21 .run)).map
      (fun b => (b.cpu.pc, C3.load b (q+8) 4, C3.load b (q+24) 4)) =
      some (0x4205413a, some (front+24), some (front+24)) := by decide +kernel

theorem blockEdgeDoesNotReuseWitness :
    (C3Segments.run [pop, dispose] (initial 0x42051e56 "1830c83f") (List.replicate 21 .run)).isNone = true := by
  decide +kernel

def readFront : C.Image := ⟨0x420540d6, 0x420540d6,
  [.full (0x37, 0xba, 0xc9, 0x3f), .full (0x93, 0x07, 0x8a, 0x63),
   .half 0x9c 0x47, .half 0x22 0x56, .half 0x80 0x00,
   .half 0x94 0x43, .half 0xd8 0x43, .half 0x32 0xd6,
   .half 0x52 0x56, .half 0x36 0x97]⟩

def beforeRead : C3.Board :=
  let b := initial 0x420540d6 "6030c83f"
  {b with regions := b.regions ++
    [⟨⟨front + 4, 4, false⟩, "03000000"⟩,
     ⟨⟨stack + 40, 16, true⟩, "00000000000000000000000000000000"⟩]}

theorem readerSelectsFrontSlotAndInlineRange :
    (C3Segments.run [readFront] beforeRead (List.replicate 10 .run)).map
       (fun b => (read b.cpu 15, read b.cpu 13, read b.cpu 14)) =
    some (front, front + 8, front + 11) := by decide +kernel

end GatewayQueueLocal
