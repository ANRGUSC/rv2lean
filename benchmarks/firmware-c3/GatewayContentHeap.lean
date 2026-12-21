import GatewayContentCopy
import GatewayJSON

/-!
A full linked heap-string path. The application constructor, _M_create,
the normal memcpy entry, unrolled nine-word transfer, residual words and
byte tail all execute on one board. Only operator new is modeled, at the
observed allocator ABI. No claim of allocation success is made.
-/
namespace GatewayContentHeap
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayQueueScenario GatewayJSON
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def create : C.Image := ⟨0x42036788, 0x42036788,
  [.half 0x1c 0x41, .half 0x41 0x11,
   .half 0x06 0xc6, .full (0x63, 0xd8, 0x07, 0x00),
   .full (0x37, 0x55, 0x16, 0x3c), .full (0x13, 0x05, 0x05, 0xda),
   .full (0xef, 0xd0, 0x8f, 0x57), .full (0x63, 0xf4, 0xf5, 0x02),
   .half 0x86 0x05, .full (0x63, 0xf1, 0xb7, 0x02),
   .full (0x63, 0xc9, 0x05, 0x00), .half 0x0c 0xc1,
   .full (0x13, 0x85, 0x15, 0x00), .half 0xb2 0x40,
   .half 0x41 0x01, .full (0x6f, 0xc0, 0xff, 0x6d),
   .full (0xb7, 0x07, 0x00, 0x80), .half 0xfd 0x17,
   .half 0x1c 0xc1, .full (0xef, 0xd0, 0x0f, 0x49),
   .full (0x13, 0x85, 0x17, 0x00), .full (0xe3, 0x54, 0x05, 0xfe),
   .half 0xd5 0xbf]⟩

def bulk : C.Image := ⟨0x40391eb2, 0x40391eb2,
  [.full (0x03, 0xa8, 0x05, 0x00), .full (0x83, 0xa8, 0x45, 0x00),
   .full (0x03, 0xa3, 0x85, 0x00), .full (0x03, 0xae, 0xc5, 0x00),
   .full (0x83, 0xae, 0x05, 0x01), .full (0x03, 0xaf, 0x45, 0x01),
   .full (0x83, 0xaf, 0x85, 0x01), .full (0x83, 0xa2, 0xc5, 0x01),
   .full (0x83, 0xa3, 0x05, 0x02), .full (0x93, 0x87, 0x47, 0x02),
   .full (0x93, 0x85, 0x45, 0x02), .full (0x23, 0xae, 0x07, 0xfd),
   .full (0x23, 0xa0, 0x17, 0xff), .full (0x23, 0xa2, 0x67, 0xfe),
   .full (0x23, 0xa4, 0xc7, 0xff), .full (0x23, 0xa6, 0xd7, 0xff),
   .full (0x23, 0xa8, 0xe7, 0xff), .full (0x23, 0xaa, 0xf7, 0xff),
   .full (0x23, 0xac, 0x57, 0xfe), .full (0x23, 0xae, 0x77, 0xfe),
   .full (0x33, 0x08, 0xf7, 0x40), .full (0xe3, 0x46, 0x06, 0xfb),
   .half 0x41 0xbf]⟩

def heap : Nat := 0x3fc88000
def record : List Nat := [123, 34, 115, 101, 114, 105, 101, 115, 34, 58, 34, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 49, 50, 34, 125]
private def fixture : C3.Board :=
  let b := queueWith "0032c83f29000000" "7b22736572696573223a226162636465666768696a6b6c6d6e6f707172737475767778797a3132227d" 41
  { b with regions := b.regions ++ [⟨⟨stack-64,16,true⟩,""⟩,⟨⟨heap,42,true⟩,""⟩] }

def request : Option C3.Board := do
  let call := setRegs fixture pushCaller.entry fun r =>
    if r = 2 then stack else if r = 18 then src else 0
  let ctor ← C3.run pushCaller call (List.replicate 8 .run)
  guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 10 == front && read ctor.cpu 11 == src)
  let allocate ← C3.run copyCtor ctor (List.replicate 18 .run)
  guard (allocate.cpu.pc == create.entry)
  C3.run create allocate (List.replicate 12 .run)

def allocatorABI (b : C3.Board) :=
  (b.cpu.pc, read b.cpu 10, read b.cpu 1, read b.cpu 2)

/-- The caller reaches operator new requesting storage for the 41-byte
payload plus its trailing zero. -/
theorem requested : request.map allocatorABI =
    some (0x42133694,42,0x420371f6,stack-48) := by decide +kernel

/-- An allocator return to the real link with a fresh writable buffer. -/
private def resume (b : C3.Board) (buf : Nat) : C3.Board :=
  {b with cpu := {write b.cpu 10 buf with pc := read b.cpu 1}}

private def copied (buf : Nat) (code : List C.Image) : Option C3.Board := do
  let alloc ← request
  guard (allocatorABI alloc == (0x42133694,42,0x420371f6,stack-48))
  let start ← C3.run copyCtor (resume alloc buf) (List.replicate 6 .run)
  guard (start.cpu.pc == copyOne.entry && read start.cpu 10 == buf &&
    read start.cpu 11 == srcBytes && read start.cpu 12 == 41)
  let mem ← C3.run copyOne start (List.replicate 5 .run)
  guard (mem.cpu.pc == copyWords.entry)
  C3Segments.run code mem (List.replicate 46 .run)

private def code := [copyWords,bulk,copyTail]

def observed := (copied heap code).map (fun out =>
  (out.cpu.pc,read out.cpu 8,read out.cpu 9,GatewayPayload.readBytes out heap 41))

theorem exactCopy : observed = some (0x42037204,front,41,some record) := by decide +kernel

private def committed : Option C3.Board := do
  let b ← copied heap code
  guard (b.cpu.pc == 0x42037204)
  let done ← C3.run copyCtor b (List.replicate 10 .run)
  guard (done.cpu.pc == pushPostCopy.entry && read done.cpu 2 == stack)
  C3.run pushPostCopy done (List.replicate 3 .run)

theorem heapAdmission :
    committed.map (fun b => (b.cpu.pc,C3.load b (q+24) 4,C3.load b front 4,
      C3.load b (front+4) 4,C3.load b (front+8) 4,C3.load b (heap+41) 1,
      GatewayPayload.payload b front)) =
    some (0x42055562,some (front+24),some heap,some 41,some 41,some 0,some record) := by rfl

theorem throughReader : (committed >>= atParser >>= fun b => GatewayPayload.reader b stack) =
    some record := by decide +kernel

theorem noBulkNoCopy : (copied heap [copyWords,copyTail]).isNone = true := by decide +kernel

theorem unwritableBuffer : (copied srcBytes code).isNone = true := by decide +kernel

#print axioms throughReader
end GatewayContentHeap
