import TasmotaOpenFailure
import TasmotaOffFrame
import TasmotaHeapImage
import FirmwareBytes

/-!
TS-D with the filesystem mounted throughout and one refused allocation.
TasmotaOpenFailure assumes that `FS::open` returns an empty file. Here the
linked code runs from `TfsSaveFile` through the FS, VFS, stdio and LittleFS
layers to `heap_caps_malloc_default`, and back to SettingsSave. The only
failure input is the allocator's answer to the 659 bytes that
`vfs_littlefs_open` requests.

The table in TasmotaHeapImage holds 47 linked functions. Everything they call
outside that table is a contract, listed at `reply` and `request`. A call with
no contract stops the trace, so no other callee can be hidden.

Not shown here: that a device reaches such a heap, how the allocator chooses
its answer, the contracts themselves, the objects in `objects` (taken from the
linked constructors and mount code by inspection), other tasks and interrupts.
A callback registered for failed allocations would run inside the allocator
contract. The storage and boot contracts are those of TasmotaPersist.
-/
namespace TasmotaPersist.Heap
open RV2Lean Machine.RiscV
open Tasmota (settings sp wordBytes returned)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ## The machine -/

inductive Event where
  | request (size : Nat) (granted : Bool)
  | call (pc : Nat)
  deriving DecidableEq, Repr

/-- The allocator decides from the earlier events, newest first, and the size. -/
abbrev Heap := List Event → Nat → Bool

/-- What `lfs_stat` and `lfs_getattr` report for the old settings file after
the refused open. `untimed` is a file without the modification-time attribute. -/
inductive Lookup where
  | missing | file | untimed
  deriving DecidableEq, Repr

structure World where
  board : C3.Board
  log : List Event := []
  next : Nat

/-- Allocator contract at `heap_caps_malloc_default`, which the linked `malloc`,
`calloc` and `operator new` call. `heap_caps_alloc_failed` and its optional
callback are inside it. A granted block lies in the
fixture's block area. Its contents are not initialized. -/
def request (heap : Heap) (w : World) (n : Nat) : World :=
  let ok := heap w.log n
  { board := returned w.board (if ok then w.next else 0)
    log := .request n ok :: w.log
    next := if ok then w.next + (n+15)/16*16 else w.next }

def text (rd : Nat → Option Byte) : Nat → Nat → Option (List Byte)
  | 0, _ => none
  | n+1, p => do
    let c ← rd p
    if c.val == 0 then return []
    return c :: (← text rd n (p+1))

def word (rd : Nat → Option Byte) (p : Nat) : Option Nat := do
  return (← rd p).val + 256*(← rd (p+1)).val + 65536*(← rd (p+2)).val + 16777216*(← rd (p+3)).val

def le (v : Nat) : List Byte := [C3.tx v, C3.tx (v/256), C3.tx (v/65536), C3.tx (v/16777216)]

/-- Contracts for the other callees: the bytes each one writes and its result.
As elsewhere in these proofs a callee leaves all other registers and RAM alone.
Checked arguments are part of the contract. -/
def reply (look : Lookup) (cpu : State) (rd : Nat → Option Byte) :
    Option (List (Nat × List Byte) × Nat) :=
  let a0 := read cpu 10
  let a1 := read cpu 11
  let a2 := read cpu 12
  let a3 := read cpu 13
  let a4 := read cpu 14
  -- strlen, ROM
  if cpu.pc = 0x40000374 then do return ([], (← text rd 64 a0).length)
  -- memset, ROM
  else if cpu.pc = 0x40000354 then some ([(a0, List.replicate a2 (C3.tx a1))], a0)
  -- snprintf, only with the format "%s%s"
  else if cpu.pc = 0x4214f478 then do
    guard ((← text rd 8 a2) == [0x25,0x73,0x25,0x73] && 0 < a1)
    let all := (← text rd 64 a3) ++ (← text rd 64 a4)
    return ([(a0, all.take (a1-1) ++ [0])], all.length)
  -- free, pthread_mutex_destroy
  else if cpu.pc = 0x4038aaaa ∨ cpu.pc = 0x420cb968 then some ([], 0)
  -- __gnu_cxx::__exchange_and_add
  else if cpu.pc = 0x42144e26 then do
    let old ← word rd a0
    return ([(a0, le (old + a1))], old)
  -- xQueueSemaphoreTake waits forever and records the running task as holder
  else if cpu.pc = 0x4215fa32 then do
    guard (a1 == 0xffffffff)
    return ([(a0+8, le (← word rd 0x3fc9c084))], 1)
  -- xQueueGenericSend releases the mutex
  else if cpu.pc = 0x4215f678 then do
    guard (a1 == 0 && a2 == 0 && a3 == 0)
    return ([(a0+8, le 0)], 1)
  -- lfs_stat, a read-only lookup
  else if cpu.pc = 0x4210d51c then
    if look = .missing then some ([], 0xfffffffe) else some ([(a2, [1]), (a2+4, le 4096)], 0)
  -- lfs_getattr of the modification time, a read-only lookup
  else if cpu.pc = 0x4210d57a then do
    guard (a2 == 0x74 && a4 == 8)
    if look = .untimed then return ([], 0xffffffc3)
    return ([(a3, List.replicate 8 0)], 8)
  -- AddLog(2, "TFS: Save failed"), including any allocation of its own
  else if cpu.pc = 0x42002040 then do
    guard (a0 == 2 && a1 == 0x3c1efac8)
    return ([], 0)
  else none

def cells : Nat → List Byte → List (Nat × Byte)
  | _, [] => []
  | p, x::xs => (p,x) :: cells (p+1) xs

def put (b : C3.Board) (p : Nat) (data : List Byte) : Option C3.Board := do
  guard (b.regions.any fun d => d.region.writable && d.region.base ≤ p &&
    p + data.length ≤ d.region.base + d.region.size)
  return {b with writes := cells p data ++ b.writes}

def putAll : C3.Board → List (Nat × List Byte) → Option C3.Board
  | b, [] => some b
  | b, (p,data)::rest => (put b p data).bind (putAll · rest)

def step (heap : Heap) (look : Lookup) (w : World) : Option World :=
  match window w.board.cpu.pc with
  | some image => (C3.step image w.board .run).map fun b => {w with board := b}
  | none =>
    if w.board.cpu.pc = 0x403818fc then some (request heap w (read w.board.cpu 10))
    -- xQueueCreateMutex allocates one 92-byte queue object
    else if w.board.cpu.pc = 0x4215f4b0 then some (request heap w 92)
    else do
      let (out,v) ← reply look w.board.cpu (C3.byteAt w.board)
      let b ← putAll w.board out
      return {w with board := returned b v, log := .call w.board.cpu.pc :: w.log}

def run (heap : Heap) (look : Lookup) (stop : Nat) : Nat → World → Option World
  | 0, _ => none
  | n+1, w => if w.board.cpu.pc = stop then some w else (step heap look w).bind (run heap look stop n)

/-! ## The mounted filesystem

Objects that exist once LittleFS is mounted, beyond those of TasmotaPersist.
Addresses are fixture choices in free DRAM. The initial contents of the unused
stack and of the allocator's blocks are parameters. -/

def firstBlock : Nat := 0x3fcb7800
def errno : Nat := 0x3fcb7f00

/-- A region given by its address, size and leading bytes. The rest is zero. -/
def segment (writable : Bool) (r : Nat × Nat × List Nat) : DataSegment :=
  ⟨⟨r.1, r.2.1, writable⟩, String.ofList (FirmwareBytes.encode r.2.2)⟩

def words (xs : List Nat) : List Nat := xs.flatMap FirmwareBytes.pack

/-- RAM objects whose contents the linked code reads before writing. -/
def objects : List (Nat × Nat × List Nat) := [
  -- LittleFSImpl: vtable. The next word is set by the linked mount code.
  (0x3fcb2000, 4, words [0x3c1e4170]),
  -- pxCurrentTCBs, s_vfs_count
  (0x3fc9c084, 4, words [errno]), (0x3fc9c170, 4, words [3]),
  -- s_vfs: /dev/console, /dev/null, LittleFS
  (0x3fc97460, 32, words [0x3fcb7440, 0x3fcb7480, 0x3fcb7400]),
  -- esp_littlefs_t: lfs and lock, block size, no open file, four free descriptors, writable
  (0x3fcb7000, 8, words [0x3fcb7100, 0x3fcb7200]), (0x3fcb7038, 4, words [4096]),
  (0x3fcb7074, 13, words [0, 0x3fcb7300, 4]),
  -- its recursive mutex, not held, and the descriptor table
  (0x3fcb7200, 92, []), (0x3fcb7300, 16, []),
  -- vfs_entry_t: flags CONTEXT_PTR and STATIC, driver table, context, index, empty prefix
  (0x3fcb7400, 24, words [10, 0x3fc8d81c, 0x3fcb7000, 2, 0]),
  (0x3fcb7440, 36, words [2, 0, 0, 0, 12] ++ [0x2f,0x64,0x65,0x76,0x2f,0x63,0x6f,0x6e,0x73,0x6f,0x6c,0x65]),
  (0x3fcb7480, 32, words [2, 0, 0, 1, 9] ++ [0x2f,0x64,0x65,0x76,0x2f,0x6e,0x75,0x6c,0x6c])] ++
  drivers.map (fun (p,xs) => (p,xs.length,xs))

def constants : List (Nat × Nat × List Nat) := flash.map (fun (p,xs) => (p,xs.length,xs))

structure Environment where
  heap : Heap
  lookup : Lookup := .file
  /-- Hexadecimal contents of the allocator's blocks, and of unused stack. -/
  blocks : String := ""
  stack : String := ""

def fs (e : Environment) : List DataSegment :=
  objects.map (segment true) ++ constants.map (segment false) ++ [⟨⟨firstBlock, 1024, true⟩, e.blocks⟩, ⟨⟨sp-2048, 1792, true⟩, e.stack⟩, wordBytes errno]

/-- The entry state with those objects, the running task's TLS block, and the
instruction event log cleared. -/
def equip (e : Environment) (b : C3.Board) : World :=
  ⟨{b with regions := b.regions ++ fs e, cpu := {write b.cpu 4 errno with events := []}}, [], firstBlock⟩

/-- `TfsSaveFile("/.settings", settings, 4096)` as called by SettingsSave. -/
def entry (b : C3.Board) : Option C3.Board := do
  let f ← call 0x4203d5ce 0x42002cde b
  let _ ← Tasmota.filesystem f 0x4203d5ce
  return f

/-- The linked file helper from that call to its return in SettingsSave. -/
def fileSave (e : Environment) (b : C3.Board) : Option World :=
  run e.heap e.lookup 0x42002cde 1500 (equip e b)

/-- The rest of SettingsSave, as in TasmotaOpenFailure. NVS set and commit succeed. -/
def finish (b : C3.Board) (old : Option Record) (q : Nat) : Option (Option Record) := do
  let (n,nvs) ← nvsSave b old true
  let log ← call 0x42002040 0x42002d0c n
  guard (read log.cpu 12 == 2 && read log.cpu 13 == 4096)
  let rtc ← call 0x42000428 0x42002d1e (returned log 0)
  let intOn ← call 0x42068390 0x42002d24 (returned rtc 0)
  guard (read intOn.cpu 10 == 0)
  let done ← untilPC 0 24 (returned intOn 0)
  guard (read done.cpu 2 == sp && C3.load done 0x3fc9ba1c 4 == some (crc 2 q))
  return nvs

/-- Boot from the first record with the filesystem mounted, change the policy
from p to q, and run SettingsSave to its call of TfsSaveFile. -/
def beforeFile (first : Media) (p q : Nat) : Option C3.Board := do
  let (ram,src,gen,old) ← boot (← mount true) first true
  guard (src == 2 && gen == 1 && old == p)
  entry (← prepare ram 2 q)

def quiet (b : C3.Board) : C3.Board := {b with cpu := {b.cpu with events := []}}

/-- The second save. The file keeps whatever it held, because no contract in
this model writes flash. -/
def save (e : Environment) (first : Media) (p q : Nat) : Option Media := do
  let w ← fileSave e (← beforeFile first p q)
  let nvs ← finish (quiet w.board) first.nvs q
  return ⟨first.file,nvs⟩

/-! ## A smaller machine for kernel replay

The replay keeps RAM in one number and knows only the bytes that the chain
needs. Reading any other byte stops it. `Sim` transfers one successful replay
to every board that agrees on the known bytes, whatever else its RAM, stack
and fresh blocks contain. -/

/-- Nine-bit digits. A written byte v is stored as 256+v, so 0 means unknown. -/
def digit (m i : Nat) : Nat := (m >>> (9*i)) % 512
def setDigit (m i x : Nat) : Nat := 2^(9*i) * (512 * (m >>> (9*(i+1))) + x) + m % 2^(9*i)

theorem digit_set (m i j x : Nat) (small : x < 512) :
    digit (setDigit m i x) j = if j = i then x else digit m j := by
  have low : m % 2^(9*i) < 2^(9*i) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have bits (k : Nat) : (setDigit m i x).testBit k =
      if k < 9*i then m.testBit k else
      if k < 9*(i+1) then x.testBit (k-9*i) else m.testBit k := by
    unfold setDigit
    rw [Nat.testBit_two_pow_mul_add _ low]
    split
    · rename_i h; rw [Nat.testBit_mod_two_pow]; simp [h]
    · rename_i h
      rw [show (512:Nat) = 2^9 by rfl, Nat.testBit_two_pow_mul_add _ (show x < 2^9 from small)]
      by_cases g : k < 9*(i+1)
      · rw [ite_eq_left (show k - 9*i < 9 by omega), ite_eq_left g]
      · rw [ite_eq_right (show ¬ k - 9*i < 9 by omega), ite_eq_right g, Nat.testBit_shiftRight]
        congr 1; omega
  apply Nat.eq_of_testBit_eq
  intro k
  unfold digit
  rw [show (512:Nat) = 2^9 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, bits]
  by_cases hk : k < 9
  · by_cases e : j = i
    · subst j
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl]
      simp [hk]
    · rw [ite_eq_right e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases l : 9*j + k < 9*i
      · rw [ite_eq_left l]
      · rw [ite_eq_right l, ite_eq_right (by omega)]
  · simp only [hk, decide_false, Bool.false_and]
    split
    · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 9 ≤ k)))).symm
    · rw [Nat.testBit_mod_two_pow]; simp [hk]

/-- The replay's RAM: 4 KiB of driver objects and blocks, and 2 KiB of stack. -/
def slot (p : Nat) : Option Nat :=
  if 0x3fcb7000 ≤ p ∧ p < 0x3fcb8000 then some (p-0x3fcb7000)
  else if 0x3fcc0800 ≤ p ∧ p < 0x3fcc1000 then some (p-0x3fcc0800+4096) else none

theorem slot_inj {p q i : Nat} (a : slot p = some i) (b : slot q = some i) : p = q := by
  unfold slot at a b
  split at a <;> split at b <;> (try split at a) <;> (try split at b) <;> simp at a b <;> omega

/-- Evaluate a number before using it. The kernel then substitutes a literal. -/
def eager {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem eager_eq {α : Type} (n : Nat) (f : Nat → α) : eager n f = f n := by cases n <;> rfl

/-- Everything the replay knows at the start. The last four entries are bytes
of the entry state: the mounted flag, two pointers to the file system and the
mount point, which the linked mount code stored. -/
def held : List (Nat × Nat × List Nat) := [
  (0x3fc9ba18, 1, [3]), (0x3fc9ba2c, 4, words [0x3fc8fbf4]),
  (0x3fc8fbf4, 4, words [0x3fcb2000]), (0x3fcb2004, 4, words [0x3c1e79c0])]
def known : List (Nat × Nat × List Nat) := objects ++ constants ++ held

def remember (p : Nat) : List (Nat × Nat × List Nat) → Option Byte
  | [] => none
  | (b,n,xs)::rest => if b ≤ p && p < b+n then some (C3.tx (xs[p-b]?.getD 0)) else remember p rest

/-- Where the replay may store: unused stack, the allocator's blocks, errno, the
driver object, its mutex and its descriptor table. -/
def writable : List Region := [
  ⟨sp-2048, 1792, true⟩, ⟨sp-256, 224, true⟩, ⟨firstBlock, 1024, true⟩, ⟨errno, 4, true⟩,
  ⟨0x3fcb7074, 13, true⟩, ⟨0x3fcb7200, 92, true⟩, ⟨0x3fcb7300, 16, true⟩]

def holds (r : Region) (p n : Nat) : Bool := r.base ≤ p && p+n ≤ r.base+r.size

def span (p n : Nat) : Bool := writable.any (holds · p n)
def readable (p n : Nat) : Bool := span p n || known.any (fun r => holds ⟨r.1,r.2.1,false⟩ p n)

def peek (m : Nat) (p : Nat) : Option Byte :=
  match slot p with
  | some i => let x := digit m i
    if x < 256 then remember p known else some (C3.tx x)
  | none => remember p known

def poke (m : Nat) : List (Nat × Byte) → Nat
  | [] => m
  | (p,v)::rest => match slot p with
    | some i => setDigit (poke m rest) i (256 + v.val)
    | none => poke m rest

structure Fast where
  cpu : State
  mem : Nat := 0
  log : List Event := []
  next : Nat

def fload (m : Nat) (p n : Nat) : Option Nat := do
  guard (p % n == 0 && readable p n)
  let bytes ← (List.range n).mapM (fun i => (peek m (p+i)).map (fun x => x.val * 256^i))
  return bytes.sum

def fstore (m : Nat) (p n v : Nat) : Option Nat := do
  guard (p % n == 0 && span p n)
  return poke m ((List.range n).map fun i => (p+i,C3.tx (v / 256^i)))

def fread (f : Fast) (width : Nat) (d a : Reg) (imm : Int) (n : Nat) (extend : Nat → Nat) : Option Fast := do
  let p := addr f.cpu a imm
  let v ← fload f.mem p n
  let cpu := C.fall width (write f.cpu d (extend v))
  return {f with cpu := {cpu with events := cpu.events ++ [.load p n]}}

def fwrite (f : Fast) (width : Nat) (a x : Reg) (imm : Int) (n : Nat) : Option Fast := do
  let p := addr f.cpu a imm
  let v := read f.cpu x
  let m ← fstore f.mem p n v
  let cpu := C.fall width f.cpu
  return {f with mem := m, cpu := {cpu with events := cpu.events ++ [.store p n v]}}

def fexecute (f : Fast) (width : Nat) (i : Instr) : Option Fast :=
  match i with
  | .lb d a x => fread f width d a x 1 (fun z => unsigned (sext 8 z))
  | .lbu d a x => fread f width d a x 1 id
  | .lh d a x => fread f width d a x 2 (fun z => unsigned (sext 16 z))
  | .lhu d a x => fread f width d a x 2 id
  | .lw d a x => fread f width d a x 4 id
  | .sw a d x => fwrite f width a d x 4
  | .sh a d x => fwrite f width a d x 2
  | .sb a d x => fwrite f width a d x 1
  | _ => (C.execute width i f.cpu).map fun cpu => {f with cpu := cpu}

def fput : Nat → List (Nat × List Byte) → Option Nat
  | m, [] => some m
  | m, (p,data)::rest => if span p data.length then fput (poke m (cells p data)) rest else none

/-- Allocation sizes up to 136 bytes succeed. The answer to 659 bytes is a
parameter. No other size is requested. -/
def frequest (big : Bool) (f : Fast) (n : Nat) : Option Fast :=
  if n ≤ 136 ∨ n = 659 then
    let ok := n ≤ 136 || big
    some { f with
      cpu := {write f.cpu 10 (if ok then f.next else 0) with pc := read f.cpu 1}
      log := .request n ok :: f.log
      next := if ok then f.next + (n+15)/16*16 else f.next }
  else none

/-- The instruction at a linked address, or `none` at a contract. -/
def decoded (pc : Nat) : Option (Option (Nat × Instr)) :=
  (window pc).map fun image => do
    guard (image.base ≤ pc && pc < modulus && pc%2 == 0)
    C3.fetch image.text (pc-image.base)

def fstep (big : Bool) (look : Lookup) (f : Fast) : Option Fast :=
  match eager f.cpu.pc decoded with
  | some i => do
    guard (!f.cpu.halted && f.cpu.trap.isNone)
    let (width,i) ← i
    fexecute f width i
  | none =>
    if f.cpu.pc = 0x403818fc then frequest big f (read f.cpu 10)
    else if f.cpu.pc = 0x4215f4b0 then frequest big f 92
    else do
      let (out,v) ← reply look f.cpu (peek f.mem)
      let m ← fput f.mem out
      return {f with mem := m, cpu := {write f.cpu 10 v with pc := read f.cpu 1}, log := .call f.cpu.pc :: f.log}

/-- Registers as one number, rebuilt only if all are 32-bit words. -/
def packed (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => packed s n + s.regs ⟨n%32, by omega⟩ * 2^(32*n)

def unpacked (n : Nat) (r : Reg) : Nat := (n >>> (32*r.val)) % 4294967296

def settle (f : Fast) : Option Fast :=
  eager (packed f.cpu 32) fun n => eager f.mem fun m => eager f.next fun next =>
    if (List.range 32).all (fun i => unpacked n ⟨i%32, by omega⟩ == f.cpu.regs ⟨i%32, by omega⟩) then
      some {f with mem := m, next := next, cpu := {f.cpu with regs := unpacked n}}
    else none

theorem settle_eq {f g : Fast} (h : settle f = some g) : g = f := by
  simp only [settle, eager_eq] at h
  split at h
  · rename_i ok
    cases h
    have regs : unpacked (packed f.cpu 32) = f.cpu.regs := by
      funext r
      have := List.all_eq_true.mp ok r.val (List.mem_range.mpr r.isLt)
      simpa [Nat.mod_eq_of_lt r.isLt] using eq_of_beq this
    rw [regs]
  · contradiction

def frun (big : Bool) (look : Lookup) (stop : Nat) : Nat → Fast → Option Fast
  | 0, _ => none
  | n+1, f => if f.cpu.pc = stop then some f else
    if n % 64 = 0 then ((fstep big look f).bind settle).bind (frun big look stop n)
    else (fstep big look f).bind (frun big look stop n)

def touchable (p : Nat) : Bool := writable.any (holds · p 1)

private theorem windows : writable.all (fun r =>
    (0x3fcb7000 ≤ r.base && r.base+r.size ≤ 0x3fcb8000 || 0x3fcc0800 ≤ r.base && r.base+r.size ≤ 0x3fcc1000) &&
    r.base+r.size ≤ sp-32 && r.writable) = true := by decide

theorem touchable_bounds {p : Nat} (h : touchable p = true) :
    (0x3fcb7000 ≤ p ∧ p < 0x3fcb8000 ∨ 0x3fcc0800 ≤ p ∧ p < 0x3fcc1000) ∧ p < sp-32 := by
  obtain ⟨r,hr,hp⟩ := List.any_eq_true.mp h
  have := List.all_eq_true.mp windows r hr
  simp only [holds, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp this
  omega

theorem touchable_slot {p : Nat} (h : touchable p = true) : ∃ i, slot p = some i := by
  have := (touchable_bounds h).1
  unfold slot
  split
  · exact ⟨_,rfl⟩
  · rw [ite_eq_left (by omega)]; exact ⟨_,rfl⟩

theorem touchable_outside {p : Nat} (h : touchable p = true) : inside p = false := by
  have := (touchable_bounds h).1
  cases e : inside p with
  | false => rfl
  | true =>
    simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at e
    have : settings = 0x3fcb0000 := rfl
    omega

theorem span_touchable {p n i : Nat} (h : span p n = true) (hi : i < n) : touchable (p+i) = true := by
  obtain ⟨r,hr,hp⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨r,hr,?_⟩
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  omega

theorem peek_poke {m : Nat} {ws : List (Nat × Byte)} {p : Nat} {v : Byte}
    (keys : ∀ e ∈ ws, touchable e.1 = true) (h : peek (poke m ws) p = some v) :
    (ws.lookup p).orElse (fun _ => peek m p) = some v := by
  induction ws with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨q,x⟩ := e
    obtain ⟨i,hi⟩ := touchable_slot (keys (q,x) (List.mem_cons_self ..))
    have ih := ih (fun e he => keys e (List.mem_cons_of_mem _ he))
    simp only [poke, hi] at h
    by_cases same : p = q
    · subst p
      simp only [peek, hi, digit_set _ _ _ _ (show 256 + x.val < 512 by omega), ite_true] at h
      rw [ite_eq_right (by omega)] at h
      cases Option.some.inj h
      simp only [List.lookup_cons_self, Option.orElse_some, Option.some.injEq]
      apply Fin.ext
      simp only [C3.tx]
      omega
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      apply ih
      unfold peek at h ⊢
      cases hp : slot p with
      | none => rw [hp] at h; exact h
      | some j =>
        have ne : j ≠ i := fun e => same (slot_inj hp (e ▸ hi))
        simpa only [hp, digit_set _ _ _ _ (show 256 + x.val < 512 by omega), ite_eq_right ne] using h

/-- Every range the replay may load or store lies in one region of the board. -/
def covers (hs : List Region) : Bool :=
  writable.all (fun r => hs.any fun h =>
    h.base ≤ r.base && r.base+r.size ≤ h.base+h.size && h.base+h.size ≤ modulus && h.writable) &&
  known.all (fun r => hs.any fun h =>
    h.base ≤ r.1 && r.1+r.2.1 ≤ h.base+h.size && h.base+h.size ≤ modulus)

structure Agrees (R : List DataSegment) (W : List (Nat × Byte)) (io : List C3.Effect)
    (m : Nat) (b : C3.Board) : Prop where
  regions : b.regions = R
  io : b.io = io
  bytes : ∀ p v, peek m p = some v → C3.byteAt b p = some v
  writes : ∃ new, b.writes = new ++ W ∧ ∀ e ∈ new, touchable e.1 = true

variable {R : List DataSegment} {W : List (Nat × Byte)} {io : List C3.Effect}

theorem Agrees.cpu {m b} (h : Agrees R W io m b) (s : State) : Agrees R W io m {b with cpu := s} :=
  ⟨h.regions,h.io,h.bytes,h.writes⟩

theorem Agrees.push {m b} (h : Agrees R W io m b) {ws} (keys : ∀ e ∈ ws, touchable e.1 = true) :
    Agrees R W io (poke m ws) {b with writes := ws ++ b.writes} := by
  refine ⟨h.regions,h.io,?_,?_⟩
  · intro p v hp
    have := peek_poke keys hp
    simp only [C3.byteAt, List.lookup_append]
    cases hw : ws.lookup p with
    | some x => rw [hw] at this; exact this
    | none => rw [hw] at this; exact h.bytes p v this
  · obtain ⟨new,e,ok⟩ := h.writes
    refine ⟨ws ++ new, by simp [e], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact keys x hx
    · exact ok x hx

private theorem mapM_success {α β : Type} {f g : α → Option β}
    (h : ∀ a v, f a = some v → g a = some v) (xs : List α)
    (vs : List β) (he : xs.mapM f = some vs) : xs.mapM g = some vs := by
  induction xs generalizing vs with
  | nil => exact he
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨v,ha,rest,hv,out⟩ := he
    exact ⟨v,h _ _ ha,rest,ih _ hv,out⟩

theorem guarded {c : Bool} {u : Unit} (h : (guard c : Option Unit) = some u) : c = true := by
  cases c <;> simp_all [guard]

theorem covered_span (ok : covers (R.map (·.region)) = true) {p n} (h : span p n = true) :
    (R.any fun d => d.region.base ≤ p && p+n ≤ d.region.base+d.region.size &&
      d.region.base+d.region.size ≤ modulus && d.region.writable) = true := by
  obtain ⟨r,hr,hp⟩ := List.any_eq_true.mp h
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 r hr
  obtain ⟨d,hd,hc⟩ := List.any_eq_true.mp this
  obtain ⟨d,hm,rfl⟩ := List.mem_map.mp hd
  refine List.any_eq_true.mpr ⟨d,hm,?_⟩
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at hp hc ⊢
  exact ⟨by omega, hc.2⟩

theorem covered_read (ok : covers (R.map (·.region)) = true) {p n} (h : readable p n = true) :
    (R.any fun d => d.region.base ≤ p && p+n ≤ d.region.base+d.region.size &&
      d.region.base+d.region.size ≤ modulus) = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨d,hd,hc⟩ := List.any_eq_true.mp (covered_span ok h)
    exact List.any_eq_true.mpr ⟨d,hd,(Bool.and_eq_true_iff.mp hc).1⟩
  · obtain ⟨r,hr,hp⟩ := List.any_eq_true.mp h
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r hr
    obtain ⟨d,hd,hc⟩ := List.any_eq_true.mp this
    obtain ⟨d,hm,rfl⟩ := List.mem_map.mp hd
    refine List.any_eq_true.mpr ⟨d,hm,?_⟩
    simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at hp hc ⊢
    omega

theorem Agrees.load {m b} (h : Agrees R W io m b) (ok : covers (R.map (·.region)) = true) {p n v}
    (hl : fload m p n = some v) : C3.load b p n = some v := by
  simp only [fload, C3.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl ⊢
  obtain ⟨_,g,xs,hx,out⟩ := hl
  obtain ⟨al,rd⟩ := Bool.and_eq_true_iff.mp (guarded g)
  refine ⟨(),?_,xs,?_,out⟩
  · have : C3.mapped b p n false = true := by
      have := covered_read ok rd
      simp only [C3.mapped, al, h.regions, Bool.not_false, Bool.true_or, Bool.and_true, Bool.true_and]
      exact this
    simp [this, guard]
  · refine mapM_success ?_ _ _ hx
    intro i x hi
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hi
    rw [h.bytes _ _ hy]
    rfl

theorem Agrees.store {m m' b} (h : Agrees R W io m b) (ok : covers (R.map (·.region)) = true) {p n v}
    (hs : fstore m p n v = some m') :
    ∃ u, C3.store b p n v = some u ∧ u.cpu = b.cpu ∧ Agrees R W io m' u := by
  simp only [fstore, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_,g,out⟩ := hs
  cases Option.some.inj out
  obtain ⟨al,sp⟩ := Bool.and_eq_true_iff.mp (guarded g)
  have here : C3.mapped b p n true = true := by
    have := covered_span ok sp
    simp only [C3.mapped, al, h.regions, Bool.not_true, Bool.false_or, Bool.true_and]
    exact this
  have ram : ¬ (p == 0x60000000 && n == 4) = true := by
    intro e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    have := touchable_bounds (span_touchable (i := 0) sp (by omega))
    omega
  refine ⟨_,?_,?_,h.push (ws := (List.range n).map fun i => (p+i,C3.tx (v / 256^i))) ?_⟩
  · simp only [C3.store, ite_eq_right ram, here, guard, ite_true, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some]
  · rfl
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact span_touchable sp (List.mem_range.mp hi)

/-- The replay state stands for this board. -/
structure Sim (R : List DataSegment) (W : List (Nat × Byte)) (io : List C3.Effect)
    (f : Fast) (w : World) : Prop where
  cpu : w.board.cpu = f.cpu
  log : w.log = f.log
  next : w.next = f.next
  mem : Agrees R W io f.mem w.board

private theorem read_sim {f g w} (h : Sim R W io f w) (ok : covers (R.map (·.region)) = true) {k d a x n z}
    (hs : fread f k d a x n z = some g) :
    ∃ u, C3.readMem w.board k d a x n z = some u ∧ Sim R W io g {w with board := u} := by
  simp only [fread, C3.readMem, Option.bind_eq_bind, Option.bind_eq_some_iff, h.cpu] at hs ⊢
  obtain ⟨v,hv,out⟩ := hs
  cases Option.some.inj out
  exact ⟨_,⟨v,h.mem.load ok hv,rfl⟩,rfl,h.log,h.next,h.mem.cpu _⟩

private theorem write_sim {f g w} (h : Sim R W io f w) (ok : covers (R.map (·.region)) = true) {k a d x n}
    (hs : fwrite f k a d x n = some g) :
    ∃ u, C3.writeMem w.board k a d x n = some u ∧ Sim R W io g {w with board := u} := by
  simp only [fwrite, C3.writeMem, Option.bind_eq_bind, Option.bind_eq_some_iff, h.cpu] at hs ⊢
  obtain ⟨v,hv,out⟩ := hs
  cases Option.some.inj out
  obtain ⟨u,hu,hc,ha⟩ := h.mem.store ok hv
  refine ⟨_,⟨u,hu,rfl⟩,?_,h.log,h.next,ha.cpu _⟩
  simp only [hc, h.cpu]

private theorem regs_sim {f g w} (h : Sim R W io f w) {k i}
    (hs : (C.execute k i f.cpu).map (fun s => {f with cpu := s}) = some g) :
    ∃ u, (C.execute k i w.board.cpu).map (fun s => {w.board with cpu := s}) = some u ∧
      Sim R W io g {w with board := u} := by
  obtain ⟨s,he,rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨{w.board with cpu := s}, by rw [h.cpu,he]; rfl, rfl, h.log, h.next, h.mem.cpu _⟩

theorem execute_sim {f g w} (h : Sim R W io f w) (ok : covers (R.map (·.region)) = true) {k i}
    (hs : fexecute f k i = some g) :
    ∃ u, C3.execute w.board k i = some u ∧ Sim R W io g {w with board := u} := by
  cases i <;> simp only [fexecute, C3.execute] at hs ⊢
  case lb => exact read_sim h ok hs
  case lbu => exact read_sim h ok hs
  case lh => exact read_sim h ok hs
  case lhu => exact read_sim h ok hs
  case lw => exact read_sim h ok hs
  case sb => exact write_sim h ok hs
  case sh => exact write_sim h ok hs
  case sw => exact write_sim h ok hs
  all_goals exact regs_sim h hs

/-! Contracts read bytes through a partial view, so they see the same values. -/

theorem text_mono {f g : Nat → Option Byte} (h : ∀ p v, f p = some v → g p = some v) {n p xs}
    (ht : text f n p = some xs) : text g n p = some xs := by
  induction n generalizing p xs with
  | zero => contradiction
  | succ n ih =>
    simp only [text, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht ⊢
    obtain ⟨c,hc,ht⟩ := ht
    refine ⟨c,h _ _ hc,?_⟩
    split <;> rename_i z
    · rw [ite_eq_left z] at ht; exact ht
    · rw [ite_eq_right z] at ht
      simp only [Option.bind_eq_some_iff] at ht ⊢
      obtain ⟨r,hr,ht⟩ := ht
      exact ⟨r,ih hr,ht⟩

theorem word_mono {f g : Nat → Option Byte} (h : ∀ p v, f p = some v → g p = some v) {p v}
    (hw : word f p = some v) : word g p = some v := by
  simp only [word, Option.bind_eq_bind, Option.bind_eq_some_iff] at hw ⊢
  obtain ⟨a,ha,b,hb,c,hc,d,hd,out⟩ := hw
  exact ⟨a,h _ _ ha,b,h _ _ hb,c,h _ _ hc,d,h _ _ hd,out⟩

theorem reply_mono {look cpu} {f g : Nat → Option Byte} (h : ∀ p v, f p = some v → g p = some v) {out}
    (hr : reply look cpu f = some out) : reply look cpu g = some out := by
  unfold reply at hr ⊢
  dsimp only at hr ⊢
  by_cases c : cpu.pc = 0x40000374
  · rw [ite_eq_left c] at hr ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨x,hx,hr⟩ := hr
    exact ⟨x,text_mono h hx,hr⟩
  rw [ite_eq_right c] at hr ⊢; clear c
  by_cases c : cpu.pc = 0x40000354
  · rw [ite_eq_left c] at hr ⊢; exact hr
  rw [ite_eq_right c] at hr ⊢; clear c
  by_cases c : cpu.pc = 0x4214f478
  · rw [ite_eq_left c] at hr ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨x,hx,g,hg,y,hy,z,hz,hr⟩ := hr
    exact ⟨x,text_mono h hx,g,hg,y,text_mono h hy,z,text_mono h hz,hr⟩
  rw [ite_eq_right c] at hr ⊢; clear c
  by_cases c : cpu.pc = 0x4038aaaa ∨ cpu.pc = 0x420cb968
  · rw [ite_eq_left c] at hr ⊢; exact hr
  rw [ite_eq_right c] at hr ⊢; clear c
  by_cases c : cpu.pc = 0x42144e26
  · rw [ite_eq_left c] at hr ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨x,hx,hr⟩ := hr
    exact ⟨x,word_mono h hx,hr⟩
  rw [ite_eq_right c] at hr ⊢; clear c
  by_cases c : cpu.pc = 0x4215fa32
  · rw [ite_eq_left c] at hr ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨g,hg,x,hx,hr⟩ := hr
    exact ⟨g,hg,x,word_mono h hx,hr⟩
  rw [ite_eq_right c] at hr ⊢
  exact hr

/-- The allocator of the board gives the answers used in the replay. -/
structure Answers (heap : Heap) (big : Bool) : Prop where
  small : ∀ log n, n ≤ 136 → heap log n = true
  large : ∀ log, heap log 659 = big

theorem request_sim {heap big f g w n} (h : Sim R W io f w) (a : Answers heap big)
    (hs : frequest big f n = some g) : Sim R W io g (request heap w n) := by
  unfold frequest at hs
  split at hs
  · rename_i size
    cases Option.some.inj hs
    have ok : heap w.log n = (decide (n ≤ 136) || big) := by
      rcases size with size | size
      · simp [a.small _ _ size, size]
      · subst n; simp [a.large]
    rw [h.log] at ok
    simp only [request, h.next, h.log, ok, returned, h.cpu]
    exact ⟨rfl,rfl,rfl,h.mem.cpu _⟩
  · contradiction

theorem cells_keys {p data} : ∀ e ∈ cells p data, ∃ i, i < data.length ∧ e.1 = p+i := by
  induction data generalizing p with
  | nil => simp [cells]
  | cons x xs ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨0,by simp,rfl⟩
    · obtain ⟨i,hi,eq⟩ := ih e he
      exact ⟨i+1,by simpa using hi,by omega⟩

theorem put_sim {m m' b out} (h : Agrees R W io m b) (ok : covers (R.map (·.region)) = true)
    (hs : fput m out = some m') : ∃ u, putAll b out = some u ∧ u.cpu = b.cpu ∧ Agrees R W io m' u := by
  induction out generalizing m b with
  | nil => cases Option.some.inj hs; exact ⟨b,rfl,rfl,h⟩
  | cons e rest ih =>
    obtain ⟨p,data⟩ := e
    unfold fput at hs
    split at hs
    · rename_i sp
      have here := h.push (ws := cells p data) (by
        intro e he
        obtain ⟨i,hi,eq⟩ := cells_keys e he
        rw [eq]; exact span_touchable sp hi)
      obtain ⟨u,hu,hc,ha⟩ := ih here hs
      refine ⟨u,?_,hc,ha⟩
      have fits : (b.regions.any fun d => d.region.writable && d.region.base ≤ p &&
          p + data.length ≤ d.region.base + d.region.size) = true := by
        rw [h.regions]
        obtain ⟨d,hd,hc⟩ := List.any_eq_true.mp (covered_span ok sp)
        refine List.any_eq_true.mpr ⟨d,hd,?_⟩
        simp only [Bool.and_eq_true] at hc ⊢
        exact ⟨⟨hc.2,hc.1.1.1⟩,hc.1.1.2⟩
      simp only [putAll, put, fits, guard, ite_true, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      exact hu
    · contradiction

theorem step_sim {heap big look f g w} (h : Sim R W io f w) (ok : covers (R.map (·.region)) = true)
    (a : Answers heap big) (hs : fstep big look f = some g) :
    ∃ u, step heap look w = some u ∧ Sim R W io g u := by
  unfold fstep at hs
  unfold step
  rw [eager_eq] at hs
  rw [h.cpu]
  cases hw : window f.cpu.pc with
  | some image =>
    simp only [decoded, hw, Option.map_some, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs ⊢
    obtain ⟨u,live,⟨k,i⟩,⟨v,place,hf⟩,hx⟩ := hs
    obtain ⟨b,hb,hg⟩ := execute_sim h ok hx
    refine ⟨{w with board := b},?_,hg⟩
    simp only [C3.step, h.cpu, live, place, hf, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  | none =>
    simp only [decoded, hw, Option.map_none] at hs ⊢
    split at hs <;> rename_i c1
    · rw [ite_eq_left c1]
      exact ⟨_,rfl,request_sim h a hs⟩
    · rw [ite_eq_right c1]
      split at hs <;> rename_i c2
      · rw [ite_eq_left c2]
        exact ⟨_,rfl,request_sim h a hs⟩
      · rw [ite_eq_right c2]
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs ⊢
        obtain ⟨⟨out,v⟩,hr,m,hm,hs⟩ := hs
        cases Option.some.inj hs
        obtain ⟨b,hb,hc,ha⟩ := put_sim h.mem ok hm
        refine ⟨_,⟨(out,v),reply_mono h.mem.bytes hr,b,hb,rfl⟩,?_,?_,h.next,ha.cpu _⟩
        · simp only [returned, hc, h.cpu]
        · simp only [h.log]

theorem run_sim {heap big look stop n f g w} (h : Sim R W io f w)
    (ok : covers (R.map (·.region)) = true) (a : Answers heap big)
    (hs : frun big look stop n f = some g) :
    ∃ u, run heap look stop n w = some u ∧ Sim R W io g u := by
  induction n generalizing f w with
  | zero => contradiction
  | succ n ih =>
    unfold frun at hs
    unfold run
    rw [h.cpu]
    split <;> rename_i c
    · rw [ite_eq_left c] at hs
      cases Option.some.inj hs
      exact ⟨_,rfl,h⟩
    · rw [ite_eq_right c] at hs
      have next : ∃ k, fstep big look f = some k ∧ frun big look stop n k = some g := by
        split at hs
        · obtain ⟨k,hk,hr⟩ := Option.bind_eq_some_iff.mp hs
          obtain ⟨k',hk',hn⟩ := Option.bind_eq_some_iff.mp hk
          rw [settle_eq hn] at hr
          exact ⟨k',hk',hr⟩
        · obtain ⟨k,hk,hr⟩ := Option.bind_eq_some_iff.mp hs
          exact ⟨k,hk,hr⟩
      obtain ⟨k,hk,hr⟩ := next
      obtain ⟨u,hu,hk⟩ := step_sim h ok a hk
      obtain ⟨v,hv,hg⟩ := ih hk hr
      exact ⟨v,by rw [hu]; exact hv,hg⟩

/-! ## The replayed open -/

def state (rs : List Nat) (pc : Nat) : State :=
  {pc := pc, memory := [], regs := fun r => rs[r.val]?.getD 0}

/-- Registers when SettingsSave calls TfsSaveFile. Every policy pair gives the same ones. -/
def callRegisters : List Nat :=
  [0, 0x42002cde, 0x3fcc0fe0, 0, errno, 0x42002bba, 0xffffffe0, 0, settings, 0x1000, 0x3c1e77ac, settings,
   0x1000, 3, 0, 0x3fc9c000, 0, 0, 0x3fc9c000, 0x3fc9c000, 0x3fc8d000, 0, 0, 0x3c1e8000, settings, 0,
   0xffffffff, 0, 0, 0, 0, 0]

/-- Registers on return. a0 = 0 reports the failure. ra, sp, gp, tp and s0–s11
are those of the call. -/
def returnRegisters (look : Lookup) : List Nat :=
  [0, 0x42002cde, 0x3fcc0fe0, 0, errno, 0x420bce9c, 0x4038762e, 0, settings, 0x1000, 0, 136, 0, 0,
   if look = .missing then 0xfffffffe else 1, 0x3c17ede4, 8, 0, 0x3fc9c000, 0x3fc9c000, 0x3fc8d000, 0, 0,
   0x3c1e8000, settings, 0, 0xffffffff, 0, 0, 0, 0, 0]

def same (s : State) (rs : List Nat) (pc : Nat) : Bool :=
  s.pc == pc && !s.halted && s.trap == none && s.memory.isEmpty &&
    (List.range 32).all fun i => s.regs ⟨i%32, by omega⟩ == rs[i]?.getD 0

theorem same_eq {s rs pc} (h : same s rs pc = true) : {s with events := []} = state rs pc := by
  simp only [same, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hp,hh⟩,ht⟩,hm⟩,hr⟩ := h
  have regs : s.regs = fun r => rs[r.val]?.getD 0 := by
    funext r
    have := List.all_eq_true.mp hr r.val (List.mem_range.mpr r.isLt)
    simpa [Nat.mod_eq_of_lt r.isLt] using eq_of_beq this
  cases s
  simp_all [state]

/-- Everything outside the linked code from the call of TfsSaveFile to its
return, oldest first. -/
def refusal (look : Lookup) : List Event := [
  -- VFSImpl::open builds "" ++ "/.settings"
  .call 0x40000374, .call 0x40000374, .request 11 true, .call 0x4214f478, .call 0x4038aaaa,
  -- shared VFSFileImpl, its control block's mutex
  .request 136 true, .request 8 true, .request 92 true,
  -- VFSFileImpl builds the path again and copies the name
  .call 0x40000374, .call 0x40000374, .request 11 true, .call 0x4214f478, .call 0x40000374, .request 11 true,
  -- open: VFS lookup, driver-relative path, LittleFS driver
  .call 0x40000374, .call 0x40000374, .call 0x40000374, .call 0x4215fa32,
  -- vfs_littlefs_open: calloc(1, strlen("/.settings") + 0x289)
  .request 659 false,
  .call 0x4215f678,
  -- VFSFileImpl calls stat although fopen returned null
  .call 0x40000374, .call 0x40000374, .call 0x40000354, .call 0x4215fa32, .call 0x4210d51c] ++
  (if look = .missing then [] else [.call 0x4210d57a]) ++ [
  .call 0x4215f678, .call 0x4038aaaa,
  -- the File result is copied and tested, the failure is logged, File is destroyed
  .call 0x42144e26, .call 0x42144e26, .call 0x42002040, .call 0x42144e26, .call 0x4038aaaa, .call 0x42144e26,
  .call 0x420cb968, .call 0x4038aaaa]

def first : Fast := {cpu := state callRegisters 0x4203d5ce, next := firstBlock}

def replay (look : Lookup) : Bool :=
  match frun false look 0x42002cde 1500 first with
  | some f => f.log == (refusal look).reverse && same f.cpu (returnRegisters look) 0x42002cde
  | none => false

private theorem replayMissing : replay .missing = true := by decide +kernel
private theorem replayFile : replay .file = true := by decide +kernel
private theorem replayUntimed : replay .untimed = true := by decide +kernel

theorem replayed (look : Lookup) : ∃ f, frun false look 0x42002cde 1500 first = some f ∧
    f.log = (refusal look).reverse ∧ {f.cpu with events := []} = state (returnRegisters look) 0x42002cde := by
  have h : replay look = true := by
    cases look
    · exact replayMissing
    · exact replayFile
    · exact replayUntimed
  unfold replay at h
  generalize frun false look 0x42002cde 1500 first = r at h ⊢
  cases r with
  | none => contradiction
  | some f =>
    obtain ⟨hl,hs⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨f,rfl,eq_of_beq hl,same_eq hs⟩

/-! ## Boards that the replay stands for -/

def headers : List Region := startup.regions.map (·.region)
def added : List Region := (objects.map (segment true) ++ constants.map (segment false)).map (·.region) ++
  [⟨firstBlock, 1024, true⟩, ⟨sp-2048, 1792, true⟩, ⟨errno, 4, true⟩]

theorem fs_headers (e : Environment) : (fs e).map (·.region) = added := by
  simp only [fs, added, List.map_append]; rfl

def apart (r s : Region) : Bool := r.base+r.size ≤ s.base || s.base+s.size ≤ r.base

def ready (b : C3.Board) : Bool :=
  same (write b.cpu 4 errno) callRegisters 0x4203d5ce &&
  b.regions.map (·.region) == headers &&
  held.all (fun r => (List.range r.2.1).all fun i => C3.byteAt b (r.1+i) == some (C3.tx (r.2.2[i]?.getD 0))) &&
  b.writes.all (fun e => added.all fun r => !holds r e.1 1)

private theorem disjoint : headers.all (fun r => added.all (apart r)) = true := by decide +kernel
private theorem separate : added.Pairwise (fun r s => apart r s = true) := by decide +kernel
private theorem covered : covers (headers ++ added) = true := by decide +kernel
private theorem small : known.all (fun r => r.2.2.length ≤ r.2.1 && r.2.2.all (· < 256)) = true := by decide +kernel

theorem at_range {d : DataSegment} {p v} (h : d.atAddress p = some v) : holds d.region p 1 = true := by
  simp only [DataSegment.atAddress, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,g,_⟩ := h
  have := guarded g
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  omega

theorem at_none {d : DataSegment} {p} (h : holds d.region p 1 = false) : d.atAddress p = none := by
  cases e : d.atAddress p with
  | none => rfl
  | some v => rw [at_range e] at h; contradiction

theorem segment_byte {w b n xs p} (_len : xs.length ≤ n) (bytes : ∀ x ∈ xs, x < 256)
    (here : b ≤ p ∧ p < b+n) :
    (segment w (b,n,xs)).atAddress p = some (C3.tx (xs[p-b]?.getD 0)) := by
  obtain ⟨i,rfl⟩ : ∃ i, p = b+i := ⟨p-b, by omega⟩
  rw [Nat.add_sub_cancel_left]
  by_cases hi : i < xs.length
  · have := FirmwareBytes.atIndex b xs i xs[i] (List.getElem?_eq_getElem hi) (bytes _ (List.getElem_mem hi))
    rw [List.getElem?_eq_getElem hi, Option.getD_some, ← this]
    simp [segment, FirmwareBytes.segment, DataSegment.atAddress, guard, hi, here.2]
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    simp [segment, DataSegment.atAddress, guard, here.2, C3.tx, show xs.length ≤ i by omega]

theorem unique {L : List DataSegment} {d p v} (sep : (L.map (·.region)).Pairwise (fun r s => apart r s = true))
    (mem : d ∈ L) (h : d.atAddress p = some v) : mappedByte L p = some v := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at sep
    unfold mappedByte
    rw [List.findSome?_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [h]
    · have gap := sep.1 _ (List.mem_map_of_mem mem)
      have range := at_range h
      rw [at_none]
      · exact ih sep.2 mem
      · cases e : holds x.region p 1 with
        | false => rfl
        | true =>
          simp only [holds, apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e range gap
          omega

theorem remembered {p v items} (h : remember p items = some v) :
    ∃ r ∈ items, (r.1 ≤ p ∧ p < r.1+r.2.1) ∧ v = C3.tx (r.2.2[p-r.1]?.getD 0) := by
  induction items with
  | nil => contradiction
  | cons r rest ih =>
    obtain ⟨b,n,xs⟩ := r
    unfold remember at h
    split at h
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      exact ⟨_,List.mem_cons_self ..,c,(Option.some.inj h).symm⟩
    · obtain ⟨r,hr,x⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr,x⟩

theorem ready_sim {b : C3.Board} (h : ready b = true) (e : Environment) :
    Sim (b.regions ++ fs e) b.writes b.io first (equip e b) ∧
      covers ((b.regions ++ fs e).map (·.region)) = true := by
  simp only [ready, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc,hr⟩,hk⟩,hw⟩ := h
  have hr := eq_of_beq hr
  refine ⟨⟨same_eq hc,rfl,rfl,⟨rfl,rfl,?_,⟨[],rfl,by simp⟩⟩⟩,?_⟩
  · intro p v hp
    have hp : remember p known = some v := by
      unfold peek at hp
      split at hp
      · simpa [first, digit] using hp
      · exact hp
    obtain ⟨r,mem,range,rfl⟩ := remembered hp
    have fine := List.all_eq_true.mp small r mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fine
    simp only [known, List.mem_append] at mem
    have fixture : ∀ w, segment w r ∈ fs e →
        C3.byteAt (equip e b).board p = some (C3.tx (r.2.2[p-r.1]?.getD 0)) := by
      intro w mem
      have value := segment_byte (w := w) (b := r.1) (n := r.2.1) (xs := r.2.2) fine.1 fine.2 range
      have inFs : (segment w r).region ∈ added := by
        rw [← fs_headers e]; exact List.mem_map_of_mem mem
      have inside : holds (segment w r).region p 1 = true := at_range value
      have fresh : b.writes.lookup p = none := by
        apply List.lookup_eq_none_iff.mpr
        intro x hx
        have := List.all_eq_true.mp (List.all_eq_true.mp hw x hx) _ inFs
        simp only [bne_iff_ne]
        intro same
        rw [← same, inside] at this
        contradiction
      have old : b.regions.findSome? (·.atAddress p) = none := by
        apply List.findSome?_eq_none_iff.mpr
        intro d hd
        apply at_none
        have hd : d.region ∈ headers := by rw [← hr]; exact List.mem_map_of_mem hd
        have gap := List.all_eq_true.mp (List.all_eq_true.mp disjoint _ hd) _ inFs
        cases e : holds d.region p 1 with
        | false => rfl
        | true =>
          simp only [holds, apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e inside gap
          omega
      have now := unique (L := fs e) (by rw [fs_headers]; exact separate) mem value
      simp only [C3.byteAt, equip, fresh, mappedByte, List.findSome?_append, old, Option.orElse_none, Option.none_or]
      exact now
    rcases mem with (mem | mem) | mem
    · exact fixture true (by simp only [fs, List.mem_append]; exact Or.inl (Or.inl (List.mem_map_of_mem mem)))
    · exact fixture false (by simp only [fs, List.mem_append]; exact Or.inl (Or.inr (List.mem_map_of_mem mem)))
    · have := List.all_eq_true.mp (List.all_eq_true.mp hk r mem) (p-r.1) (List.mem_range.mpr (by omega))
      have := eq_of_beq this
      rw [show r.1 + (p-r.1) = p by omega] at this
      exact (TasmotaOff.extend b (fs e)).bytes p _ this
  · rw [List.map_append, fs_headers, hr]; exact covered

/-! ## The rest of the save

The remaining code runs on the board that the open left behind. It is replayed
on a board where every byte the open may have changed is unknown. -/

structure Same (b c : C3.Board) : Prop where
  ext : TasmotaOff.Extends b c
  capture : capture b = capture c

theorem Same.cpu {b c} (r : Same b c) (s : State) : Same {b with cpu := s} {c with cpu := s} :=
  ⟨r.ext.update s, r.capture⟩

theorem Same.returned {b c} (r : Same b c) (v : Nat) : Same (returned b v) (returned c v) := by
  unfold Tasmota.returned
  rw [← r.ext.cpu]
  exact r.cpu _

theorem store_capture {b c k u : C3.Board} {p n v} (h : capture b = capture c)
    (hb : C3.store b p n v = some k) (hc : C3.store c p n v = some u) : capture k = capture u := by
  unfold C3.store at hb hc
  split at hb <;> rename_i t
  · rw [ite_eq_left t] at hc
    cases Option.some.inj hb; cases Option.some.inj hc; exact h
  · rw [ite_eq_right t] at hc
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb hc
    obtain ⟨_,_,hb⟩ := hb
    obtain ⟨_,_,hc⟩ := hc
    cases Option.some.inj hb; cases Option.some.inj hc
    simp only [capture, List.filter_append] at h ⊢
    rw [h]

theorem Same.store {b c k p n v} (r : Same b c) (h : C3.store b p n v = some k) :
    ∃ u, C3.store c p n v = some u ∧ Same k u := by
  obtain ⟨u,hu,ru⟩ := r.ext.store h
  exact ⟨u,hu,ru,store_capture r.capture h hu⟩

theorem execute_capture {b c k u : C3.Board} {w i} (cpu : b.cpu = c.cpu) (h : capture b = capture c)
    (hb : C3.execute b w i = some k) (hc : C3.execute c w i = some u) : capture k = capture u := by
  have loads {d a x n z} (hb : C3.readMem b w d a x n z = some k)
      (hc : C3.readMem c w d a x n z = some u) : capture k = capture u := by
    simp only [C3.readMem, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb hc
    obtain ⟨_,_,hb⟩ := hb
    obtain ⟨_,_,hc⟩ := hc
    cases Option.some.inj hb; cases Option.some.inj hc; exact h
  have stores {a d x n} (hb : C3.writeMem b w a d x n = some k)
      (hc : C3.writeMem c w a d x n = some u) : capture k = capture u := by
    simp only [C3.writeMem, Option.bind_eq_bind, Option.bind_eq_some_iff, ← cpu] at hb hc
    obtain ⟨x,hx,hb⟩ := hb
    obtain ⟨y,hy,hc⟩ := hc
    cases Option.some.inj hb; cases Option.some.inj hc
    have := store_capture h hx hy
    exact this
  have others (hb : (C.execute w i b.cpu).map (fun s => {b with cpu := s}) = some k)
      (hc : (C.execute w i c.cpu).map (fun s => {c with cpu := s}) = some u) : capture k = capture u := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact h
  cases i <;> simp only [C3.execute] at hb hc
  case lb => exact loads hb hc
  case lbu => exact loads hb hc
  case lh => exact loads hb hc
  case lhu => exact loads hb hc
  case lw => exact loads hb hc
  case sb => exact stores hb hc
  case sh => exact stores hb hc
  case sw => exact stores hb hc
  all_goals exact others hb hc

theorem Same.tick {b c k} (r : Same b c) (h : tick b = some k) : ∃ u, tick c = some u ∧ Same k u := by
  simp only [TasmotaPersist.tick, Option.bind_eq_bind, Option.bind_eq_some_iff, ← r.ext.cpu] at h ⊢
  obtain ⟨image,hi,h⟩ := h
  obtain ⟨u,hu,ru⟩ := r.ext.instruction h
  refine ⟨u,⟨image,hi,hu⟩,ru,?_⟩
  simp only [C3.step, Option.bind_eq_bind, Option.bind_eq_some_iff, ← r.ext.cpu] at h hu
  obtain ⟨_,_,_,_,⟨w,i⟩,hf,h⟩ := h
  obtain ⟨_,_,_,_,⟨w',i'⟩,hf',hu⟩ := hu
  rw [hf] at hf'
  cases Option.some.inj hf'
  exact execute_capture r.ext.cpu r.capture h hu

theorem Same.untilPC {b c k stop n} (r : Same b c) (h : untilPC stop n b = some k) :
    ∃ u, untilPC stop n c = some u ∧ Same k u := by
  induction n generalizing b c with
  | zero => contradiction
  | succ n ih =>
    unfold TasmotaPersist.untilPC at h ⊢
    rw [← r.ext.cpu]
    split <;> rename_i t
    · rw [ite_eq_left t] at h
      cases Option.some.inj h
      exact ⟨c,rfl,r⟩
    · rw [ite_eq_right t] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x,hx,h⟩ := h
      obtain ⟨y,hy,ry⟩ := r.tick hx
      obtain ⟨u,hu,ru⟩ := ih ry h
      exact ⟨u,⟨y,hy,hu⟩,ru⟩

theorem Same.call {b c k pc ra} (r : Same b c) (h : call pc ra b = some k) :
    ∃ u, call pc ra c = some u ∧ Same k u := by
  simp only [TasmotaPersist.call, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨x,hx,g,hg,h⟩ := h
  cases Option.some.inj h
  obtain ⟨u,hu,ru⟩ := r.untilPC hx
  exact ⟨u,⟨u,hu,g,by rw [← ru.ext.cpu]; exact hg,rfl⟩,ru⟩

theorem Same.nvsOpen {b c k w} (r : Same b c) (h : nvsOpen b w = some k) :
    ∃ u, nvsOpen c w = some u ∧ Same k u := by
  simp only [TasmotaPersist.nvsOpen, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨x,hx,g,hg,y,hy,h⟩ := h
  cases Option.some.inj h
  obtain ⟨u,hu,ru⟩ := r.call hx
  rw [ru.ext.cpu] at hg hy
  obtain ⟨v,hv,rv⟩ := ru.store hy
  exact ⟨_,⟨u,hu,g,hg,v,hv,rfl⟩,rv.returned 0⟩

theorem Same.nvsClose {b c k w} (r : Same b c) (h : nvsClose b w = some k) :
    ∃ u, nvsClose c w = some u ∧ Same k u := by
  simp only [TasmotaPersist.nvsClose, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨x,hx,g,hg,h⟩ := h
  obtain ⟨u,hu,ru⟩ := r.call hx
  rw [ru.ext.cpu] at hg
  obtain ⟨v,hv,rv⟩ := (ru.returned 0).untilPC h
  exact ⟨v,⟨u,hu,g,hg,hv⟩,rv⟩

theorem nvs_mono {b c pc v} (e : TasmotaOff.Extends b c) (h : Tasmota.nvs b pc = some v) :
    Tasmota.nvs c pc = some v := by
  simp only [Tasmota.nvs, Option.bind_eq_bind, Option.bind_eq_some_iff, ← e.cpu] at h ⊢
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g,hg,e.load h⟩

theorem Same.nvsSave {b c k old ok new} (r : Same b c) (h : nvsSave b old ok = some (k,new)) :
    ∃ u, nvsSave c old ok = some (u,new) ∧ Same k u := by
  simp only [TasmotaPersist.nvsSave, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨n,hn,x,hx,o,ho,s,hs,g,hg,m,hm,g',hg',t,ht,h⟩ := h
  cases Option.some.inj h
  obtain ⟨n₂,hn₂,rn⟩ := r.call hn
  obtain ⟨o₂,ho₂,ro⟩ := rn.nvsOpen ho
  obtain ⟨s₂,hs₂,rs⟩ := ro.call hs
  obtain ⟨m₂,hm₂,rm⟩ := (rs.returned 0).call hm
  obtain ⟨t₂,ht₂,rt⟩ := (rm.returned _).nvsClose ht
  rw [rs.ext.cpu] at hg
  rw [rm.ext.cpu] at hg'
  exact ⟨t₂,⟨n₂,hn₂,x,nvs_mono rn.ext hx,o₂,ho₂,s₂,hs₂,g,hg,m₂,hm₂,g',hg',t₂,ht₂,by rw [rs.capture]; rfl⟩,rt⟩

theorem Same.finish {b c old q out} (r : Same b c) (h : finish b old q = some out) : finish c old q = some out := by
  simp only [Heap.finish, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨n,new⟩,hn,l,hl,g,hg,t,ht,i,hi,g',hg',d,hd,g'',hg'',h⟩ := h
  obtain ⟨n₂,hn₂,rn⟩ := r.nvsSave hn
  obtain ⟨l₂,hl₂,rl⟩ := rn.call hl
  obtain ⟨t₂,ht₂,rt⟩ := (rl.returned 0).call ht
  obtain ⟨i₂,hi₂,ri⟩ := (rt.returned 0).call hi
  obtain ⟨d₂,hd₂,rd⟩ := (ri.returned 0).untilPC hd
  rw [rl.ext.cpu] at hg
  rw [ri.ext.cpu] at hg'
  have last := guarded hg''
  simp only [Bool.and_eq_true, beq_iff_eq] at last
  refine ⟨_,hn₂,l₂,hl₂,g,hg,t₂,ht₂,i₂,hi₂,g',hg',d₂,hd₂,(),?_,h⟩
  simp [← rd.ext.cpu, last.1, rd.ext.load last.2, guard]

/-- Hide the stack below the caller's frame. `?` is not a hexadecimal digit, so
those bytes are mapped but unknown. -/
def mask (d : DataSegment) : DataSegment :=
  if d.region = ⟨sp-256,256,true⟩ then
    ⟨d.region, String.ofList (List.replicate 448 '?' ++ d.hex.toList.drop 448)⟩
  else d

def unknown (b : C3.Board) (look : Lookup) : C3.Board :=
  {b with cpu := state (returnRegisters look) 0x42002cde,
          regions := b.regions.map mask,
          writes := b.writes.filter (fun e => !touchable e.1)}

theorem mask_region (d : DataSegment) : (mask d).region = d.region := by
  unfold mask; split <;> rfl

private theorem clear : headers.all (fun r => r == ⟨sp-256,256,true⟩ ||
    writable.all (apart r)) = true := by decide +kernel
private theorem stack : writable.contains ⟨sp-256,224,true⟩ = true := by decide

/-- A masked region hides exactly the bytes that the open may change. -/
theorem mask_byte {d : DataSegment} (hd : d.region ∈ headers) (p : Nat) :
    (mask d).atAddress p = if touchable p then none else d.atAddress p := by
  have := List.all_eq_true.mp clear _ hd
  by_cases s : d.region = ⟨sp-256,256,true⟩
  · have base : sp - 256 = 0x3fcc0f00 := rfl
    unfold mask
    rw [ite_eq_left s]
    by_cases range : 0x3fcc0f00 ≤ p ∧ p < 0x3fcc1000
    · by_cases low : p < 0x3fcc0fe0
      · have t : touchable p = true := by
          refine List.any_eq_true.mpr ⟨⟨sp-256,224,true⟩, by simpa using stack, ?_⟩
          simp only [holds, base, Bool.and_eq_true, decide_eq_true_eq]
          omega
        rw [ite_eq_left t]
        have index : (List.replicate 448 '?' ++ d.hex.toList.drop 448)[2*(p-0x3fcc0f00)]? = some '?' := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp; omega
        simp only [DataSegment.atAddress, s, base, String.toList_ofList, String.length_ofList, index,
          List.length_append, List.length_replicate]
        rw [ite_eq_right (show ¬ 2*(p-0x3fcc0f00) ≥ 448 + (d.hex.toList.drop 448).length by omega)]
        cases (guard (decide (p ≥ 0x3fcc0f00) && decide (p < 0x3fcc0f00+256)) : Option Unit) <;> rfl
      · have t : ¬ touchable p = true := by
          intro t
          have := (touchable_bounds t).2
          have : sp - 32 = 0x3fcc0fe0 := rfl
          omega
        rw [ite_eq_right t]
        have index (j : Nat) (hj : 448 ≤ j) :
            (List.replicate 448 '?' ++ d.hex.toList.drop 448)[j]? = d.hex.toList[j]? := by
          rw [List.getElem?_append_right (by simpa using hj), List.length_replicate, List.getElem?_drop]
          congr 1; omega
        have size : (2*(p-0x3fcc0f00) ≥ 448 + (d.hex.toList.drop 448).length) = (2*(p-0x3fcc0f00) ≥ d.hex.length) := by
          rw [List.length_drop, String.length_toList]
          apply propext; omega
        simp only [DataSegment.atAddress, s, base, String.toList_ofList, String.length_ofList,
          List.length_append, List.length_replicate, size, index _ (show 448 ≤ 2*(p-0x3fcc0f00) by omega),
          index _ (show 448 ≤ 2*(p-0x3fcc0f00)+1 by omega)]
    · have no : holds d.region p 1 = false := by
        rw [s]
        cases e : holds ⟨sp-256,256,true⟩ p 1 with
        | false => rfl
        | true =>
          simp only [holds, base, Bool.and_eq_true, decide_eq_true_eq] at e
          omega
      rw [at_none no]
      split
      · exact at_none no
      · exact at_none no
  · have m : mask d = d := by unfold mask; rw [ite_eq_right s]
    rw [m]
    split
    · rename_i t
      apply at_none
      obtain ⟨r,hr,hp⟩ := List.any_eq_true.mp t
      simp only [Bool.or_eq_true, beq_iff_eq, s, false_or] at this
      have gap := List.all_eq_true.mp this r hr
      cases e : holds d.region p 1 with
      | false => rfl
      | true =>
        simp only [holds, apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e hp gap
        omega
    · rfl

theorem findSome_congr {α β : Type} {f g : α → Option β} {xs : List α} (h : ∀ x ∈ xs, f x = g x) :
    xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findSome?_cons, List.findSome?_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem after {b e f w} (hr : b.regions.map (·.region) = headers)
    (s : Sim (b.regions ++ fs e) b.writes b.io f w)
    (cpu : {f.cpu with events := []} = state (returnRegisters e.lookup) 0x42002cde) :
    Same (unknown b e.lookup) (quiet w.board) := by
  obtain ⟨new,hw,keys⟩ := s.mem.writes
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simp only [unknown, quiet, s.cpu, cpu]
  · simp only [unknown, quiet, s.mem.io]
  · intro p n st h
    simp only [C3.mapped, unknown, quiet, s.mem.regions, List.any_map, List.any_append, Bool.and_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    have := h.2
    simp only [Function.comp_def, mask_region] at this
    rw [this, Bool.true_or]
  · intro p v h
    simp only [C3.byteAt, unknown, quiet, s.mem.regions, hw, List.lookup_append] at h ⊢
    have masked : mappedByte (b.regions.map mask) p = if touchable p then none else mappedByte b.regions p := by
      have each : ∀ d ∈ b.regions, (mask d).atAddress p = if touchable p then none else d.atAddress p :=
        fun d hd => mask_byte (by rw [← hr]; exact List.mem_map_of_mem hd) p
      unfold mappedByte
      rw [List.findSome?_map]
      split <;> rename_i t
      · apply List.findSome?_eq_none_iff.mpr
        intro d hd
        rw [Function.comp_apply, each d hd, ite_eq_left t]
      · apply findSome_congr
        intro d hd
        rw [Function.comp_apply, each d hd, ite_eq_right t]
    have kept (xs : List (Nat × Byte)) : (xs.filter (fun e => !touchable e.1)).lookup p =
        if touchable p then none else xs.lookup p := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨k,y⟩ := x
        by_cases e : p = k
        · subst k
          cases t : touchable p <;> simp [t, ih]
        · have ne : (p == k) = false := beq_eq_false_iff_ne.mpr e
          cases t : touchable k <;> simp [t, List.lookup_cons, ne, ih]
    rw [masked, kept] at h
    cases t : touchable p with
    | true => simp [t] at h
    | false =>
      have none : new.lookup p = none := by
        apply List.lookup_eq_none_iff.mpr
        intro x hx
        simp only [bne_iff_ne]
        intro same
        have := keys x hx
        rw [← same, t] at this
        contradiction
      simp only [t, Bool.false_eq_true, ite_false] at h
      rw [none, Option.none_or, show mappedByte (b.regions ++ fs e) p =
        (mappedByte b.regions p).or (mappedByte (fs e) p) from List.findSome?_append ..]
      cases hl : b.writes.lookup p with
      | some x => rw [hl] at h; exact h
      | none =>
        rw [hl] at h
        simp only [Option.orElse_none] at h ⊢
        rw [h]; rfl
  · simp only [capture, unknown, quiet, hw, List.filter_append, List.filter_filter]
    have gone : new.filter (fun e => inside e.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [touchable_outside (keys x hx)]
    rw [gone, List.nil_append]
    apply List.filter_congr
    intro x _
    cases t : touchable x.1 with
    | false => simp
    | true => simp [touchable_outside t]

/-- The linked file helper with one refused allocation, from every board that
passes `ready`. It returns 0 to SettingsSave, and `refusal` lists every call and
allocation on the way. Contents of fresh blocks and unused stack are arbitrary. -/
theorem openRefused (e : Environment) (heap : Answers e.heap false) {b : C3.Board} (h : ready b = true) :
    ∃ w, fileSave e b = some w ∧ w.log = (refusal e.lookup).reverse ∧
      (quiet w.board).cpu = state (returnRegisters e.lookup) 0x42002cde ∧
      capture w.board = capture b ∧ Same (unknown b e.lookup) (quiet w.board) := by
  obtain ⟨start,room⟩ := ready_sim h e
  obtain ⟨f,hf,hl,hc⟩ := replayed e.lookup
  obtain ⟨w,hw,s⟩ := run_sim start room heap hf
  have hr : b.regions.map (·.region) = headers := by
    simp only [ready, Bool.and_eq_true] at h
    exact eq_of_beq h.1.1.2
  refine ⟨w,hw,s.log.trans hl,?_,?_,after hr s hc⟩
  · simp only [quiet, s.cpu, hc]
  · obtain ⟨new,hn,keys⟩ := s.mem.writes
    simp only [capture, hn, List.filter_append]
    rw [List.filter_eq_nil_iff.mpr (by intro x hx; simp [touchable_outside (keys x hx)]), List.nil_append]

/-! ## All 36 policy pairs -/

def record (p : Nat) : Record := updated 1 p initial
def stored (p : Nat) : Media := ⟨some (record p), some (record p)⟩
def committed (p q : Nat) : Media := ⟨some (record p), some (updated 2 q (record p))⟩

def row (p : Nat) : Bool :=
  saveOne p == some (stored p) &&
  (reboot ⟨some (record p),none⟩ true == some (2,1,p)) &&
  (List.range 6).all fun q =>
    recordFields (updated 2 q (record p)) == fields 2 q &&
    match beforeFile (stored p) p q with
    | some b => ready b && [Lookup.missing,.file].all fun look =>
        finish (unknown b look) (some (record p)) q == some (some (updated 2 q (record p)))
    | none => false

private theorem row0 : row 0 = true := by decide +kernel
private theorem row1 : row 1 = true := by decide +kernel
private theorem row2 : row 2 = true := by decide +kernel
private theorem row3 : row 3 = true := by decide +kernel
private theorem row4 : row 4 = true := by decide +kernel
private theorem row5 : row 5 = true := by decide +kernel

theorem pair {p q : Nat} (hp : p < 6) (hq : q < 6) :
    saveOne p = some (stored p) ∧ reboot ⟨some (record p),none⟩ true = some (2,1,p) ∧
    recordFields (updated 2 q (record p)) = fields 2 q ∧
    ∃ b, beforeFile (stored p) p q = some b ∧ ready b = true ∧
      ∀ look, finish (unknown b look) (some (record p)) q = some (some (updated 2 q (record p))) := by
  have valid : row p = true := by
    have cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases cases with h|h|h|h|h|h <;> subst p
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
  simp only [row, Bool.and_eq_true] at valid
  obtain ⟨⟨one,boots⟩,all⟩ := valid
  have h := List.all_eq_true.mp all q (List.mem_range.mpr hq)
  obtain ⟨values,h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨eq_of_beq one,eq_of_beq boots,eq_of_beq values,?_⟩
  cases hb : beforeFile (stored p) p q with
  | none => rw [hb] at h; contradiction
  | some b =>
    rw [hb] at h
    obtain ⟨good,ends⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨b,rfl,good,fun look => ?_⟩
    cases look
    · exact eq_of_beq (List.all_eq_true.mp ends .missing (by simp))
    · exact eq_of_beq (List.all_eq_true.mp ends .file (by simp))
    · exact eq_of_beq (List.all_eq_true.mp ends .file (by simp))

theorem save_of {e first p q b w nvs} (hb : beforeFile first p q = some b) (hw : fileSave e b = some w)
    (hf : finish (quiet w.board) first.nvs q = some nvs) : save e first p q = some ⟨first.file,nvs⟩ := by
  unfold save
  rw [hb]
  simp only [Option.bind_eq_bind, Option.bind_some, hw, hf]
  rfl

/-- Every ordered pair of supported policies. The new record is committed to NVS
in full. The file still holds the complete first record. -/
theorem refusedSave (e : Environment) (heap : Answers e.heap false) {p q : Nat} (hp : p < 6) (hq : q < 6) :
    save e (stored p) p q = some (committed p q) := by
  obtain ⟨_,_,_,b,hb,good,ends⟩ := pair hp hq
  obtain ⟨w,hw,_,_,_,same⟩ := openRefused e heap good
  exact save_of (first := stored p) hb hw (same.finish (ends e.lookup))

theorem bootsFile {p : Nat} (hp : p < 6) (nvs : Option Record) :
    reboot ⟨some (record p),nvs⟩ true = some (2,1,p) := by
  have h := (pair hp (q := 0) (by decide)).2.1
  unfold reboot at h ⊢
  cases hm : mount true with
  | none => rw [hm] at h; contradiction
  | some cold =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    cases hf : fileLoad cold (some (record p)) true with
    | none => simp [boot, hf] at h
    | some loaded =>
      obtain ⟨after,opened⟩ := loaded
      cases opened with
      | false => simp [boot, hf] at h
      | true => rw [filePriority hf nvs none]; exact h

/-- For every pair the state that the storage proofs reach at the call satisfies
`ready`, and the linked helper returns 0 along the path in `refusal`. -/
theorem everyOpen (e : Environment) (heap : Answers e.heap false) {p q : Nat} (hp : p < 6) (hq : q < 6) :
    ∃ b w, beforeFile (stored p) p q = some b ∧ ready b = true ∧ fileSave e b = some w ∧
      read w.board.cpu 10 = 0 ∧ w.log = (refusal e.lookup).reverse := by
  obtain ⟨_,_,_,b,hb,good,_⟩ := pair hp hq
  obtain ⟨w,hw,hl,hc,_⟩ := openRefused e heap good
  refine ⟨b,w,hb,good,hw,?_,hl⟩
  have : read (quiet w.board).cpu 10 = 0 := by rw [hc]; cases e.lookup <;> rfl
  exact this

/-- Two saves and a reset. The filesystem is mounted throughout. -/
def saveAndBoot (e : Environment) (p q : Nat) : Option (Nat × Nat × Nat) := do
  let first ← saveOne p
  let second ← save e first p q
  reboot second true

theorem run_of {e p q first second out} (a : saveOne p = some first) (b : save e first p q = some second)
    (c : reboot second true = out) : saveAndBoot e p q = out := by
  unfold saveAndBoot
  rw [a]
  simp only [Option.bind_eq_bind, Option.bind_some, b, c]

/-- Boot selects the first generation from the file for all 36 pairs. -/
theorem staleFile (e : Environment) (heap : Answers e.heap false) {p q : Nat} (hp : p < 6) (hq : q < 6) :
    saveAndBoot e p q = some (2,1,p) :=
  run_of (pair hp hq).1 (refusedSave e heap hp hq) (bootsFile hp _)

/-- The boot policy is the last committed one only if the save changed nothing. -/
theorem latestIff (e : Environment) (heap : Answers e.heap false) {p q : Nat} (hp : p < 6) (hq : q < 6) :
    ((saveAndBoot e p q).map fun r => r.2.2) = some q ↔ p = q := by
  rw [staleFile e heap hp hq]; simp

/-! ## Statement for the largest free block -/

/-- Requests succeed exactly up to the largest free block. Its size may change
from one request to the next, within 136 to 658 bytes. -/
def Fragmented (heap : Heap) : Prop :=
  ∃ largest : List Event → Nat, (∀ log, 136 ≤ largest log ∧ largest log < 659) ∧
    ∀ log n, heap log n = decide (n ≤ largest log)

theorem Fragmented.answers {heap} (h : Fragmented heap) : Answers heap false := by
  obtain ⟨largest,range,eq⟩ := h
  refine ⟨fun log n small => ?_, fun log => ?_⟩
  · rw [eq]; have := range log; exact decide_eq_true (by omega)
  · rw [eq]; have := range log; exact decide_eq_false (by omega)

/-- After a complete second NVS commit, boot selects its policy. -/
def Latest (e : Environment) : Prop :=
  ∀ (a b : Nat) (first second : Media) source generation selected,
    a < 6 → b < 6 → saveOne a = some first → save e first a b = some second →
    second.nvs.map recordFields = some (fields 2 b) →
    reboot second true = some (source,generation,selected) → selected = b

/-- The premises hold for every pair and every such heap. -/
theorem premises (e : Environment) (heap : Answers e.heap false) {p q : Nat} (hp : p < 6) (hq : q < 6) :
    saveOne p = some (stored p) ∧ save e (stored p) p q = some (committed p q) ∧
    (committed p q).nvs.map recordFields = some (fields 2 q) ∧
    reboot (committed p q) true = some (2,1,p) :=
  ⟨(pair hp hq).1, refusedSave e heap hp hq, congrArg some (pair hp hq).2.2.1, bootsFile hp _⟩

theorem refuted (e : Environment) (heap : Answers e.heap false) : ¬ Latest e := by
  intro valid
  obtain ⟨one,two,record,boots⟩ := premises e heap (p := 0) (q := 3) (by decide) (by decide)
  exact absurd (valid 0 3 _ _ 2 1 0 (by decide) (by decide) one two record boots) (by decide)

/-- No allocator whose largest free block stays in this range gives the durable
latest policy, whatever the lookup result and the contents of free memory. -/
theorem fragmentedRefuted (e : Environment) (heap : Fragmented e.heap) : ¬ Latest e :=
  refuted e heap.answers

/-- Such allocators exist, one for each size, and the property then fails for
every changed policy, not only for one. -/
theorem fragmentedWitness {n : Nat} (low : 136 ≤ n) (high : n < 659) {p q : Nat} (hp : p < 6) (hq : q < 6)
    (change : p ≠ q) :
    ∃ e : Environment, Fragmented e.heap ∧ ∃ first second, saveOne p = some first ∧
      save e first p q = some second ∧ second.nvs.map recordFields = some (fields 2 q) ∧
      ∃ selected, reboot second true = some (2,1,selected) ∧ selected ≠ q := by
  have heap : Fragmented (fun _ k => decide (k ≤ n)) := ⟨fun _ => n, fun _ => ⟨low,high⟩, fun _ _ => rfl⟩
  obtain ⟨one,two,record,boots⟩ := premises ⟨_,.file,"",""⟩ heap.answers hp hq
  exact ⟨⟨_,.file,"",""⟩,heap,_,_,one,two,record,p,boots,change⟩

/-! ## The request, and what a granted one does -/

/-- On return from calloc in `vfs_littlefs_open`, at 0x42109612. -/
def atRequest (f : Fast) : Bool :=
  read f.cpu 10 == 0 && f.log.head? == some (.request 659 false) &&
    f.log.all (fun e => e != .call 0x4210d51c && e != .call 0x4210d57a)

/-- On entry to `lfs_file_opencfg`, which has no contract. -/
def atDriver (f : Fast) : Bool := read f.cpu 10 == 0x3fcb7100 && f.log.contains (.request 659 true)

private theorem requestReplay : (frun false .file 0x42109612 1500 first).any atRequest = true := by decide +kernel
private theorem grantedReplay : (frun true .file 0x4210d60a 1500 first).any atDriver = true := by decide +kernel

theorem checked {x : Option Fast} {P : Fast → Bool} (h : x.any P = true) : ∃ f, x = some f ∧ P f = true := by
  cases x with
  | none => contradiction
  | some f => exact ⟨f,rfl,h⟩

theorem carry {e : Environment} {big stop} {P : Fast → Bool} {b : C3.Board} (heap : Answers e.heap big)
    (look : e.lookup = .file) (h : ready b = true) (replay : (frun big .file stop 1500 first).any P = true) :
    ∃ w f, run e.heap e.lookup stop 1500 (equip e b) = some w ∧ P f = true ∧
      w.log = f.log ∧ w.board.cpu = f.cpu := by
  obtain ⟨f,hf,hp⟩ := checked replay
  obtain ⟨start,room⟩ := ready_sim h e
  rw [← look] at hf
  obtain ⟨w,hw,s⟩ := run_sim start room heap hf
  exact ⟨w,f,hw,hp,s.log,s.cpu⟩

/-- `vfs_littlefs_open` asks for 659 bytes and gets a null pointer back. Until
then nothing has called LittleFS. -/
theorem requests659 (e : Environment) (heap : Answers e.heap false) (look : e.lookup = .file)
    {b : C3.Board} (h : ready b = true) :
    ∃ w, run e.heap e.lookup 0x42109612 1500 (equip e b) = some w ∧ read w.board.cpu 10 = 0 ∧
      w.log.head? = some (.request 659 false) ∧
      .call 0x4210d51c ∉ w.log ∧ .call 0x4210d57a ∉ w.log := by
  obtain ⟨w,f,hw,hp,hl,hc⟩ := carry heap look h requestReplay
  simp only [atRequest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hp
  refine ⟨w,hw,?_⟩
  rw [hl, hc]
  exact ⟨hp.1.1,hp.1.2,fun m => (hp.2 _ m).1 rfl,fun m => (hp.2 _ m).2 rfl⟩

/-- Control. If the same request succeeds, the open does not fail here. -/
theorem granted (e : Environment) (heap : Answers e.heap true) (look : e.lookup = .file)
    {b : C3.Board} (h : ready b = true) :
    ∃ w, run e.heap e.lookup 0x4210d60a 1500 (equip e b) = some w ∧
      .request 659 true ∈ w.log ∧ read w.board.cpu 10 = 0x3fcb7100 := by
  obtain ⟨w,f,hw,hp,hl,hc⟩ := carry heap look h grantedReplay
  simp only [atDriver, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hp
  refine ⟨w,hw,?_⟩
  rw [hl, hc]
  exact ⟨hp.2,hp.1⟩

/-! ## Flash -/

/-- Program counters of the LittleFS library and its flash port. -/
def littlefs : Event → Bool
  | .call pc => 0x42109be0 ≤ pc && pc < 0x4210dbe4
  | .request _ _ => false

/-- The only LittleFS calls in the failed open are the two directory lookups of
the `stat` that follows it. No file is opened, written, synced or closed. -/
theorem onlyLookups (look : Lookup) : ∀ ev ∈ refusal look, littlefs ev = true →
    ev = .call 0x4210d51c ∨ ev = .call 0x4210d57a := by
  cases look <;> decide

#print axioms openRefused
#print axioms requests659
#print axioms granted
#print axioms everyOpen
#print axioms refusedSave
#print axioms staleFile
#print axioms latestIff
#print axioms fragmentedRefuted
#print axioms fragmentedWitness
#print axioms onlyLookups
end TasmotaPersist.Heap
