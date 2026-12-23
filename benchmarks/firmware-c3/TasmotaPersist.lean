import TasmotaPersistImage
import TasmotaReplay

/-!
TS-D persistence paths. In contrast to the single-byte observation in
TasmotaReplay, the media contain the whole 4096-byte record. Each record is
represented by a sparse newest-first byte overlay on a zero-filled region.
Read and write models validate the compiled buffer address, size, file path,
namespace, key, open mode, object pointer, NVS handle and caller PC.

Durability is modeled at synchronous File.close after a full write, and at
successful nvs_commit after nvs_set_blob. A transient buffer or an attempted
commit is insufficient. Filesystem mount is a separate environmental input
on each boot. These are conditional traces, not a proof of the storage API,
the initial RAM and stack, or the choice of mount at both startups.
-/
namespace TasmotaPersist
open RV2Lean Machine.RiscV
open Tasmota (settings globalBase sp wordBytes returned)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

abbrev Record := List (Nat × Byte)

structure Media where
  file : Option Record := none
  nvs : Option Record := none
  deriving DecidableEq, Repr

def inside (a : Nat) : Bool := settings ≤ a && a < settings + 4096

def capture (b : C3.Board) : Record := b.writes.filter fun e => inside e.1

def install (b : C3.Board) (r : Record) : C3.Board :=
  {b with writes := r ++ b.writes.filter (fun e => !(inside e.1))}

def blank (mounted : Bool) : C3.Board :=
  { cpu := {pc := 0x42004e2a, memory := [], regs := fun r =>
      if r = 2 then sp else if r = 19 then 0x3fc9c000 else 0}
    regions := [
      ⟨⟨settings, 4096, true⟩, ""⟩, ⟨⟨sp-256,256,true⟩, ""⟩,
      wordBytes 0x3fc8f950, wordBytes 0x3fc9ba48 "0000cb3f", wordBytes 0x3fc8fa40,
      wordBytes 0x3fc9ba18 (if mounted then "03000000" else ""),
      wordBytes 0x3fc9ba2c (if mounted then "f4fbc83f" else ""), wordBytes 0x3fc9ba1c,
      wordBytes 0x3fc8cc08 "00800c00", wordBytes 0x3fc8cc04 "00800c00",
      ⟨⟨globalBase+0x186,1,true⟩,""⟩, ⟨⟨globalBase+0x1b1,1,true⟩,"01"⟩, ⟨⟨globalBase+0x199,1,true⟩,""⟩] }

-- Only known packets in the paired TS-D table execute.
def tick (b : C3.Board) : Option C3.Board := do
  let image ← window b.cpu.pc
  C3.step image b .run

def untilPC (target : Nat) : Nat → C3.Board → Option C3.Board
  | 0, _ => none
  | n+1, b => do
    if b.cpu.pc == target then return b
    untilPC target n (← tick b)

def call (pc ra : Nat) (b : C3.Board) : Option C3.Board := do
  let c ← untilPC pc 64 b
  guard (read c.cpu 1 == ra)
  return c

-- CRC helper contract at the change-detection call, before updating the
-- generation, checksum and timestamp. The seeded record has no checksum.
-- For a previously saved record use the linear delta of replacing one byte.
def beforeSaveCRC (generation prior p : Nat) : Nat :=
  let seeded := [0xdd886f63, 0x2d57911a, 0xe74695d0, 0x17996ba9, 0xa8159a05, 0x58ca647c]
  let delta := [0x0, 0xf0dffe79, 0x3acefab3, 0xca1104ca, 0x759df566, 0x85420b1f, 0x4f530fd5, 0xbf8cf1ac]
  if generation == 1 then seeded[p]?.getD 0 else prior ^^^ (delta[p]?.getD 0)

-- The checksum loop and the CRC primitive are not executed here. These
-- reference values cover the sparse two-generation fixture, with a reflected
-- CRC loop initialized to zero and complemented at the end.
def crc (generation p : Nat) : Nat :=
  let table := if generation == 1 then
    [0x8d60748b, 0x6de0c6d3, 0x3d00f1da, 0xac3b6c42, 0x65229edc, 0x18f4c94c]
  else
    [0x24df09eb, 0x73f40ea6, 0x94bf8cba, 0xb53416cb, 0xc2aa8644, 0xb5dddfae]
  table[p]?.getD 0

def prepare (b : C3.Board) (generation p : Nat) : Option C3.Board := do
  guard ((generation == 1 || generation == 2) && p < 6)
  guard (C3.load b settings 2 == some 0x1209 && C3.load b (settings+4) 4 == some (generation-1) &&
    C3.load b (settings+8) 4 == some 0x0f060000 &&
    C3.load b (settings+4088) 4 == some (0x65000000+generation-1))
  let old ← C3.load b (settings+0x398) 1
  let prior ← C3.load b 0x3fc9ba1c 4
  guard (old < 6)
  let b ← C3.store b 0x3fc8fa40 4 p
  let b ← untilPC 0x420100ca 32 {b with cpu := {write (write b.cpu 2 sp) 1 0 with pc := 0x4201008a}}
  guard (b.writes.head? == some (settings+0x398,C3.tx p))
  let b ← if p == 4 then do
    let on ← call 0x4200fcfa 0x420100e4 b
    guard (read on.cpu 10 == 1 && read on.cpu 11 == 1 && read on.cpu 12 == 0)
    pure (returned on 0)
  else pure b
  let reply ← call 0x420033be 0x420100b4 b
  guard (read reply.cpu 10 == p)
  let b ← untilPC 0 24 (returned reply 0)
  guard (read b.cpu 2 == sp)
  -- A later save is scheduled externally. Force a save when the command
  -- leaves policy unchanged. Changed values take the ordinary dirty path.
  let saveStart : C3.Board := {b with cpu := {write b.cpu 10 (if old == p then 1 else 0) with pc := 0x42002bb2}}
  let notify ← call 0x4200df8e 0x42002bc6 saveStart
  guard (read notify.cpu 10 == 16)
  let text ← call 0x4200068a 0x42002bd2 (returned notify 0)
  guard (read text.cpu 10 == 71)
  -- The sparse fixture has only empty text fields. Copying the empty
  -- string to an already empty destination leaves its byte unchanged.
  let copy ← call 0x400003f0 0x42002be2 (returned text (settings+0x5e))
  guard (read copy.cpu 10 == settings+0x720 && read copy.cpu 11 == settings+0x5e &&
    read copy.cpu 12 == 15 && C3.load copy (settings+0x5e) 1 == some 0 &&
    C3.load copy (settings+0x720) 1 == some 0)
  let check ← call 0x42000596 0x42002be6 (returned copy 0)
  guard (read check.cpu 10 == settings && read check.cpu 11 == 4092)
  let header ← untilPC 0x42002c14 48 (returned check (beforeSaveCRC generation prior (old ^^^ p)))
  let sum ← untilPC 0x42002c64 32 header
  guard (read sum.cpu 15 == 3584 && C3.load sum (settings+4) 4 == some generation &&
    C3.load sum (settings+4088) 4 == some (0x65000000+generation))
  let b : C3.Board := {sum with cpu :=
    {write sum.cpu 12 (0x163 + 5*generation + 0x399*p) with pc := 0x42002cb4}}
  let c ← call 0x42000596 0x42002cbe b
  guard (read c.cpu 10 == settings && read c.cpu 11 == 4092)
  let intOff ← call 0x42068390 0x42002cca (returned c (crc generation p))
  guard (read intOff.cpu 10 == 1)
  return returned intOff 0

def fileOpen (b : C3.Board) (writing : Bool) : Option (C3.Board × Nat) := do
  let o ← call 0x4208a02a (if writing then 0x4203d602 else 0x4203dd7e) b
  let obj := read o.cpu 10
  guard (obj == read o.cpu 2 + (if writing then 8 else 24) && read o.cpu 11 == 0x3fc8fbf4 &&
    read o.cpu 12 == 0x3c1e77ac && read o.cpu 13 == (if writing then 0x3c2061a4 else 0x3c1e643c) &&
    read o.cpu 14 == 0)
  let check ← call 0x4208797c (if writing then 0x4203d608 else 0x4203dd84) (returned o 0)
  guard (read check.cpu 10 == obj)
  return (check,obj)

def fileClose (b : C3.Board) (obj : Nat) (writing : Bool) : Option C3.Board := do
  let c ← call 0x42089d0e (if writing then 0x4203d646 else 0x4203ddd2) b
  guard (read c.cpu 10 == obj)
  let release ← call 0x4207a808 (if writing then 0x4203d62a else 0x4203ddaa) (returned c 0)
  guard (read release.cpu 10 == obj + 20)
  return returned release 0

def fileSave (b : C3.Board) (old : Option Record) (mounted : Bool) :
    Option (C3.Board × Option Record) := do
  let f ← call 0x4203d5ce 0x42002cde b
  let _ ← Tasmota.filesystem f 0x4203d5ce
  if !mounted then
    let ret ← untilPC 0x42002cde 32 f
    guard (read ret.cpu 10 == 0)
    return (ret,old)
  let (openFile,obj) ← fileOpen f true
  let w ← call 0x420879d4 0x4203d640 (returned openFile 1)
  guard (read w.cpu 10 == obj && read w.cpu 11 == settings && read w.cpu 12 == 4096)
  let data := capture w
  let c ← fileClose (returned w 4096) obj true
  let ret ← untilPC 0x42002cde 24 c
  guard (read ret.cpu 10 == 1)
  return (ret,some data)

def handle : Nat := 0x34

def nvsOpen (b : C3.Board) (writing : Bool) : Option C3.Board := do
  let o ← call 0x420ceff6 (if writing then 0x4200c2ba else 0x4200c26a) b
  guard (read o.cpu 10 == 0x3c1e5ab4 && read o.cpu 11 == (if writing then 1 else 0) &&
    read o.cpu 12 == read o.cpu 2 + 28)
  let o ← C3.store o (read o.cpu 12) 4 handle
  return returned o 0

def nvsClose (b : C3.Board) (writing : Bool) : Option C3.Board := do
  let c ← call 0x420cf432 (if writing then 0x4200c2ee else 0x4200c29e) b
  guard (read c.cpu 10 == handle)
  untilPC (if writing then 0x42002cf6 else 0x42004e5e) 24 (returned c 0)

def nvsSave (b : C3.Board) (old : Option Record) (committed : Bool) :
    Option (C3.Board × Option Record) := do
  let n ← call 0x4200c2a2 0x42002cf6 b
  let _ ← Tasmota.nvs n 0x4200c2a2
  let o ← nvsOpen n true
  let set ← call 0x420cf218 0x4200c2e2 o
  guard (read set.cpu 10 == handle && read set.cpu 11 == 0x3c1e79d0 &&
      read set.cpu 12 == settings && read set.cpu 13 == 4096)
  let pending := capture set
  let c ← call 0x420cf1d8 0x4200c2e8 (returned set 0)
  guard (read c.cpu 10 == handle)
  let ret ← nvsClose (returned c (if committed then 0 else 1)) true
  return (ret,if committed then some pending else old)

def save (ram : C3.Board) (old : Media) (mounted committed : Bool) (generation p : Nat) : Option Media := do
  let b ← prepare ram generation p
  let (f,file) ← fileSave b old.file mounted
  let (n,nvs) ← nvsSave f old.nvs committed
  let log ← call 0x42002040 0x42002d0c n
  guard (read log.cpu 12 == generation && read log.cpu 13 == 4096)
  let rtc ← call 0x42000428 0x42002d1e (returned log 0)
  let intOn ← call 0x42068390 0x42002d24 (returned rtc 0)
  guard (read intOn.cpu 10 == 0)
  let done ← untilPC 0 24 (returned intOn 0)
  guard (read done.cpu 2 == sp && C3.load done 0x3fc9ba1c 4 == some (crc generation p))
  return ⟨file,nvs⟩

def fileLoad (b : C3.Board) (file : Option Record) (mounted : Bool) :
    Option (C3.Board × Bool) := do
  let f ← call 0x4203dd48 0x42004e3e b
  let _ ← Tasmota.filesystem f 0x4203dd48
  if !mounted then
    let ret ← untilPC 0x42004e3e 32 f
    guard (read ret.cpu 10 == 0)
    return (ret,false)
  let (openFile,obj) ← fileOpen f false
  match file with
  | none =>
    let log ← call 0x42002040 0x4203dd9a (returned openFile 0)
    let release ← call 0x4207a808 0x4203ddaa (returned log 0)
    guard (read release.cpu 10 == obj + 20)
    let ret ← untilPC 0x42004e3e 24 (returned release 0)
    guard (read ret.cpu 10 == 0)
    return (ret,false)
  | some data =>
    let size ← call 0x42087b32 0x4203ddbc (returned openFile 1)
    guard (read size.cpu 10 == obj)
    let r ← call 0x42087a60 0x4203ddcc (returned size 4096)
    guard (read r.cpu 10 == obj && read r.cpu 11 == settings && read r.cpu 12 == 4096)
    let c ← fileClose (returned (install r data) 4096) obj false
    let ret ← untilPC 0x42004e3e 24 c
    guard (read ret.cpu 10 == 1)
    return (ret,true)

def nvsLoad (b : C3.Board) (data : Record) : Option C3.Board := do
  let n ← call 0x4200c252 0x42004e5e b
  let _ ← Tasmota.nvs n 0x4200c252
  let o ← nvsOpen n false
  let get ← call 0x420cf394 0x4200c298 o
  guard (read get.cpu 10 == handle && read get.cpu 11 == 0x3c1e79d0 &&
      read get.cpu 12 == settings && read get.cpu 13 == read get.cpu 2 + 24 &&
      C3.load get (read get.cpu 13) 4 == some 4096)
  let ret ← nvsClose (returned (install get data) 0) false
  guard (read ret.cpu 10 == 1)
  return ret

-- A fresh board is constructed, so the old volatile settings cannot be
-- observed after reset. No backend is chosen from an oracle or generation
-- comparison. Each branch must execute in the actual code and return the
-- corresponding source number through the holder and log branches.
def boot (cold : C3.Board) (media : Media) (mounted : Bool) :
    Option (C3.Board × Nat × Nat × Nat) := do
  let (f,opened) ← fileLoad cold media.file mounted
  let b ← if opened then pure f else do nvsLoad f (← media.nvs)
  let selected ← untilPC 0x42004f8c 24 b
  let source := read selected.cpu 13
  guard (source == (if opened then 2 else 1))
  let log ← call 0x42002040 0x42004fc2 selected
  let generation := read log.cpu 13
  -- The boot call caches the CRC. It does not compare CRCs on this arm.
  -- The fixture supplies the independently computed CRC already in flash.
  let crcCall ← call 0x42000596 0x42004ec2 (returned log 0)
  guard (read crcCall.cpu 10 == settings && read crcCall.cpu 11 == 4092)
  let checksum ← C3.load crcCall (settings+4092) 4
  let cacheBoard ← untilPC 0x42004eca 4 (returned crcCall checksum)
  guard (C3.load cacheBoard 0x3fc9ba1c 4 == some checksum)
  -- Omit intervening setup, preserving all memory. The final linked
  -- loads must obtain the policy via Settings, never from the record model.
  let setup : C3.Board := {cacheBoard with cpu := {write cacheBoard.cpu 9 globalBase with pc := 0x42006782}}
  let done ← untilPC 0x42006794 8 setup
  return (done,source,generation,read done.cpu 14)

-- Mount fixture. The first LittleFS label has a partition and fs_1 and
-- ffat are absent. The cold-start BSS contains no mounted volumes.
def startup : C3.Board :=
  let b := blank false
  {b with
    cpu := {b.cpu with
      pc := 0x42004d6a
      regs := fun r =>
        if r = 9 then 0x3fc8f850 else if r = 23 then 0x3c1e8000 else read b.cpu r}
    regions := b.regions ++ [
      wordBytes 0x3fc8fbec, wordBytes 0x3fc8fbf4 "0020cb3f", wordBytes 0x3fc8fbfc,
      wordBytes 0x3fc8fc08 "ffffffff", wordBytes 0x3fcb2004,
      wordBytes 0x3fc9ba28, wordBytes 0x3fc9ba30, wordBytes 0x3fc9ba34, wordBytes 0x3fc9ba38,
      ⟨⟨0x3fc9c300, 12, true⟩, ""⟩,
      wordBytes 0x3fcdfff0 "0040cb3f", wordBytes 0x3fcb4010 "00010000",
      ⟨⟨0x3fcb3000, 8, true⟩, "7370696666730000"⟩,
      ⟨⟨0x3fcb3010, 8, true⟩, "66735f3100000000"⟩]}

def registration (b : C3.Board) (first : Bool) : Option C3.Board := do
  let b ← if first then pure b else do
    let free ← call 0x4038aaaa 0x4208dbaa b
    guard (read free.cpu 10 == 0x3fcb3000)
    pure (returned free 0)
  let dup ← call 0x4214d208 0x4208dbb4 b
  guard (read dup.cpu 10 == (if first then 0x3c1e7e98 else 0x3c1e7ea0))
  let label := if first then 0x3fcb3000 else 0x3fcb3010
  let reg ← untilPC 0x42109b04 96 (returned dup label)
  let arg := read reg.cpu 10
  guard (read reg.cpu 1 == 0x4208dbdc && arg == read reg.cpu 2 &&
    C3.load reg arg 4 == some 0x3c1e79c0 && C3.load reg (arg+4) 4 == some label &&
    C3.load reg (arg+8) 4 == some 0 && C3.load reg (arg+12) 4 == some 8)
  return reg

-- On the first label calloc(1,132) returns null. On the second label
-- esp_partition_find_first returns null. Propagate the actual return codes
-- from esp_littlefs_init through the registration wrapper. The format branch
-- and all physical writes are absent from these executable windows.
def unavailable (reg : C3.Board) (first : Bool) : Option C3.Board := do
  let b ← if first then do
    let enter ← call 0x40386ef4 0x42109934 reg
    let mutex ← call 0x4215f4b0 0x42109940 (returned enter 0)
    guard (read mutex.cpu 10 == 1)
    let leave ← call 0x40386f20 0x4210994c (returned mutex 0x3fcb5000)
    pure (returned leave 0)
  else pure reg
  let take ← call 0x4215fa32 0x4210995a b
  guard (read take.cpu 10 == 0x3fcb5000 && read take.cpu 11 == 0xffffffff)
  let part ← call 0x420c52c8 0x421099ac (returned take 1)
  guard (read part.cpu 10 == 1 && read part.cpu 11 == 0xff &&
    read part.cpu 12 == (if first then 0x3fcb3000 else 0x3fcb3010))
  let b ← if first then do
    let alloc ← call 0x4038aaae 0x421099de (returned part 0x3fcb6000)
    guard (read alloc.cpu 10 == 1 && read alloc.cpu 11 == 132)
    pure (returned alloc 0)
  else pure (returned part 0)
  let give ← call 0x4215f678 0x42109a9a b
  guard (read give.cpu 10 == 0x3fcb5000 && read give.cpu 11 == 0 &&
    read give.cpu 12 == 0 && read give.cpu 13 == 0)
  let result ← untilPC 0x4208dbdc 48 (returned give 1)
  guard (read result.cpu 10 == (if first then 0x101 else 0x105))
  return result

def mount (available : Bool) : Option C3.Board := do
  let first ← registration startup true
  let b ← if available then do
    -- Successful registration at the documented flash API boundary.
    let info ← call 0x42039e2e 0x42004e1a (returned first 0)
    let log ← call 0x42002040 0x42004e2a (returned info 128)
    pure (returned log 0)
  else do
    let noRam ← unavailable first true
    let second ← registration noRam false
    let missing ← unavailable second false
    let fat ← call 0x420c52c8 0x42004dce missing
    guard (read fat.cpu 10 == 1 && read fat.cpu 11 == 0x81 && read fat.cpu 12 == 0x3c1e7ea8)
    untilPC 0x42004e2a 12 (returned fat 0)
  guard (b.cpu.pc == 0x42004e2a && read b.cpu 2 == sp && read b.cpu 19 == 0x3fc9c000 &&
    C3.load b 0x3fc9ba18 1 == some (if available then 3 else 0) &&
    C3.load b 0x3fc9ba2c 4 == some (if available then 0x3fc8fbf4 else 0))
  return b


private theorem absent (xs : Record) (a : Nat) (insideA : inside a = true) :
    (xs.filter (fun e => !(inside e.1))).lookup a = none := by
  apply List.lookup_eq_none_iff.mpr
  intro x h
  obtain ⟨k,v⟩ := x
  simp only [bne_iff_ne]
  obtain ⟨_, outside⟩ := List.mem_filter.mp h
  intro he
  subst k
  simp [insideA] at outside

private theorem overlay (xs ys : Record) (a : Nat) (insideA : inside a = true) :
    ((xs.filter (fun e => inside e.1)) ++ ys.filter (fun e => !(inside e.1))).lookup a =
      xs.lookup a := by
  induction xs with
  | nil => exact absent ys a insideA
  | cons e xs ih =>
    obtain ⟨k,v⟩ := e
    by_cases eq : k = a
    · subst k
      simp [insideA]
    · have ne : (a == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      cases h : inside k <;> simp [List.lookup_cons,h,ne,ih]

/-- The storage model preserves every byte in the 4 KiB record. It works
for arbitrary sparse overlays including repeated writes to the same byte.
The underlying memory of these fixtures is a common zero-filled region. -/
theorem completeRecord (source cold : C3.Board) (i : Nat) (bound : i < 4096)
    (base : mappedByte source.regions (settings+i) = mappedByte cold.regions (settings+i)) :
    C3.byteAt (install cold (capture source)) (settings+i) = C3.byteAt source (settings+i) := by
  have h : inside (settings+i) = true := by simp [inside,bound]
  simp only [C3.byteAt, install, capture, overlay _ _ _ h, base]

theorem failedCommit {b old after out}
    (h : nvsSave b old false = some (after,out)) : out = old := by
  simp [nvsSave, Option.bind_eq_some_iff] at h
  grind

def seed (mounted : Bool) (generation : Nat) : Option C3.Board := do
  let b ← C3.store (blank mounted) settings 4 0x10001209
  let b ← C3.store b (settings+4) 4 generation
  let b ← C3.store b (settings+8) 4 0x0f060000
  C3.store b (settings+4088) 4 (0x65000000 + generation)

def roundTrip (writeFS readFS : Bool) (p : Nat) := do
  let m ← save (← seed writeFS 1) {} writeFS true 2 p
  let (_,obs) ← boot (blank readFS) m readFS
  return obs

def saveOne (p : Nat) := do save (← seed true 0) {} true true 1 p

def saveTwo (first : Media) (secondFS commit : Bool) (p q : Nat) := do
  let (ram,src,gen,old) ← boot (← mount secondFS) first secondFS
  guard (src == (if secondFS then 2 else 1) && gen == 1 && old == p)
  save ram first secondFS commit 2 q

def reboot (media : Media) (available : Bool) : Option (Nat × Nat × Nat) := do
  let (_,obs) ← boot (← mount available) media available
  return obs

def twoWrites (secondFS readFS commit : Bool) (p q : Nat) := do
  let first ← saveOne p
  let second ← saveTwo first secondFS commit p q
  reboot second readFS

/-- On a compiled successful file read even the existence of the NVS
record is irrelevant. This holds for every supplied record, regardless
of its generation, policy, other bytes, or holder. An invalid file may
stop the trace before the valid-settings observation. -/
theorem filePriority {cold file mounted after}
    (h : fileLoad cold file mounted = some (after,true)) (a b : Option Record) :
    boot cold ⟨file,a⟩ mounted = boot cold ⟨file,b⟩ mounted := by
  unfold boot
  simp only [h, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- When no filesystem is mounted, neither the payload nor presence of a
file can affect the boot trace. -/
theorem fallbackOnly (cold : C3.Board) (a b nv : Option Record) :
    boot cold ⟨a,nv⟩ false = boot cold ⟨b,nv⟩ false := by rfl

-- Independent expected byte overlays, including the overwritten bytes of
-- the first generation. The compiled command, timestamp, generation, size,
-- checksum and CRC stores must agree at both storage interfaces.
def bytes (off n v : Nat) : Record :=
  (List.range n).map fun i => (settings + off + i, C3.tx (v / 256^i))

def initial : Record := bytes 4088 4 0x65000000 ++ bytes 8 4 0x0f060000 ++
  bytes 4 4 0 ++ bytes 0 4 0x10001209

def updated (g p : Nat) (prior : Record) : Record :=
  bytes 4092 4 (crc g p) ++ bytes 14 2 (0x163 + 5*g + 0x399*p) ++
  bytes 2 2 4096 ++ bytes 4088 4 (0x65000000+g) ++ bytes 4 4 g ++
  bytes 0x398 1 p ++ prior

def older := updated 1 0 initial
def newer := updated 2 3 older
def oldBoth : Media := ⟨some older, some older⟩
def newBoth : Media := ⟨some newer, some newer⟩
def splitMedia : Media := ⟨some older, some newer⟩

theorem firstCommit : saveOne 0 = some oldBoth := by decide +kernel
theorem secondNVS : saveTwo oldBoth false true 0 3 = some splitMedia := by decide +kernel
theorem secondBoth : saveTwo oldBoth true true 0 3 = some newBoth := by decide +kernel

private theorem selectsFile : reboot splitMedia true = some (2,1,0) := by decide +kernel
private theorem selectsNVS : reboot splitMedia false = some (1,2,3) := by decide +kernel
private theorem selectsNewFile : reboot newBoth true = some (2,2,3) := by decide +kernel

-- The two continuations use exactly the same committed bytes. Only the
-- mount outcome on the final boot changes.
theorem mountChange : twoWrites false true true 0 3 = some (2,1,0) := by
  simp [twoWrites, firstCommit, secondNVS, selectsFile]

theorem stableFallback : twoWrites false false true 0 3 = some (1,2,3) := by
  simp [twoWrites, firstCommit, secondNVS, selectsNVS]

theorem stableFile : twoWrites true true true 0 3 = some (2,2,3) := by
  simp [twoWrites, firstCommit, secondBoth, selectsNewFile]

#print axioms completeRecord
#print axioms failedCommit
#print axioms mountChange
#print axioms stableFallback
#print axioms stableFile
#print axioms filePriority
#print axioms fallbackOnly
end TasmotaPersist
