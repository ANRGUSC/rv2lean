import EmonBinary
import EmonStreamWindows
import GatewayPopCommit

/-!
Machine-code paths use only windows bound by firmware_emon.py and firmware_stream.py. A path step
is an actual fetched C3 instruction. No arbitrary arithmetic, memory or
external call transitions are part of this relation.
-/
namespace EmonRestartCPU
open RV2Lean Machine.RiscV EmonWindows
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

inductive Allowed : C.Image → Prop where
  | decimal : Allowed number
  | caller : Allowed readCount
  | check : Allowed compareCount
  | retry : Allowed EmonStreamWindows.retryTest
  | request : Allowed requestVersion
  | version : Allowed sendVersion
  | pause : Allowed isPaused
  | byte : Allowed writeByte
  | cb : Allowed callback
  | command : Allowed sendCommand
  | prefix : Allowed matchPrefix
  | short : Allowed shortLine
  | cmp : Allowed strncmp
  | parser : Allowed chooseParser

inductive Path : C3.Board → C3.Board → Prop where
  | stop {b} : Path b b
  | one {b c code} : Allowed code → C3.step code b .run = some c → Path b c
  | seq {a b c} : Path a b → Path b c → Path a c

def live (b : C3.Board) := (!b.cpu.halted && b.cpu.trap.isNone) = true

structure Point (b : C3.Board) (pc : Nat) : Prop where
  site : b.cpu.pc = pc
  ready : live b

def reg (b : C3.Board) (rd : Reg) (v pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu rd v with pc}}

def atPC (b : C3.Board) (pc : Nat) : C3.Board :=
  {b with cpu := {b.cpu with pc}}

def get (b : C3.Board) (rd : Reg) (v p n pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu rd v with pc, events := b.cpu.events ++ [.load p n]}}

def put (b : C3.Board) (p n v pc : Nat) : C3.Board :=
  {b with
    cpu := {b.cpu with pc, events := b.cpu.events ++ [.store p n v]}
    writes := ((List.range n).map fun i => (p+i, C3.tx (v / 256^i))) ++ b.writes}

theorem go {b c : C3.Board} {pc : Nat} (pt : Point b pc)
    {im : C.Image} (allow : Allowed im) (w : Nat) (i : Instr)
    (range : (im.base ≤ pc && pc < modulus && pc%2 == 0) = true)
    (ins : C3.fetch im.text (pc-im.base) = some (w,i))
    (effect : C3.execute b w i = some c) : Path b c := by
  apply Path.one allow
  rw [C3Segments.step_from_fetch im b w i pt.ready (by rw [pt.site]; exact range)
    (by rw [pt.site]; exact ins)]
  exact effect

theorem Point.clean {b pc} (pt : Point b pc) : b.cpu.trap = none := by
  have := pt.ready
  cases h : b.cpu.trap <;> simp_all [live]

theorem regRead {b : C3.Board} {rd : Reg} {v pc : Nat} (nz : rd ≠ 0) (hv : v < modulus) :
    read (reg b rd v pc).cpu rd = v := by
  simp [reg, Machine.RiscV.read, write, nz, mask, Nat.mod_eq_of_lt hv]

theorem getRead {b : C3.Board} {rd : Reg} {v p n pc : Nat} (nz : rd ≠ 0) (hv : v < modulus) :
    read (get b rd v p n pc).cpu rd = v := by
  simp [get, Machine.RiscV.read, write, nz, mask, Nat.mod_eq_of_lt hv]

theorem addrZero {b : C3.Board} {rd : Reg} {v : Nat} (h : read b.cpu rd = v)
    (hv : v < 2147483648) : addr b.cpu rd 0 = v := by
  rw [addr,h]
  change (((if v%4294967296 < 2147483648 then ((v%4294967296 : Nat) : Int)
    else ((v%4294967296 : Nat) : Int) - 4294967296) + 0) % 4294967296).toNat = _
  split <;> omega

theorem addiSmall {v : Nat} {d : Int} {out : Nat} (hv : v < 2147483648)
    (ho : out < 4294967296) (eq : ((v : Int)+d) = out) :
    unsigned (signed32 v + d) = out := by
  change (((if v%4294967296 < 2147483648 then ((v%4294967296 : Nat) : Int)
    else ((v%4294967296 : Nat) : Int) - 4294967296) + d) % 4294967296).toNat = _
  split <;> omega

theorem loadFour {b : C3.Board} {rd rs : Reg} {d : Int} {v p pc w : Nat}
    (ad : addr b.cpu rs d = p) (mem : C3.load b p 4 = some v) (up : mask (b.cpu.pc+w) = pc) :
    C3.execute b w (.lw rd rs d) = some (get b rd v p 4 pc) := by
  by_cases h : rd = 0 <;> simp [C3.execute, C3.readMem, ad, mem, get, write, h, C.fall, up]

theorem loadOne {b : C3.Board} {rd rs : Reg} {d : Int} {v p pc w : Nat}
    (ad : addr b.cpu rs d = p) (mem : C3.load b p 1 = some v) (up : mask (b.cpu.pc+w) = pc) :
    C3.execute b w (.lbu rd rs d) = some (get b rd v p 1 pc) := by
  by_cases h : rd = 0 <;> simp [C3.execute, C3.readMem, ad, mem, get, write, h, C.fall, up]

theorem storeFour {b : C3.Board} {r x : Reg} {d : Int} {v p pc w : Nat}
    (ad : addr b.cpu r d = p) (val : read b.cpu x = v)
    (u : p ≠ 0x60000000) (mem : C3.mapped b p 4 true = true)
    (up : mask (b.cpu.pc+w) = pc) :
    C3.execute b w (.sw r x d) = some (put b p 4 v pc) := by
  simp [C3.execute, C3.writeMem, ad, val, C3.store, u, mem, guard, put, C.fall, up]

theorem word {b : C3.Board} {v p pc : Nat} (mem : C3.mapped b p 4 true = true)
    (hv : v < modulus) : C3.load (put b p 4 v pc) p 4 = some v :=
  GatewayPopCommit.loadWord (b := b) rfl rfl mem hv

theorem away {b : C3.Board} {v p pc a n : Nat} (dis : a+n ≤ p ∨ p+4 ≤ a) :
    C3.load (put b p 4 v pc) a n = C3.load b a n :=
  GatewayPopCommit.loadAway (b := b) (out := put b p 4 v pc) (p := p) (value := v) rfl rfl a n dis

end EmonRestartCPU
