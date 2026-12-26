import Lean
import RV2Lean.ReachedRun
import CC2Lean
/-! Run an imported function on concrete inputs and judge each run by its contract.

    contract-replay Module Namespace ContractModule Contract base.bin cases.txt all|intended

The certified `image` of the generated module runs under `C.Reached.run`, whose `run_correct` says that it ends
like `drive (C.Reached.dispatch image)` in the same state. Every 64 steps the registers are tabulated and the
access log is dropped, which changes no register, byte or exit. `intended` skips inputs outside `pre`. -/
open Lean Machine.RiscV RV2Lean
def hexd (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
def hexv (s : String) : Nat := s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0
def unhex (s : String) : Array UInt8 := Id.run do
  let v := s.toUTF8; let d := fun (c : UInt8) => if c < 58 then c - 48 else c - 87
  let mut a := #[]
  for i in [0:v.size / 2] do a := a.push (d v[2*i]! * 16 + d v[2*i+1]!)
  return a
def field (s : String) : List String := if s = "-" then [] else s.splitOn ","
def tidy (s : State) : State :=
  let a := Array.ofFn (fun i : Fin 32 => s.regs i)
  {s with regs := fun r => a.getD r.val 0, events := []}
/-- Exit and steps used, counted in blocks of 64. -/
partial def go (code : C.Reached.Code) (stop : Nat) (n : Nat) (s : C.Reached.Fast) : String × C.Reached.Fast × Nat :=
  if n > 40000000 then ("exhausted", s, n) else
  match C.Reached.run code stop 64 s with
  | (.returned, t) => ("return", t, n + 64)
  | (.exhausted, t) => go code stop (n + 64) ⟨tidy t.core, t.ram⟩
  | (.fault, t) => (s!"trap {t.core.trap.getD 99}", t, n + 64)
  | (.outside, t) => ("outside", t, n + 64)
def put (m : Array Byte) (a : Nat) (b : Array UInt8) : Array Byte := Id.run do
  let mut m := m
  for i in [0:b.size] do m := m.set! (a + i) (Fin.ofNat 256 b[i]!.toNat)
  return m
unsafe def main (args : List String) : IO Unit := do
  let [mod, ns, cmod, cname, basef, casef, which] := args | throw <| IO.userError "usage"
  initSearchPath (← findSysroot)
  let imports := #[{module := mod.toName}] ++ (if cmod = "-" then #[] else #[{module := cmod.toName}])
  let e ← importModules imports {} (loadExts := false)
  let get (α : Type) (n : String) : IO α := IO.ofExcept (e.evalConst α {} n.toName)
  let image ← get C.Reached.Code (ns ++ ".image")
  let entry ← get Nat (ns ++ ".entry")
  let con ← if cmod = "-" then pure ⟨fun _ => true, fun _ _ => true⟩ else get CC2Lean.Contract cname
  let base := (← IO.FS.readBinFile basef).toList.toArray.map fun b => (Fin.ofNat 256 b.toNat : Byte)
  let h ← IO.getStdout
  for line in (← IO.FS.readFile casef).splitOn "\n" do
    if line.isEmpty then continue
    let [stop, wide, regs, stack, scal, addr, regions] := line.splitOn " " | throw <| IO.userError "bad case"
    let regs := (field regs).map hexv |>.toArray
    let addr := (field addr).map hexv; let regions := (field regions).map (fun r => if r = "." then #[] else unhex r)
    let i : CC2Lean.In := ⟨(field scal).map fun v => BitVec.ofNat 64 (hexv v), regions.map fun r => r.toList.map fun b => BitVec.ofNat 8 b.toNat⟩
    if which = "intended" && !con.pre i then
      h.putStrLn "outside pre"; continue
    let mut m := put base (regs[2]!) (if stack = "-" then #[] else unhex stack)
    for (a, r) in addr.zip regions do m := put m a r
    let s : State := {pc := entry, regs := fun r => regs.getD r.val 0, memory := []}
    let (x, f, n) := go image (hexv stop) 0 ⟨s, m⟩
    let t := f.core
    let w := hexv wide
    let after := f.ram
    let ret := (Machine.RiscV.read t 10 + 2^32 * Machine.RiscV.read t 11) % 256^w
    let o : CC2Lean.Out := ⟨BitVec.ofNat 64 ret, (addr.zip regions).map fun (a, r) => (List.range r.size).map fun j => BitVec.ofNat 8 (after[a+j]!).val⟩
    let mut d := #[]
    for j in [0:m.size] do
      if after[j]! ≠ m[j]! then d := d.push s!"{j}:{after[j]!.val}"
    let rs := ",".intercalate ((List.finRange 32).map fun r => toString (Machine.RiscV.read t r))
    h.putStrLn s!"{x}|{n}|{t.pc}|{rs}|{after.size}|{",".intercalate d.toList}|{con.pre i}|{con.post i o}"
