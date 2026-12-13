import Examples
open Machine.RiscV RV2Lean

def select : String → Image × (Nat → Nat → State → Outcome)
  | "c_mix" => (CMix.image, CMix.lifted)
  | "rust_mix" => (RustMix.image, RustMix.lifted)
  | "c_bigger" => (CBigger.image, CBigger.lifted)
  | "rust_bigger" => (RustBigger.image, RustBigger.lifted)
  | "c_square_n" => (CSquareN.image, CSquareN.lifted)
  | "rust_square_n" => (RustSquareN.image, RustSquareN.lifted)
  | "c_nested" => (CNested.image, CNested.lifted)
  | "c_bump" => (CBump.image, CBump.lifted)
  | "c_caller" => (CCaller.image, CCaller.lifted)
  | _ => (⟨0, 0, []⟩, fun _ _ s => .outside s)

def main (args : List String) : IO Unit := do
  let contents ← IO.FS.readFile args.head!
  for line in contents.splitOn "\n" do
    if line.isEmpty then continue
    let tag :: nums := line.splitOn " " | throw <| IO.userError "bad row"
    let x :: y :: z :: data := nums.map String.toNat! | throw <| IO.userError "bad arguments"
    let (rom, run) := select tag
    let m := data.map fun b => Fin.ofNat 256 b
    let s : State := enter rom.entry x y z {
      pc := 0
      regs := fun r => if r = 2 then 32 else 0
      memory := m }
    let .returned t := run 0 4096 s | throw <| IO.userError s!"no return for {line}"
    unless frame t == frame s && t.pc == 0 && !t.trap.isSome do
      throw <| IO.userError s!"bad post-state for {line}"
    IO.println <| String.intercalate " " (toString (Machine.RiscV.read t 10) :: t.memory.map (toString ·.val))
