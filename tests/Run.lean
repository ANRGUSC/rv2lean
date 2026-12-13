import Examples
open Machine.RiscV RV2Lean

def select : String → Nat × (Nat → Nat → State → Outcome)
  | "c_mix" => (CMix.image.entry, CMix.lifted)
  | "rust_mix" => (RustMix.image.entry, RustMix.lifted)
  | "c_bigger" => (CBigger.image.entry, CBigger.lifted)
  | "rust_bigger" => (RustBigger.image.entry, RustBigger.lifted)
  | "c_square_n" => (CSquareN.image.entry, CSquareN.lifted)
  | "rust_square_n" => (RustSquareN.image.entry, RustSquareN.lifted)
  | "c_nested" => (CNested.image.entry, CNested.lifted)
  | "c_bump" => (CBump.image.entry, CBump.lifted)
  | "c_caller" => (CCaller.image.entry, CCaller.lifted)
  | "imc_c_mix" => (IMCCMix.image.entry, IMCCMix.lifted)
  | "imc_rust_mix" => (IMCRustMix.image.entry, IMCRustMix.lifted)
  | "imc_c_bigger" => (IMCCBigger.image.entry, IMCCBigger.lifted)
  | "imc_rust_bigger" => (IMCRustBigger.image.entry, IMCRustBigger.lifted)
  | "imc_c_square_n" => (IMCCSquareN.image.entry, IMCCSquareN.lifted)
  | "imc_rust_square_n" => (IMCRustSquareN.image.entry, IMCRustSquareN.lifted)
  | "imc_c_nested" => (IMCCNested.image.entry, IMCCNested.lifted)
  | "imc_c_bump" => (IMCCBump.image.entry, IMCCBump.lifted)
  | "imc_c_caller" => (IMCCCaller.image.entry, IMCCCaller.lifted)
  | _ => (0, fun _ _ s => .outside s)

def main (args : List String) : IO Unit := do
  let contents ← IO.FS.readFile args.head!
  for line in contents.splitOn "\n" do
    if line.isEmpty then continue
    let tag :: nums := line.splitOn " " | throw <| IO.userError "bad row"
    let x :: y :: z :: data := nums.map String.toNat! | throw <| IO.userError "bad arguments"
    let (pc, run) := select tag
    let m := data.map fun b => Fin.ofNat 256 b
    let s : State := enter pc x y z {
      pc := 0
      regs := fun r => if r = 2 then 32 else 0
      memory := m }
    let .returned t := run 0 4096 s | throw <| IO.userError s!"no return for {line}"
    unless frame t == frame s && t.pc == 0 && !t.trap.isSome do
      throw <| IO.userError s!"bad post-state for {line}"
    IO.println <| String.intercalate " " (toString (Machine.RiscV.read t 10) :: t.memory.map (toString ·.val))
