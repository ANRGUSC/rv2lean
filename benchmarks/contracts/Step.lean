import RV2Lean.Compressed
/-! One instruction of the tool's RV32IMC reference machine (`C.machine`, decoder included) per input line. -/
open Machine.RiscV RV2Lean
def main (args : List String) : IO Unit := do
  for line in (← IO.FS.readFile args.head!).splitOn "\n" do
    if line.isEmpty then continue
    let w :: pc :: rest := (line.splitOn " ").map String.toNat! | throw <| IO.userError "bad line"
    let regs := (rest.take 32).toArray
    let mem := (rest.drop 32).map (Fin.ofNat 256)
    let b := fun i => (Fin.ofNat 256 (w / 256^i) : Byte)
    let p : C.Packet := if w % 4 = 3 then .full (b 0, b 1, b 2, b 3) else .half (b 0) (b 1)
    let s : State := {pc := pc, regs := fun r => regs.getD r.val 0, memory := mem}
    match C.machine ⟨pc, pc, [p]⟩ s with
    | none => IO.println "refused"
    | some t =>
      let rs := " ".intercalate ((List.finRange 32).map fun r => toString (Machine.RiscV.read t r))
      let d := (mem.zip t.memory).zipIdx.filterMap fun ((x, y), i) => if x = y then none else some s!"{i}:{y.val}"
      IO.println s!"{(t.trap.map toString).getD "-"}|{t.pc}|{rs}|{",".intercalate d}"
