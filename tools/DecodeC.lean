import RV2Lean.Compressed
open Machine.RiscV RV2Lean

def main (args : List String) : IO Unit := do
  for word in args do
    let some w := word.toNat? | throw <| IO.userError "not an instruction"
    match (if w % 4 = 3 then decode w else C.decode16 w) with
    | none => IO.println "illegal"
    | some i => IO.println ((repr i).pretty 10000)
