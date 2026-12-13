import Machine.RiscV.Decode.Decode
open Machine.RiscV

def main (args : List String) : IO Unit := do
  for word in args do
    let some w := word.toNat? | throw <| IO.userError "not a word"
    match decode w with
    | none => IO.println "illegal"
    | some i => IO.println ((repr i).pretty 10000)
