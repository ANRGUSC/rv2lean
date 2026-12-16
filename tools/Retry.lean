import Lean.Elab.Frontend

/-! Check variants of one generated file with Lean's incremental frontend.
Only reuse snapshots inside this invocation, with the very same imports,
options and module name. Every successful variant must elaborate completely. -/
open Lean Lean.Elab

unsafe def main (args : List String) : IO UInt32 := do
  let some first := args.head? | return 1
  let source ← IO.FS.readFile first
  let ctx := Parser.mkInputContext source first
  let (header, ps, msgs) ← Parser.parseHeader ctx
  let opts := ({} : Options).setBool `warningAsError true |>.setBool `Elab.async false
  enableInitializersExecution
  let (env, log) ← processHeader header opts msgs ctx (trustLevel := 0) (mainModule := `Candidate)
  for m in log.toList do IO.eprintln (← m.toString)
  if log.hasErrors then return 1
  let start := Command.mkState env log opts
  let mut prev := none
  for path in args, i in [:args.length] do
    let input ← IO.FS.readFile path
    let current := Parser.mkInputContext input first
    let (_, parser, errors) ← Parser.parseHeader current
    if errors.hasErrors || ps.pos != parser.pos ||
        String.Pos.Raw.extract source 0 ps.pos != String.Pos.Raw.extract input 0 parser.pos then return 1
    let out ← IO.processCommandsIncrementally current ps start prev
    let messages := out.commandState.messages
    if !messages.hasErrors then
      IO.println s!"verified {i}"
      return 0
    let mut rejected := false
    for m in messages.toList do
      IO.eprintln (← m.toString)
      if (← m.toString).contains "is false" then rejected := true
    if !rejected then return 1
    prev := some out
  return 2
