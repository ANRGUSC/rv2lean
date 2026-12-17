import Lean.Elab.Frontend

/-! Recheck independent generated modules with a single import environment.
    No command state, definitions, or messages flow from one file to another.
    The only permitted differences in the header are leading line comments. -/
open Lean Lean.Elab

private def imports (s : String) (pos : String.Pos.Raw) : String :=
  String.intercalate "\n" (((String.Pos.Raw.extract s 0 pos).splitOn "\n").dropWhile
    (fun line => line.startsWith "--"))

-- The Lean frontend needs to initialize imports before parsing commands.
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let some first := args.head? | return 1
  let source ← IO.FS.readFile first
  let ctx := Parser.mkInputContext source first
  let (header, ps, msgs) ← Parser.parseHeader ctx
  let key := imports source ps.pos
  let opts := ({} : Options).setBool `warningAsError true |>.setBool `Elab.async false
  enableInitializersExecution
  let (env, log) ← processHeader header opts msgs ctx (trustLevel := 0) (mainModule := `Candidate)
  for m in log.toList do IO.eprintln (← m.toString)
  if log.hasErrors then return 1
  for path in args, i in [:args.length] do
    let start ← IO.monoMsNow
    let input ← IO.FS.readFile path
    let current := Parser.mkInputContext input path
    let (_, parser, errors) ← Parser.parseHeader current
    if errors.hasErrors || imports input parser.pos != key then
      IO.eprintln s!"different imports or header errors in {path}"
      return 1
    let out ← IO.processCommands current parser (Command.mkState env log opts)
    if out.commandState.messages.hasErrors then
      for m in out.commandState.messages.toList do IO.eprintln (← m.toString)
      return 1
    IO.println s!"verified {i} {(← IO.monoMsNow) - start}"
  return 0
