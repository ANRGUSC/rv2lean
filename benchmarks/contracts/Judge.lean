import Lean.Replay
/-!
Judges one compiled theorem of `prove-contract`, in a process of its own.

`contract-judge ID`, with `LEAN_PATH` naming this project's library and the work folder, reads `MeetsID`, `ContractID` and `ExpectedID`.
`contract-judge ID refuted` reads `RefutesID` in place of `MeetsID` and judges the one theorem `refuted`, the negation of `meets`.

A contract is a Lean file, and a Lean file can change what later text means. So modules are read as plain
constants here. No initialiser runs, and no notation, macro or option takes part. Then

1. only Lean's modules, this project's and the three named ones may be loaded,
2. Lean's kernel checks every constant of the three modules again, on top of the library alone,
3. `target` must be the one of `ExpectedID`, which was written from the ELF file and never saw the contract,
4. `meets` and `inhabited` must state exactly the general claim about that target and the contract, or `refuted` its exact negation,
5. their axioms are collected here, and only the three standard ones pass,
6. for `meets`, `ExpectedID` also proves the class of its own `target` by `classOf`: `unconditional`, `startData` if the target assumes the start
   values of exactly the writable sections, which `ExpectedID` lists from the ELF file, or `conditional` for any other choice. The kernel has checked
   that proof with the rest, and by step 3 it is about the target of the theorem.

Exit code 0 and `accepted CLASS` (`accepted` for a refutation), or 1 and a reason. The idea is the one of CortexM2Lean's CheckMain.
-/
open Lean

partial def axiomsOf (env : Kernel.Environment) (c : Name) : IO (List Name) := do
  let mut seen : NameHashSet := {}
  let mut todo := #[c]
  let mut out := []
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| .userError s!"unknown constant {n}"
    if ci matches .axiomInfo _ then out := n :: out
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
    if let .inductInfo i := ci then todo := todo ++ i.ctors
  return out

def fail {α} (why : String) : IO α := throw <| .userError why

/-- `c` rests on the three standard axioms at most. -/
def standard (env : Kernel.Environment) (c : Name) : IO Unit := do
  for a in ← axiomsOf env c do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do fail s!"{c} uses the axiom {a}"

def judge (id : String) (refuted : Bool) : IO String := do
  let meets := .mkSimple s!"{if refuted then "Refutes" else "Meets"}{id}"; let contract := .mkSimple s!"Contract{id}"; let expected := .mkSimple s!"Expected{id}"
  initSearchPath (← findSysroot)
  let library : Array Import := #[{ module := `RV2Lean.ContractLeaf }, { module := `RV2Lean.ContractWitness }, { module := `CC2Lean }] ++
    (if refuted then #[{ module := `RV2Lean.ContractRefute }] else #[{ module := `RV2Lean.ContractStart }])
  let base ← importModules library {}
  let all ← importModules (library ++ #[{ module := contract }, { module := expected }, { module := meets }]) {}
  let known : NameHashSet := base.header.moduleNames.foldl (·.insert ·) {}
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut home : NameMap Name := {}
  for m in all.header.moduleNames, d in all.header.moduleData do
    if known.contains m then continue
    unless [meets, contract, expected].contains m do fail s!"module {m} doesn't belong here"
    for c in d.constants do
      new := new.insert c.name c
      home := home.insert c.name m
  let env ← base.toKernelEnv.replay new
  let mine := `RV2Lean ++ meets; let theirs := `RV2Lean ++ expected; let con := Name.mkSimple id ++ `contract
  let value (m c : Name) : IO Expr := do
    unless home.find? c == some m do fail s!"{c} isn't from {m}"
    let some (.defnInfo v) := env.find? c | fail s!"{c} is no definition"
    return v.value
  -- The expected text in terms of the module's own names.
  let own (e : Expr) := e.replace fun
    | .const n _ => if n == theirs ++ `code then some (mkConst (mine ++ `code)) else if n == theirs ++ `target then some (mkConst (mine ++ `target)) else none
    | _ => none
  for c in [`code, `target] do
    unless (← value meets (mine ++ c)) == own (← value expected (theirs ++ c)) do fail s!"{c} differs from the ELF file"
  discard <| value contract con
  for t in (if refuted then [`refuted] else [`meets, `inhabited]) do
    let name := mine ++ t
    unless home.find? name == some meets do fail s!"{name} isn't from {meets}"
    let some (.thmInfo i) := env.find? name | fail s!"{name} is no theorem"
    let claim := (own (← value expected (theirs ++ t))).beta #[mkConst con]
    unless i.levelParams.isEmpty && i.type == claim do fail s!"{name} claims something else"
    standard env name
  if refuted then return "accepted"
  let k := theirs ++ `klass
  for c in [`writable, `sections] do discard <| value expected (theirs ++ c)
  unless home.find? k == some expected do fail s!"{k} isn't from {expected}"
  let some (.thmInfo i) := env.find? k | fail s!"{k} is no theorem"
  let cls := `RV2Lean.Contract.Class
  let claim (c : Name) := mkApp3 (mkConst ``Eq [1]) (mkConst cls)
    (mkApp3 (mkConst `RV2Lean.Contract.classOf) (mkConst (theirs ++ `writable)) (mkConst (theirs ++ `sections)) (mkConst (theirs ++ `target))) (mkConst (cls ++ c))
  let some c := [`unconditional, `startData, `conditional].find? (i.type == claim ·) | fail s!"{k} claims something else"
  unless i.levelParams.isEmpty do fail s!"{k} claims something else"
  standard env k
  return s!"accepted {c}"

def main : List String → IO UInt32
  | [id] => do
    try IO.println (← judge id false); return 0
    catch e => IO.println s!"refused: {e}"; return 1
  | [id, "refuted"] => do
    try IO.println (← judge id true); return 0
    catch e => IO.println s!"refused: {e}"; return 1
  | _ => do IO.println "usage: contract-judge ID [refuted]"; return 2
