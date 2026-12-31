import Lean
open Lean
/-! Reviewer's fault planter: writes a changed copy of a compiled proof module, without any check. Not for merging. -/
def countUp := `RV2Lean.Contract.count_up
def fillN := `RV2Lean.Contract.fill
def uses (n : Name) (e : Expr) : Bool := (e.find? (·.isConstOf n)).isSome
/-- In a summary, the statement of the induction says that the loop fills another place. -/
def shift (e : Expr) : Expr := e.replace fun x =>
  if x.isAppOf countUp then
    let a := x.getAppArgs
    some (mkAppN x.getAppFn (a.set! 0 (a[0]!.replace fun y =>
      if y.isAppOf fillN then let b := y.getAppArgs; some (mkAppN y.getAppFn (b.set! 0 (mkNatLit 7777))) else none)))
  else none
/-- In a summary, the statement of the induction speaks of the first 1 and not of the first 0. -/
def other (e : Expr) : Expr := e.replace fun x =>
  if x.isAppOf countUp then
    let a := x.getAppArgs
    some (mkAppN x.getAppFn (a.set! 0 (a[0]!.replace fun y =>
      if y.isAppOfArity ``List.idxOf 4 then let b := y.getAppArgs; some (mkAppN y.getAppFn (b.set! 2 (toExpr (1 : BitVec 8)))) else none)))
  else none
def idxNe := `RV2Lean.Contract.idx_ne
def idxLe := `RV2Lean.Contract.idx_le
/-- The lemma about a byte that is 0 in the place of the one about a byte that is not. -/
def lemma' (e : Expr) : Expr := e.replace fun x => if x.isConstOf idxNe then some (mkConst idxLe) else none
def setV (c : ConstantInfo) (v : Expr) : ConstantInfo := match c with
  | .thmInfo t => .thmInfo {t with value := v} | c => c
def setT (c : ConstantInfo) (v : Expr) : ConstantInfo := match c with
  | .thmInfo t => .thmInfo {t with type := v} | c => c
def val (c : ConstantInfo) : Expr := match c with | .thmInfo t => t.value | _ => default
def main : List String → IO UInt32
  | [src, dst, name, how] => do
    initSearchPath (← findSysroot)
    let (d, _) ← readModuleData src
    let mut cs := d.constants
    let thms := (List.range cs.size).filter fun k => cs[k]! matches .thmInfo _
    let loops := thms.filter fun k => uses countUp (val cs[k]!)
    let parts := thms.filter fun k => (cs[k]!.name.toString.splitOn "part").length > 1
    IO.println s!"with idx_ne {(thms.filter fun k => uses idxNe (val cs[k]!)).length} theorems {thms.length} parts {parts.length} with an induction {loops.length}"
    let mid := parts[parts.length / 2]!
    match how with
    | "same" => pure ()
    | "shift" =>
      let some k := loops.find? fun k => shift (val cs[k]!) != val cs[k]! | IO.println "nothing to change"; return 1
      cs := cs.set! k (setV cs[k]! (shift (val cs[k]!)))
    | "first" =>
      let some k := loops.find? fun k => other (val cs[k]!) != val cs[k]! | IO.println "nothing to change"; return 1
      cs := cs.set! k (setV cs[k]! (other (val cs[k]!)))
    | "lemma" =>
      let some k := thms.find? fun k => uses idxNe (val cs[k]!) | IO.println "nothing to change"; return 1
      cs := cs.set! k (setV cs[k]! (lemma' (val cs[k]!)))
    | "false" => cs := cs.set! mid (setT cs[mid]! (mkConst ``False))
    | "swap" =>
      let some k := parts.find? fun k => cs[k]!.type != cs[mid]!.type | return 1
      cs := cs.set! mid (setV cs[mid]! (val cs[k]!))
    | "sorry" => cs := cs.set! mid (setV cs[mid]! (mkApp2 (mkConst ``sorryAx [levelZero]) cs[mid]!.type (mkConst ``Bool.true)))
    | _ => return 2
    saveModuleData dst (.mkSimple name) {d with constants := cs}
    return 0
  | _ => return 2
