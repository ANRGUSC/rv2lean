import Advanced
open Machine.RiscV RV2Lean

private def status : Outcome → Nat
  | .returned _ => 0
  | .fault _ => 1
  | .outside _ => 2
  | .exhausted _ => 3

private def s := Application.fresh CMix.image.entry 2 3 7 []
example : status (CMix.lifted 0 2 s) = 3 := by decide +kernel
example : status (CMix.lifted 0 3 s) = 0 := by decide +kernel
example : status (CMix.lifted 0 5 {s with pc := 4}) = 2 := by decide +kernel
example : status (CMix.lifted 0 5 {s with pc := 0x80010002}) = 2 := by decide +kernel
example : status (CMix.lifted 0 5 {s with pc := 0, trap := some 1}) = 1 := by decide +kernel
example : status (CMix.lifted 0 5 {s with halted := true}) = 1 := by decide +kernel

private def evalOp (i : Instr) (x y : Nat) :=
  (exec i (Application.fresh 4 x y 0 [])).map (fun t => Machine.RiscV.read t 10)

example : evalOp (.div 10 10 11) 0x80000000 0xffffffff = some 0x80000000 := by decide +kernel
example : evalOp (.divu 10 10 11) 23 0 = some 0xffffffff := by decide +kernel
example : evalOp (.rem 10 10 11) 0x80000000 0 = some 0x80000000 := by decide +kernel
example : evalOp (.rem 10 10 11) 0xfffffffb 2 = some 0xffffffff := by decide +kernel
example : evalOp (.sll 10 10 11) 3 33 = some 6 := by decide +kernel
example : evalOp (.mulh 10 10 11) 0xffffffff 2 = some 0xffffffff := by decide +kernel
