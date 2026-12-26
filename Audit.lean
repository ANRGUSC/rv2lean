import RV2Lean.Portfolio
import RV2Lean.Widen
import RV2Lean.Link
import RV2Lean.Windows
import RV2Lean.Observation
import RV2Lean.Counted
import RV2Lean.Indexed
import RV2Lean.ReachedRun
import RV2Lean.Admission
import Lean
import RV2Lean.Wire
import RV2Lean.ESP32C3
import RV2Lean.Caller
import RV2Lean.JoinedReturn
import RV2Lean.ContractLeaf
import RV2Lean.ContractWitness
import Advanced
open Lean

-- Inspect transitive kernel dependencies of all theorems in project namespaces.
set_option maxHeartbeats 8000000 in
run_meta do
  let mustExist := [``RV2Lean.Contract.Meets.of_run, ``RV2Lean.Contract.Room.entry, ``RV2Lean.Flow.Layout.admitted_iff, ``RV2Lean.Flow.Layout.admitted_inputs_iff,
    ``RV2Lean.Flow.Layout.Cert.observable_total, ``RV2Lean.Flow.Arm.retain, ``RV2Lean.Flow.Arm.strict,
    ``RV2Lean.Flow.Arm.correct, ``RV2Lean.Flow.Arm.frame_union, ``RV2Lean.Flow.Layout.Cert.domain_frame,
    ``RV2Lean.EveryCaller.total, ``RV2Lean.EveryCaller.correct, ``RV2Lean.Caller.of_image, ``RV2Lean.strays,
    ``RV2Lean.Return.every_caller, ``RV2Lean.Return.leaf_every_caller, ``RV2Lean.Flow.Arm.kept_every_caller,
    ``RV2Lean.Return.listed, ``RV2Lean.Return.sparseListed, ``RV2Lean.Return.cListed,
    ``RV2Lean.Covers.step, ``RV2Lean.Flow.invariant, ``RV2Lean.Flow.Sound.iter, ``RV2Lean.Flow.Sound.seq,
    ``RV2Lean.Flow.Layout.strict, ``RV2Lean.Flow.Layout.preserve, ``RV2Lean.machine_at, ``RV2Lean.Flow.Layout.fill_safe, ``RV2Lean.Flow.Layout.counted, ``RV2Lean.Flow.Layout.fold_safe, ``RV2Lean.Flow.Layout.copy_safe,
    ``RV2Lean.Flow.Layout.Matches.forward, ``RV2Lean.Flow.Layout.Matches.assemble,
    ``RV2Lean.Sparse.Loaded.overlay_total, ``RV2Lean.Sparse.total_of_steps,
    ``RV2Lean.Flow.Layout.Cert.result_bytes, ``RV2Lean.Flow.Layout.Cert.result_word, ``RV2Lean.Flow.Layout.Pattern.entry,
    ``RV2Lean.Flow.Layout.Matches.paged, ``RV2Lean.Flow.Layout.Banks.read_record,
    ``RV2Lean.Flow.Layout.Windows.inhabited, ``RV2Lean.Flow.Layout.Windows.exact_store,
    ``RV2Lean.Sparse.Linked.atI, ``RV2Lean.Sparse.Tree.atI, ``RV2Lean.Sparse.Tree.member, ``RV2Lean.Sparse.Tree.ordered,
    ``RV2Lean.C.Reached.specialize, ``RV2Lean.C.Reached.Closed.step, ``RV2Lean.C.Reached.pair,
    ``RV2Lean.C.Reached.indirect, ``RV2Lean.C.Reached.outside, ``RV2Lean.C.Reached.Loaded.returned, ``RV2Lean.C.Reached.run_correct,
    ``RV2Lean.Sparse.specialize, ``RV2Lean.Sparse.atI, ``RV2Lean.Sparse.Loaded.of_check, ``RV2Lean.Sparse.Loaded.step,
    ``RV2Lean.Sparse.Loaded.returned, ``RV2Lean.Sparse.Loaded.total,
    ``RV2Lean.Flow.Sound.returns, ``RV2Lean.Flow.Domain.total, ``RV2Lean.Flow.Layout.Cert.total,
    ``RV2Lean.Flow.Layout.Cert.result_frame, ``RV2Lean.Flow.Layout.Cert.result_known,
    ``RV2Lean.Flow.Layout.entry_inputs, ``RV2Lean.Flow.Layout.inhabited,
    ``RV2Lean.Flow.Effect.keep,
    ``RV2Lean.Flow.Sound.blocked, ``RV2Lean.Flow.Layout.Pattern.inhabited,
    ``RV2Lean.Flow.Layout.Pattern.fetch, ``RV2Lean.Flow.Layout.entry_observed,
    ``RV2Lean.Flow.Component.atI, ``RV2Lean.Flow.Contract.apply, ``RV2Lean.Flow.Sound.indirect, ``RV2Lean.Flow.Sound.select, ``RV2Lean.Flow.Layout.Matches.merge,
    ``RV2Lean.Flow.Layout.entry_observe, ``RV2Lean.Flow.Layout.observed_inhabited,
    ``RV2Lean.Stride.frame, ``RV2Lean.Stride.of_spans,
    ``RV2Lean.Reduction.frame, ``RV2Lean.Reduction.congr,
    ``RV2Lean.byCutpointsWF, ``RV2Lean.byCutpoints,
    ``RV2Lean.StackSlot.restore, ``RV2Lean.StackSlot.outside, ``RV2Lean.StackSlot.disjoint,
    ``RV2Lean.StackSlot.of_fits, ``RV2Lean.StackSlot.frame, ``CCaller.call_in_bounds, ``IMCCCaller.call_in_bounds,
    ``RV2Lean.Stride.Pair.frame, ``RV2Lean.Stride.Pair.of_spans, ``RV2Lean.Stride.map_agreement,
    ``RV2Lean.Protocol.Wire.refines, ``RV2Lean.Protocol.Wire.agreement, ``RV2Lean.Protocol.Wire.sessions,
    ``RV2Lean.Protocol.Wire.commits_iff, ``RV2Lean.Protocol.Wire.converges,
    ``RV2Lean.Protocol.across_time, ``RV2Lean.Protocol.convergence, ``RV2Lean.Protocol.permanent_loss,
    ``RV2Lean.C3.interrupt_return, ``RV2Lean.C3.write_protected, ``RV2Lean.C3.fifo_effect,
    ``RV2Lean.Protocol.agreement, ``RV2Lean.Protocol.unanimous,
    ``RV2Lean.Protocol.progress_after_start, ``RV2Lean.Protocol.no_progress_under_loss,
    ``Application.nested_all, ``Application.calls, ``Application.array_spec,
    ``CNested.scalar_correct, ``IMCCNested.scalar_correct, ``CCaller.call_correct, ``IMCCCaller.call_correct,
    ``Application.imc_square, ``CBump.array_correct, ``IMCCBump.array_correct, ``Application.imc_mix, ``Application.imc_bigger,
    ``IMCCBigger.correspondence,
    ``IMCCBump.correspondence,
    ``IMCCCaller.correspondence,
    ``IMCCMix.correspondence,
    ``IMCCNested.correspondence,
    ``IMCCSquareN.correspondence,
    ``IMCRustBigger.correspondence,
    ``IMCRustMix.correspondence,
    ``IMCRustSquareN.correspondence,
    ``Application.both_mix, ``Application.both_bigger, ``Application.both_square,
    ``CMix.correspondence, ``RustMix.correspondence, ``CBigger.correspondence,
    ``RustBigger.correspondence, ``CSquareN.correspondence, ``RustSquareN.correspondence,
    ``CBump.correspondence, ``CCaller.correspondence, ``CNested.correspondence,
    ``Application.call_square, ``Application.bump_slice, ``Application.bump_invalid, ``Application.nested_example]
  let roots := [`IMCCBigger, `IMCCBump, `IMCCCaller, `IMCCMix, `IMCCNested, `IMCCSquareN, `IMCRustBigger, `IMCRustMix, `IMCRustSquareN,
    `Application, `CMix, `RustMix, `CBigger, `RustBigger, `CSquareN,
                `RustSquareN, `CBump, `CCaller, `CNested, `RV2Lean, `Spec]
  let mut done := #[]
  let mut used := #[]
  for (name, ci) in (← getEnv).constants.toList do
    if !roots.contains name.getRoot then continue
    if let .axiomInfo _ := ci then throwError "Unexpected declaration {name}"
    unless ci.isTheorem do continue
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"
      if !used.contains ax then used := used.push ax
    done := done.push name
  for name in mustExist do
    unless done.contains name do throwError "Audit missed {name}"
  logInfo m!"Checked {done.size} theorems. Transitive axioms {used}"
