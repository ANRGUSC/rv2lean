"""Build, audit and independently kernel-replay every C3 evaluation module."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
import subprocess
import tempfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


# Shared by the kernel audit and the evidence index.
REQUIRED = (
    "FixturePlacement.gateway",
    "FixturePlacement.emonwifi",
    "FixturePlacement.uartMethods",
    "EmonStartup.frame",
    "FixturePlacement.tasmota",
    "EmonTimer.Checked.allocations",
    "EmonStreamRoute.fixtureRanges",
    "EmonStream.batchFixtureToJSON",
    "GatewayFixtureLayout.boardsDisjoint",
    "GatewayFixtureLayout.stackAlignment",
    "GatewayFixtureLayout.rejectedCollision",
    "GatewayPublish.Returned.onlyRun",
    "GatewayOrderedDispatch.Completion.noExternalInputs",
    "TasmotaOff.dynamicLayout",
    "GatewayQueueScenario.twoDrainsFIFOAndAccounting",
    "GatewayQueueScenario.staleSecondCopyRejected",
    "GatewayFIFO.compiled_fifo",
    "GatewayPayload.bytes_fifo",
    "GatewayJSONHistory.compiledJSONFIFO",
    "GatewayJSONHistory.compiledJSONPayload",
    "GatewayDequeWitness.compiledCrossing",
    "GatewayPrefixWitness.compiledFourArms",
    "GatewayOrderedDispatch.ordered",
    "GatewayEdgeCommit.MapUpdate.compiled",
    "GatewayRelocation.rebase",
    "GatewayMobile.grow",
    "GatewayService.everyPrefix",
    "GatewayRecenter.serviceStep",
    "GatewayGuardService.everyPrefix",
    "GatewayAdmission.distanceExact",
    "GatewayAdmissionInterleave.resume",
    "GatewayScheduleWitness.compiledSchedule",
    "GatewayScheduleDispatch.compiledDispatch",
    "GatewayTwoRecords.compiledOrder",
    "GatewayTwoRecords.onlyFront",
    "GatewayPrefixes.recover",
    "GatewayPrefixes.compose",
    "GatewayPrefixes.balance",
    "GatewayPrefixes.fromSchedule",
    "GatewayPrefixes.interval",
    "GatewayPrefixes.crossCallback",
    "GatewayPrefixes.rejectSwapped",
    "FirmwareBytes.word",
    "FirmwareBytes.atIndex",
    "FirmwareObservation.pair",
    "FirmwareObservation.servicedPair",
    "EmonHistory.serialized",
    "EmonOracle.steps_sound",
    "EmonDispatch.restart",
    "EmonDispatch.increasing",
    "EmonReceive.reportsKept",
    "EmonContinuity.observe",
    "EmonContinuity.first",
    "EmonContinuity.consecutive",
    "EmonContinuity.Checked.serviced",
    "EmonResume.handoff",
    "EmonResume.throughVersionCall",
    "EmonContinuity.observeFrom",
    "EmonLoopFrame.path_leaves",
    "EmonLoopFrame.steps_sound",
    "EmonVersionTail.parserReturns",
    "EmonVersionTail.throughTail",
    "EmonVersionTail.leave",
    "EmonLoopReentry.reenters",
    "EmonLoopReentry.drains",
    "EmonLoopReentry.countsAndReturns",
    "EmonLoopReentry.acrossCalls",
    "EmonLoopReentry.Checked.follows",
    "EmonLoopReentry.Checked.serviced",
    "EmonStream.pollCorrect",
    "EmonStream.drainCorrect",
    "EmonStream.reportsCorrect",
    "EmonStream.reportsToJSON",
    "EmonStreamRoute.shortCorrect",
    "GatewayAdmission.producerCapacity",
    "GatewayAdmission.refresh",
    "GatewayAdmission.Rejected.sound",
    "GatewayAdmissionWitness.compiledGuardedService",
    "GatewayAdmissionSchedule.everyPrefix",
    "GatewayAdmissionSchedule.everyPrefixFrom",
    "GatewayAdmissionSchedule.firstOperations",
    "GatewayAdmissionRace.staleFull",
    "GatewayContent.readerWindow",
    "GatewayContent.atReader",
    "GatewayContentHeap.throughReader",
    "GatewayContentCopy.constructorReturn",
    "GatewayContentHandoff.heapTransfer",
    "GatewayContentLoops.transfer",
    "GatewayContentBytes.loopToReader",
    "GatewayExecution.compiledQueue",
    "GatewayPublishFIFO.compiled_classification",
    "GatewayPublishJoined.admitted_removed_and_failed",
    "GatewayGuard.fiveRejectionsAreDistinct",
    "Tasmota.relayOff",
    "Tasmota.invertedControl",
    "Tasmota.roundTrip",
    "Tasmota.staleFileWins",
    "TasmotaOff.Symbolic.symStep_sound",
    "TasmotaOff.Symbolic.symRun_sound",
    "TasmotaOff.Gpio.digitalWrite_to_mmio",
    "TasmotaOff.Gpio.athom_gpio_provisioning",
    "TasmotaOff.Gpio.athom_pin_lookup",
    "TasmotaOff.Gpio.athom_pinUsed_relay1",
    "TasmotaOff.Gpio.athom_pinUsed_uniqueness",
    "TasmotaOff.Drivers.dromTables_match_artifact",
    "TasmotaOff.Drivers.xdrvCall27_compiled",
    "TasmotaOff.Drivers.xdrvCall207_compiled",
    "TasmotaOff.Drivers.xsnsCall27_compiled",
    "TasmotaOff.Drivers.xdrvXsnsCall27_compiled",
    "TasmotaOff.Complete.frontDrom_match_artifact",
    "TasmotaOff.Complete.cmndPower_off_complete",
    "TasmotaOff.Complete.cmndPower_alwaysOn_override",
    "TasmotaOff.Complete.cmndPower_powerLock_override_power1",
    "TasmotaOff.Complete.cmndPower_powerLock_override_power0",
    "TasmotaOff.Complete.strcasecmp_power_all_32_cases",
    "TasmotaOff.Complete.getStateNumber_off_all_8_cases",
    "TasmotaOff.Complete.getStateNumber_all_9_synonyms",
    "TasmotaOff.Complete.showSource_boundary_sources",
    "TasmotaOff.Complete.executeCommand_off_complete",
    "TasmotaOff.Entry.entry_exists",
    "TasmotaOff.Entry.executeCommand_witness",
    "TasmotaOff.Complete.executeCommand_aligned_zero_unaligned",
    "TasmotaOff.command",
    "TasmotaOff.callbackEffects",
    "TasmotaOff.stateTokenCases",
    "TasmotaPersist.Matrix.saveDecision",
    "TasmotaOff.anyAdditionalRegions",
    "TasmotaPersist.completeRecord",
    "TasmotaPersist.filePriority",
    "TasmotaPersist.failedCommit",
    "TasmotaPersist.mountChange",
    "TasmotaPersist.stableFallback",
    "TasmotaPersist.stableFile",
    "TasmotaPersist.latestRefuted",
    "TasmotaPersist.Matrix.policyMatrix",
    "TasmotaPersist.Matrix.latestPolicyIff",
    "TasmotaPersist.sameCommittedBytes",
    "TasmotaPersist.OpenFailure.staleFile",
    "TasmotaPersist.OpenFailure.latestIff",
    "TasmotaPersist.OpenFailure.mountedRefuted",
    "TasmotaPersist.OpenFailure.bothWritten",
    "TasmotaPersist.Heap.openRefused",
    "TasmotaPersist.Heap.requests659",
    "TasmotaPersist.Heap.granted",
    "TasmotaPersist.Heap.everyOpen",
    "TasmotaPersist.Heap.refusedSave",
    "TasmotaPersist.Heap.staleFile",
    "TasmotaPersist.Heap.latestIff",
    "TasmotaPersist.Heap.fragmentedRefuted",
    "TasmotaPersist.Heap.fragmentedWitness",
    "TasmotaPersist.Heap.onlyLookups",
    "EmonStream.readArrayRequest",
    "EmonStream.readArrayReturn",
    "EmonStream.loopTailCorrect",
    "EmonStartup.configured",
    "EmonStream.anyPartition",
    "EmonStream.batchCorrect",
    "EmonStream.batchToJSON",
    "EmonStream.chunkIndependent",
    "EmonStream.allChunksToJSON",
    "EmonStreamRoute.voltage",
    "EmonStreamRoute.power",
    "EmonStreamRoute.energy",
    "EmonStreamScalar.unsignedToPublication",
    "EmonBinary32.normalized",
    "EmonBinary32.publish",
    "EmonBinary32.boundaries",
    "EmonRestartReading.compiledReading",
    "EmonTimer.compiledRefresh",
    "EmonEntry.compiledFromCaller",
    "EmonEntry.supportedObservation",
    "EmonEntry.Examples.serviced",
    "EmonTimer.Checked.nonvacuous",
    "EmonBinary.restartDecision",
    "EmonBinary.requestAndCallback",
    "EmonChannel.registeredForwarding",
    "EmonChannel.roundedIntegerWitness",
)


def modules() -> list[str]:
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    lib = next(lib for lib in config["lean_lib"] if lib["name"] == "Firmware")
    names = sorted(lib["roots"])
    sources = sorted(p.stem for p in (ROOT / lib["srcDir"]).glob("*.lean"))
    if not names or names != sources or any(not name.isalnum() for name in names):
        raise ValueError(f"Firmware roots must match the Lean sources: {sources}")
    return names


def audit(names: list[str]) -> str:
    imports = "".join(f"import {name}\n" for name in names)
    roots = ", ".join("`" + name for name in names)
    return imports + """import Lean
open Lean

-- Scope by source module so private declarations and unexpected namespaces
-- cannot evade the allowlist. Inspect every theorem's transitive dependencies.
set_option maxHeartbeats 48000000 in
run_meta do
  let sources : List Name := [""" + roots + """]
  let required := [""" + ", ".join("``" + name for name in REQUIRED) + """]
  let env ← getEnv
  let names := env.header.moduleNames
  let mut checked : Nat := 0
  let mut seen := #[]
  let mut found : Array Name := #[]
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := names[idx.toNat]!
    unless sources.contains mod do continue
    unless seen.contains mod do seen := seen.push mod
    if let .axiomInfo _ := ci then throwError "Unexpected axiom {name} in {mod}"
    unless ci.isTheorem do continue
    for ax in (← collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {mod} theorem {name}"
    if required.contains name then found := found.push name
    checked := checked + 1
  for name in required do
    unless found.contains name do throwError "Missing required theorem {name}"
  for mod in sources do
    unless seen.contains mod do throwError "Audit missed {mod}"
  if checked == 0 then throwError "No firmware theorems found"
  logInfo m!"Checked transitive dependencies of {checked} theorems in {seen.size} modules"
"""


def replay_batches(names: list[str]) -> list[list[str]]:
    """Bound peak memory per process and make long kernel checks visible in CI."""
    large = {"TasmotaMatrix", "TasmotaOffCheckpoints", "EmonStreamRoute",
             "TasmotaOffComplete", "TasmotaOffDrivers", "TasmotaOffEntry", "TasmotaHeapFailure"}
    batches = [[name] for name in names if name in large]
    rest = [name for name in names if name not in large]
    batches.extend(rest[i:i+8] for i in range(0, len(rest), 8))
    return batches


def lean_environment() -> dict[str, str]:
    """Limit glibc heap fragmentation on large proofs and preserve caller overrides."""
    return {"MALLOC_ARENA_MAX": "1", **os.environ, "LEAN_NUM_THREADS": "1"}


def main() -> None:
    names = modules()
    jobs = int(os.environ.get("RV2LEAN_REPLAY_JOBS", "1"))
    if jobs not in (1, 2, 3):
        raise ValueError("RV2LEAN_REPLAY_JOBS must be 1, 2 or 3")
    env = lean_environment()

    def run(*args: str) -> None:
        subprocess.run(["lake", *args], cwd=ROOT, env=env, check=True)

    # Keep the large instruction replays out of each other's peak memory.
    for target in ("TasmotaOffEntry", "TasmotaOffWitness", "EmonStreamRoute", "TasmotaMatrix",
                   "TasmotaHeapFailure"):
        run("build", target)
    run("build", "Firmware")
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "FirmwareAudit.lean"
        file.write_text(audit(names))
        run("env", "lean", "-DwarningAsError=true", str(file))

    def replay(batch: list[str]) -> None:
        print("Kernel replay:", ", ".join(batch), flush=True)
        run("env", "leanchecker", "--verbose", *batch)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        # Consume all results so subprocess failures propagate to the caller.
        for _ in pool.map(replay, replay_batches(names)):
            pass


if __name__ == "__main__":
    main()
