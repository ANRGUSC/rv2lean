"""Build, audit and independently kernel-replay every C3 evaluation module."""
from __future__ import annotations

import os
import subprocess
import tempfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


# Shared by the kernel audit and the evidence index.
REQUIRED = (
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
    "GatewayAdmission.producerCapacity",
    "GatewayAdmission.refresh",
    "GatewayAdmission.Rejected.sound",
    "GatewayAdmissionWitness.compiledGuardedService",
    "GatewayAdmissionSchedule.everyPrefix",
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
    "TasmotaOff.command",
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


def main() -> None:
    names = modules()
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}

    def run(*args: str) -> None:
        subprocess.run(["lake", *args], cwd=ROOT, env=env, check=True)

    # Keep the large instruction replays out of each other's peak memory.
    for target in ("TasmotaOffWitness", "EmonStreamRoute", "TasmotaMatrix"):
        run("build", target)
    run("build", "Firmware")
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "FirmwareAudit.lean"
        file.write_text(audit(names))
        run("env", "lean", "-DwarningAsError=true", str(file))
    run("env", "leanchecker", "--verbose", *names)


if __name__ == "__main__":
    main()
