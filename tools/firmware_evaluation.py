"""Replay the three original development pairs. Output JSON only after every gate succeeds."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from check_firmware import REQUIRED, ROOT, modules
from firmware_preflight import preflight
import firmware_layout

DIRECTORY = ROOT / "benchmarks" / "firmware-c3"
CASES = {
    "gateway": ("GW-ORDER", "GW-ACCOUNT"),
    "tasmota": ("TS-OFF", "TS-PERSIST"),
    "emonwifi": ("EM-CHANNEL", "EM-RESTART"),
}
CHECKS = {
    "gateway": ("firmware_gateway_replay", "firmware_gateway_publish"),
    "tasmota": ("firmware_tasmota", "firmware_off", "firmware_persist"),
    "emonwifi": ("firmware_emon", "firmware_stream"),
}


# Explicit scope decisions, independent of a successful build. Each
# claim must cite declarations required by the transitive dependency audit.
# A new verdict needs a new review and an explicit change to this allowlist.
ASSESSMENTS = {
    "GW-ORDER": (
        "conditional", ["GatewayAdmissionSchedule.everyPrefixFrom", "GatewayContent.readerWindow",
                        "GatewayContentHeap.throughReader", "GatewayContentBytes.loopToReader",
                        "GatewayRecenter.serviceStep", "GatewayScheduleWitness.compiledSchedule",
                        "GatewayScheduleDispatch.compiledDispatch", "GatewayTwoRecords.compiledOrder",
                        "GatewayTwoRecords.onlyFront"],
        "Ordered removals and classified attempts for represented schedules. "
        "Complete serializer, allocation, copy, parser and caller correspondence remains open."),
    "GW-ACCOUNT": (
        "conditional", ["GatewayAdmissionSchedule.everyPrefixFrom", "GatewayAdmission.Rejected.sound",
                        "GatewayAdmissionSchedule.firstOperations", "GatewayAdmissionInterleave.resume",
                        "GatewayScheduleDispatch.compiledDispatch",
                        "GatewayAdmissionWitness.compiledGuardedService", "GatewayAdmissionRace.staleFull",
                        "GatewayPrefixes.interval", "GatewayPrefixes.crossCallback"],
        "Prefix conservation assumes coherent sampling, mutex and task correspondence, "
        "live storage frames and coverage of every intervening runtime path."),
    "TS-OFF": (
        "path-restricted", ["TasmotaOff.command", "TasmotaOff.anyAdditionalRegions",
                            "TasmotaOff.callbackEffects", "TasmotaOff.stateTokenCases",
                            "TasmotaOff.Drivers.xdrvXsnsCall27_compiled",
                            "TasmotaOff.Drivers.xdrvCall207_compiled",
                            "TasmotaOff.Gpio.digitalWrite_to_mmio",
                            "TasmotaOff.Complete.executeCommand_off_complete",
                            "TasmotaOff.Complete.executeCommand_aligned_zero_unaligned",
                            "TasmotaOff.Entry.entry_exists", "TasmotaOff.Entry.executeCommand_witness"],
        "Ten command and source pairs from the command buffer through the compiled driver and sensor "
        "callbacks to exactly one GPIO register store, for both relay states and polarities, five policies "
        "and two energy drivers. Eight case variants at token recognition. "
        "Modeled service calls, reachability of the entry state from boot, an unaligned load, "
        "other spellings and sources, scheduling and interrupts remain open."),
    # Maintainer decision, 2026-12-23. An NVS-only commit is a successful
    # durable write under the frozen claim.
    "TS-PERSIST": (
        "disproved-in-model", ["TasmotaPersist.latestRefuted", "TasmotaPersist.OpenFailure.mountedRefuted",
                               "TasmotaPersist.OpenFailure.staleFile", "TasmotaPersist.OpenFailure.bothWritten",
                               "TasmotaPersist.Heap.fragmentedRefuted", "TasmotaPersist.Heap.staleFile",
                               "TasmotaPersist.sameCommittedBytes", "TasmotaPersist.failedCommit",
                               "TasmotaPersist.completeRecord", "TasmotaPersist.Matrix.latestPolicyIff",
                               "TasmotaPersist.Matrix.saveDecision"],
        "The storage model refutes the claim. After a skipped file save and a successful NVS commit, "
        "boot can select the older file, with or without a change of mount state. "
        "In the linked open path one refused 659-byte allocation skips the file save. "
        "Occurrence on a device is not shown. If both saves succeed, the checked cases select the new policy. "
        "Omitted setup code and the storage contracts remain unvalidated."),
    "EM-CHANNEL": (
        "path-restricted", ["EmonStream.batchFixtureToJSON", "EmonStream.batchToJSON", "EmonStreamRoute.voltage",
                            "EmonStream.reportsToJSON", "EmonStreamRoute.shortCorrect",
                            "EmonStreamRoute.power", "EmonStreamRoute.energy",
                            "EmonStreamScalar.unsignedToPublication", "EmonBinary32.publish"],
        "Finite UART report sequences through JSON entry and unsigned publication use driver and ROM contracts. "
        "General JSON parsing, all numeric forms and unique routing remain open."),
    "EM-RESTART": (
        "conditional", ["EmonStartup.configured", "EmonTimer.compiledRefresh",
                        "EmonTimer.Checked.nonvacuous", "EmonEntry.compiledFromCaller",
                        "EmonEntry.supportedObservation", "EmonEntry.Examples.serviced",
                        "EmonHistory.serialized", "FirmwareObservation.pair",
                        "FirmwareObservation.servicedPair", "EmonContinuity.consecutive",
                        "EmonResume.handoff", "EmonResume.throughVersionCall",
                        "EmonLoopReentry.acrossCalls", "EmonLoopReentry.Checked.serviced"],
        "Two supported records with a positive nonincreasing count, either MSG prefix, and serviced UART emission. "
        "Requires active input, initialized memory, logger ABI and scheduler capture contracts. "
        "Interference between calls of loop() and linked runtime correspondence remain open."),
}


# A disproof is accepted only for these claims and only while every listed
# refutation is cited and audited.
REFUTATIONS = {
    "TS-PERSIST": {"TasmotaPersist.latestRefuted", "TasmotaPersist.OpenFailure.mountedRefuted"},
}


def reviewed_claims() -> dict:
    expected = [key for claims in CASES.values() for key in claims]
    if len(expected) != len(set(expected)) or set(expected) != ASSESSMENTS.keys():
        raise ValueError("each frozen claim must have exactly one assessment")
    result = {}
    for claim in expected:
        status, proofs, scope = ASSESSMENTS[claim]
        disproved = status == "disproved-in-model" and claim in REFUTATIONS
        if not (disproved or status in ("conditional", "path-restricted")) or not scope.strip():
            raise ValueError(f"unreviewed verdict or empty scope for {claim}")
        if disproved and not REFUTATIONS[claim] <= set(proofs):
            raise ValueError(f"disproof without its refutation theorems for {claim}")
        if not proofs or set(proofs) - set(REQUIRED):
            raise ValueError(f"missing required audit target for {claim}")
        result[claim] = {"status": status, "theorems": proofs, "scope": scope}
    return result


def manifest() -> dict[str, str]:
    """Include the specification, proof sources, loaders and the pinned toolchain."""
    inputs = [ROOT / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "requirements.txt",
        "vendor/SHA256SUMS", "RV2Lean.lean", "tools/TasmotaOffProposer.lean",
        "tests/EmonBinary32Probe.lean",
    )]
    for folder, ext in (("RV2Lean", "lean"), ("vendor", "lean"), ("tools", "py"),
                        ("benchmarks/firmware-c3", "lean")):
        inputs.extend((ROOT / folder).rglob("*." + ext))
    inputs.extend((ROOT / "tests").glob("test_firmware_*.py"))
    inputs.extend(DIRECTORY / name for name in ("FIRST_TOUCH.md", "candidates.json",
                  "config/emonwifi-energy-adapter.yaml"))
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(inputs)}


def inputs(directory: Path, name: str) -> tuple[Path, Path]:
    return directory / name / "firmware.elf", directory / name / "firmware.bin"


def bind(directory: Path, name: str) -> dict:
    elf, app = inputs(directory, name)
    raw = elf.read_bytes()
    binary = app.read_bytes()
    result = preflight(raw, binary)
    start = firmware_layout.heap_start(raw)
    identity = (result["elf_sha256"], result["app_sha256"])
    evidence = {}
    for check in CHECKS[name]:
        cmd = [sys.executable, str(ROOT / "tools" / (check + ".py")), str(elf), str(app)]
        if name == "gateway":
            cmd.append("--require-original")
        output = subprocess.check_output(cmd, cwd=ROOT, text=True)
        report = json.loads(output)
        if (report["elf_sha256"], report["app_sha256"]) != identity:
            raise ValueError(f"{name} changed during {check}")
        evidence[check] = report
    record = {"preflight": result, "checks": evidence, "heap_start": hex(start)}
    if name in firmware_layout.OBJECTS:
        record["linked_storage"] = firmware_layout.linked_storage(
            name, raw, binary, int(result["entry"], 16))
    return record


def compare(actual: dict, prior: dict) -> None:
    # Compare serialized values so e.g. changing zero to false is rejected.
    if json.dumps(prior, sort_keys=True) != json.dumps(actual, sort_keys=True):
        raise ValueError("stale or altered development report")


def evaluate(directory: Path, prior: dict | None) -> dict:
    files = manifest()
    names = modules()
    assessments = reviewed_claims()
    if prior is not None:
        compare(files, prior.get("sources"))
    for name in CASES:
        for path in inputs(directory, name):
            if not path.is_file():
                raise ValueError(f"missing paired input {path}")
    environment = {**os.environ, "LEAN_NUM_THREADS": "1",
                   "RV2LEAN_GATEWAY_PAIR": str(directory / "gateway"),
                   "RV2LEAN_TASMOTA_PAIR": str(directory / "tasmota"),
                   "RV2LEAN_EMON_PAIR": str(directory / "emonwifi")}
    for cmd in (["tools/check_firmware.py"],
                ["-m", "unittest", "discover", "-s", "tests", "-p", "test_firmware_*.py"]):
        subprocess.run([sys.executable, *cmd], cwd=ROOT, env=environment, stdout=sys.stderr, check=True)
    result = {"schema": 2, "gate": "development-image-and-proof-replay",
              "application_guarantees_closed": sum(a["status"] == "closed" for a in assessments.values()),
              "development": {key: a["status"] for key, a in assessments.items()},
              "assessments": assessments,
              "held_out": {claim: "unattempted" for claims in CASES.values() for claim in claims},
              "specification": "benchmarks/firmware-c3/FIRST_TOUCH.md",
              "sources": files, "modules": names,
              "images": {name: bind(directory, name) for name in CASES}}
    firmware_layout.check(
        {name: int(image["heap_start"], 16) for name, image in result["images"].items()},
        (DIRECTORY / "FirmwareHeap.lean").read_bytes())
    if manifest() != files:
        raise ValueError("proof or evaluation sources changed during replay")
    if prior is not None:
        compare(result, prior)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path, help="directory with gateway, tasmota and emonwifi subdirectories")
    parser.add_argument("--replay", type=Path, help="require exact equality with a previous JSON report")
    args = parser.parse_args()
    try:
        prior = json.loads(args.replay.read_text()) if args.replay else None
        if args.replay and not isinstance(prior, dict):
            raise ValueError("invalid prior report")
        result = evaluate(args.pairs.resolve(), prior)
    except (ValueError, OSError, subprocess.CalledProcessError, KeyError) as exc:
        parser.exit(2, f"development replay rejected: {exc}\n")
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
