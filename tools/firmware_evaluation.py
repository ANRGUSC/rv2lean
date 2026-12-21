"""Replay the three original development pairs. Output JSON only after every gate succeeds."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from check_firmware import ROOT, modules
from firmware_preflight import preflight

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


def manifest() -> dict[str, str]:
    """Include the specification, proof sources, loaders and the pinned toolchain."""
    inputs = [ROOT / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "requirements.txt",
        "vendor/SHA256SUMS", "RV2Lean.lean",
    )]
    for folder, ext in (("RV2Lean", "lean"), ("vendor", "lean"), ("tools", "py"),
                        ("benchmarks/firmware-c3", "lean")):
        inputs.extend((ROOT / folder).rglob("*." + ext))
    inputs.extend(DIRECTORY / name for name in ("FIRST_TOUCH.md", "candidates.json",
                  "config/emonwifi-energy-adapter.yaml"))
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(inputs)}


def inputs(directory: Path, name: str) -> tuple[Path, Path]:
    return directory / name / "firmware.elf", directory / name / "firmware.bin"


def bind(directory: Path, name: str) -> dict:
    elf, app = inputs(directory, name)
    result = preflight(elf.read_bytes(), app.read_bytes())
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
    return {"preflight": result, "checks": evidence}


def compare(actual: dict, prior: dict) -> None:
    # Compare serialized values so e.g. changing zero to false is rejected.
    if json.dumps(prior, sort_keys=True) != json.dumps(actual, sort_keys=True):
        raise ValueError("stale or altered development report")


def evaluate(directory: Path, prior: dict | None) -> dict:
    files = manifest()
    names = modules()
    if prior is not None:
        compare(files, prior.get("sources"))
    for name in CASES:
        for path in inputs(directory, name):
            if not path.is_file():
                raise ValueError(f"missing paired input {path}")
    environment = {**os.environ, "LEAN_NUM_THREADS": "2",
                   "RV2LEAN_GATEWAY_PAIR": str(directory / "gateway"),
                   "RV2LEAN_TASMOTA_PAIR": str(directory / "tasmota"),
                   "RV2LEAN_EMON_PAIR": str(directory / "emonwifi")}
    for cmd in (["tools/check_firmware.py"],
                ["-m", "unittest", "discover", "-s", "tests", "-p", "test_firmware_*.py"]):
        subprocess.run([sys.executable, *cmd], cwd=ROOT, env=environment, stdout=sys.stderr, check=True)
    result = {"schema": 1, "gate": "development-image-and-proof-replay",
              "application_guarantees_closed": 0,
              "development": {claim: "path-restricted" for claims in CASES.values() for claim in claims},
              "held_out": {claim: "unattempted" for claims in CASES.values() for claim in claims},
              "specification": "benchmarks/firmware-c3/FIRST_TOUCH.md",
              "sources": files, "modules": names,
              "images": {name: bind(directory, name) for name in CASES}}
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
