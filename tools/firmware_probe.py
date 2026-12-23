"""Measure bounded first-pass RV2Lean closure of chosen firmware entry symbols.

This does not assert an application guarantee: even a successful probe is a
state correspondence theorem for the selected extent, not certified caller,
environment, termination or application behavior.
"""
import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile
from firmware import Symbols
from firmware_preflight import preflight

ROOT = Path(__file__).resolve().parents[1]


def select_names(raw, targets):
    """Match exact ELF names or an explicitly requested literal name fragment."""
    symbols = Symbols(ELFFile(BytesIO(raw)))
    result = []
    for target in targets:
        matches = (sorted(name for name in symbols.names if target[1:] in name)
                   if target.startswith("~") and len(target) > 1
                   else ([target] if target in symbols.names else []))
        # Record missing and ambiguous symbols rather than selecting a fallback.
        result.append((target, matches))
    return result


def measure(raw, app, targets, seconds, run=subprocess.run):
    identity = preflight(raw, app)
    attempts = []
    with TemporaryDirectory(prefix="rv2lean-firmware-") as directory:
        work = Path(directory)
        elf, binfile = work / "app.elf", work / "app.bin"
        elf.write_bytes(raw)
        binfile.write_bytes(app)
        for i, (target, matches) in enumerate(select_names(raw, targets)):
            attempt = {"target": target, "matches": matches, "scope": "state-only"}
            attempts.append(attempt)
            if not matches:
                attempt["status"] = "symbol_not_found"
                continue
            if len(matches) != 1:
                attempt["status"] = "ambiguous_symbol"
                continue
            src, report = work / f"FirmwareProbe{i}.lean", work / f"Probe{i}.json"
            args = [sys.executable, str(ROOT / "tools" / "lift.py"), str(elf),
                    str(src), "--symbol", matches[0], "--state-only", "--esp32-c3",
                    "--idf-app", str(binfile), "--report", str(report)]
            started = monotonic()
            try:
                p = run(args, cwd=ROOT, capture_output=True, text=True, timeout=seconds)
            except subprocess.TimeoutExpired:
                attempt.update(status="timeout", seconds=round(monotonic() - started, 3))
                continue
            except OSError as exc:
                attempt.update(status="execution_error", diagnostic=str(exc).replace(directory, "<scratch>"))
                continue
            attempt["seconds"] = round(monotonic() - started, 3)
            attempt["returncode"] = p.returncode
            attempt["diagnostic"] = (p.stderr or p.stdout)[-2500:].replace(directory, "<scratch>").strip()
            if p.returncode or not report.is_file() or not src.is_file():
                attempt["status"] = "rejected_or_unavailable"
                continue
            try:
                proof = json.loads(report.read_text())
            except (OSError, ValueError):
                attempt["status"] = "invalid_report"
                continue
            image = proof.get("idf") if isinstance(proof, dict) else None
            if (not isinstance(image, dict) or proof.get("sha256") != identity["elf_sha256"] or
                    image.get("sha256") != identity["app_sha256"] or
                    proof.get("certificate") != "whole state only"):
                attempt["status"] = "invalid_report"
                continue
            attempt.update(status="checked_state_only", selected=proof.get("selection"),
                           selected_code_sha256=image.get("selected_sha256"),
                           generated_lean_sha256=sha256(src.read_bytes()).hexdigest())
    return {"schema": 1, "elf_sha256": identity["elf_sha256"],
            "app_sha256": identity["app_sha256"], "application_guarantees_closed": 0,
            "attempts": attempts}


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("app_bin", type=Path)
    p.add_argument("--symbol", action="append", required=True,
                   help="exact ELF name; prefix ~ for a unique literal name fragment")
    p.add_argument("--seconds", type=int, default=180, help="timeout per named extent")
    args = p.parse_args(argv)
    if args.seconds <= 0:
        p.error("--seconds must be positive")
    try:
        matrix = measure(args.elf.read_bytes(), args.app_bin.read_bytes(), args.symbol, args.seconds)
    except (OSError, ValueError, ELFError) as e:
        p.exit(2, f"firmware probe rejected: {e}\n")
    print(json.dumps(matrix, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
