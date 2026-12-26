#!/usr/bin/env python3
"""Rebuild the firmware record, the proof audit and the manifest in one command.

    regenerate.py PAIRS                              run everything on this machine
    regenerate.py --record JSON --log LOG            import a finished firmware run

PAIRS holds gateway, tasmota and emonwifi, each with firmware.elf and firmware.bin.
LOG is the standard error of tools/firmware_evaluation.py for the same run. The
checkout must be clean and committed, because the results are bound to HEAD.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import freeze

ROOT = freeze.ROOT
ENV = {"MALLOC_ARENA_MAX": "1", "LEAN_NUM_THREADS": "1", "RV2LEAN_REPLAY_JOBS": "1", **os.environ}


def run(*args: str) -> str:
    print("+", *args, file=sys.stderr, flush=True)
    r = subprocess.run(args, cwd=ROOT, env=ENV, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        sys.exit(r.stdout[-4000:] + f"\nfailed: {' '.join(args)}")
    return r.stdout


def one(pattern: str, log: str) -> re.Match:
    found = list(re.finditer(pattern, log))
    freeze.require(len(found) == 1, f"expected one line for {pattern}, found {len(found)}")
    return found[0]


def firmware_audit(record: bytes, log: str) -> dict:
    checked = one(r"Checked transitive dependencies of (\d+) theorems in (\d+) modules", log)
    tests = one(r"(?m)^Ran (\d+) tests in .*\n\n(OK.*)$", log)
    freeze.require(tests[2] == "OK", f"the firmware tests did not all run: {tests[2]}")
    return {"evidence_sha256": hashlib.sha256(record).hexdigest(), "theorems": int(checked[1]),
            "modules": int(checked[2]), "tests": int(tests[1])}


def library_audit() -> dict:
    run("lake", "build")
    log = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    found = one(r"Checked (\d+) theorems\. Transitive axioms \[(.*?)\]", log)
    return {"theorems": int(found[1]), "axioms": sorted(found[2].split(", "))}


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("pairs", type=Path, nargs="?")
    p.add_argument("--record", type=Path)
    p.add_argument("--log", type=Path)
    a = p.parse_args()
    if bool(a.pairs) == bool(a.record) or bool(a.record) != bool(a.log):
        p.error("give PAIRS, or both --record and --log")
    try:
        dirty = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no", "--", ".",
                                         ":!" + freeze.OWN], cwd=ROOT, text=True)
        freeze.require(not dirty, "commit or drop these changes first:\n" + dirty)
        if a.pairs:
            print("+ tools/firmware_evaluation.py", file=sys.stderr, flush=True)
            build = ROOT / "build"
            build.mkdir(exist_ok=True)
            with (build / "firmware-evidence.log").open("w+") as log:
                r = subprocess.run([sys.executable, "tools/firmware_evaluation.py", str(a.pairs.resolve())],
                                   cwd=ROOT, env=ENV, stdout=subprocess.PIPE, stderr=log)
                log.seek(0)
                record, messages = r.stdout, log.read()
            freeze.require(not r.returncode, "firmware evaluation failed, see build/firmware-evidence.log")
        else:
            record, messages = a.record.read_bytes(), a.log.read_text()
        json.loads(record)
        audit = {"schema": 1,
                 "lean": one(r"version ([0-9.]+)", run("lake", "env", "lean", "--version"))[1],
                 "firmware": firmware_audit(record, messages), "library": library_audit()}
        outputs = [ROOT / p for p in (freeze.FIRMWARE, freeze.AUDIT, freeze.MANIFEST)]
        before = {p: p.read_bytes() if p.exists() else None for p in outputs}
        try:
            outputs[0].write_bytes(record)
            outputs[1].write_text(json.dumps(audit, indent=1) + "\n")
            outputs[2].write_text(freeze.text(freeze.build(ROOT, "HEAD")))
        except BaseException:
            for p, data in before.items():
                p.unlink(missing_ok=True) if data is None else p.write_bytes(data)
            raise
    except (freeze.Mismatch, KeyError, OSError, ValueError) as error:
        sys.exit(f"regeneration rejected: {error}")
    print(f"firmware record SHA-256 {audit['firmware']['evidence_sha256']}")


if __name__ == "__main__":
    main()
