"""Inspect linked RV32 images and check scalar postconditions using the bundled lifter."""
import argparse
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, NamedTemporaryFile

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile

from firmware import Symbols

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = "result == max(a0, a1)"


def inventory(raw):
    """Only prefilter function boundaries. The proof pipeline rechecks the ELF."""
    elf = ELFFile(BytesIO(raw))
    if not (elf.elfclass == 32 and elf.little_endian and elf["e_machine"] == "EM_RISCV"
            and elf["e_type"] == "ET_EXEC" and elf["e_flags"] in (0, 1)):
        raise ValueError("expected a linked little-endian RV32IM[C] ILP32 ELF")
    step = 2 if elf["e_flags"] else 4
    rx = [(s["p_vaddr"], s["p_vaddr"] + s["p_filesz"]) for s in elf.iter_segments()
          if s["p_type"] == "PT_LOAD" and s["p_flags"] == 5
          and s["p_offset"] + s["p_filesz"] <= len(raw)]
    rows = []
    for name, locations in sorted(Symbols(elf).names.items()):
        for pc, size in sorted(locations):
            if not name or not size or not pc:
                status = "missing_extent_or_name"
            elif len(locations) != 1:
                status = "ambiguous"
            elif pc % step or size % step:
                status = "misaligned"
            elif not any(start <= pc and pc + size <= end for start, end in rx):
                status = "outside_rx"
            else:
                status = "candidate"
            rows.append(dict(name=name, address=hex(pc), size=size, status=status))
    return rows


def annotation(source, symbol):
    matches = []
    for number, line in enumerate(source.splitlines(), 1):
        if re.match(r"\s*//@\s*rv2lean\b", line):
            match = re.fullmatch(r"\s*//@\s*rv2lean\s+([^:\s]+)\s*:\s*(.+)", line)
            if not match:
                raise ValueError(f"malformed rv2lean annotation on line {number}")
            if match[1] == symbol:
                matches.append(match[2].strip())
    if len(matches) != 1:
        raise ValueError(f"expected one //@ rv2lean {symbol}: EXPR annotation, found {len(matches)}")
    return matches[0]


def predicate(expr):
    """Translate a deliberately small grammar. No unchecked text passes through to Lean."""
    registers = {"a0": "(mask x)", "a1": "(mask y)", "a2": "(mask z)"}
    ops = {"==": "=", "!=": "≠", ">=": "≥", "<=": "≤", ">": ">", "<": "<"}
    clauses = []
    for term in expr.split("&&"):
        match = re.fullmatch(r"\s*result\s*(==|!=|>=|<=|>|<)\s*(.+?)\s*", term)
        if not match:
            raise ValueError(f"expected result OP VALUE, for example {EXAMPLE}")
        op, value = match.groups()
        pair = re.fullmatch(r"(max|min)\(\s*(a[012])\s*,\s*(a[012])\s*\)", value)
        if value in registers:
            rhs = registers[value]
        elif re.fullmatch("[0-9]{1,10}", value) and int(value) < 2**32:
            rhs = str(int(value))
        elif pair:
            rhs = f"({pair[1]} {registers[pair[2]]} {registers[pair[3]]})"
        else:
            raise ValueError("expected a0, a1, a2, uint32 literal or min/max of two registers")
        clauses.append(f"(result {ops[op]} {rhs})")
    return " ∧ ".join(clauses)


def theorem(prop, compressed):
    correct = "C.Correct" if compressed else "Correct"
    return f"""
open Machine.RiscV RV2Lean
namespace ContractCheck
theorem postcondition (x y z : Nat) (s : State) :
    ∃ result : Nat, {correct} image (enter image.entry x y z s) result ∧
      ({prop}) := by
  refine ⟨scalar x y z, scalar_correct x y z s, ?_⟩
  unfold scalar
  first
  | omega
  | split <;> omega
end ContractCheck
"""


def invoke(command):
    proc = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    if proc.returncode:
        log = (proc.stdout + "\n" + proc.stderr).strip()
        raise RuntimeError(log[-2000:] or f"exited with status {proc.returncode}")


def check(image, symbol, work, prop=None, compressed=False):
    """Only a successful fresh invocation can return a checked certificate."""
    path = work / "ContractCheck.lean"
    path.unlink(missing_ok=True)
    invoke([sys.executable, str(ROOT / "tools/lift.py"), str(image), str(path),
            "--symbol=" + symbol, "--require-scalar"])
    code = path.read_text()
    if prop is not None:
        if "theorem scalar_correct (x y z : Nat)" not in code:
            raise RuntimeError("this contract profile requires a three-register scalar summary")
        code += theorem(prop, compressed)
        path.write_text(code)
        invoke(["lake", "env", "lean", "-DwarningAsError=true", str(path)])
    return code


def publish(path, text):
    """Replace a destination atomically, without modifying its hard link peers."""
    with NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as out:
        tmp = Path(out.name)
        try:
            out.write(text)
            out.close()
            tmp.replace(path)
        finally:
            tmp.unlink(missing_ok=True)


def doctor(prepare):
    print("Python", sys.version.split()[0])
    print("Lean pin", (ROOT / "lean-toolchain").read_text().strip())
    if not shutil.which("lake"):
        raise ValueError("install Elan and put lake on PATH, then retry rv2lean doctor --prepare")
    subprocess.run(["lake", "env", "lean", "--version"], cwd=ROOT, check=True)
    if prepare:
        subprocess.run(["lake", "build", "RV2Lean.Layout"], cwd=ROOT, check=True)


def examine(args, report):
    raw = args.elf.read_bytes()
    report.update(sha256=sha256(raw).hexdigest())
    rows = inventory(raw)
    if args.action == "scan":
        report.update(functions=rows, status="inventory")
        if not rows:
            report.update(hint="No STT_FUNC entries. Supply the unstripped linked ELF.")
        if not args.check_scalar:
            report["counts"] = dict(Counter(row["status"] for row in rows))
            return 0
    else:
        if not any(r["name"] == args.symbol and r["status"] == "candidate" for r in rows):
            raise ValueError("need a unique, sized RX function. Run rv2lean scan on the unstripped ELF")
        expr = (annotation(args.contracts.read_text(), args.symbol)
                if args.contracts else args.contract)
        report.update(symbol=args.symbol, contract=expr)
        prop = predicate(expr)
        report["predicate"] = prop

    if not shutil.which("lake"):
        raise ValueError("missing lake. Install Elan, then run rv2lean doctor --prepare")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        image = work / "input.elf"
        image.write_bytes(raw)  # Prove exactly the bytes hashed above.
        if args.action == "verify":
            proof = check(image, args.symbol, work, prop, raw[36] == 1)
            if args.output:
                publish(args.output, proof)
            report.update(status="verified", theorem="ContractCheck.postcondition",
                          proof_sha256=sha256(proof.encode()).hexdigest())
            return 0
        for row in rows:
            if row["status"] == "candidate":
                try:
                    check(image, row["name"], work)
                    row["status"] = "scalar_checked"
                except RuntimeError as error:
                    row.update(status="unproved", diagnostic=str(error))
        report.update(status="scan_complete",
                      counts=dict(Counter(row["status"] for row in rows)))
        return 0 if rows and all(r["status"] == "scalar_checked" for r in rows) else 1


def run(argv):
    parser = argparse.ArgumentParser(prog="rv2lean")
    commands = parser.add_subparsers(dest="action", required=True)
    setup = commands.add_parser("doctor", description="Check the pinned Lean environment.")
    setup.add_argument("--prepare", action="store_true", help="build dependencies for scalar proofs")
    scan = commands.add_parser("scan", description="Inventory defined ELF functions without proving them.")
    scan.add_argument("--check-scalar", action="store_true", help="also attempt each scalar proof")
    verify = commands.add_parser("verify", description="Check an unsigned scalar postcondition.")
    verify.add_argument("--symbol", required=True)
    spec = verify.add_mutually_exclusive_group(required=True)
    spec.add_argument("--contract", help=f"postcondition, e.g. '{EXAMPLE}'")
    spec.add_argument("--contracts", type=Path, help="C or Rust source with //@ rv2lean SYMBOL: EXPR")
    verify.add_argument("--output", type=Path, help="save the checked .lean proof on success")
    for cmd in [scan, verify]:
        cmd.add_argument("elf", type=Path)
        cmd.add_argument("--report", type=Path, help="also write JSON here")
    args = parser.parse_args(argv)
    if args.action == "doctor":
        return doctor(args.prepare)
    paths = [p.resolve() for p in [args.elf, getattr(args, "contracts", None),
                                   getattr(args, "output", None), args.report] if p]
    if len(set(paths)) != len(paths):
        parser.error("use distinct input, proof and report paths")
    if getattr(args, "output", None) and args.output.suffix != ".lean":
        parser.error("--output must end in .lean")
    report = {"action": args.action}
    try:
        status = examine(args, report)
    except RuntimeError as exc:
        report.update(status="unproved", diagnostic=str(exc),
                      hint="Inspect the Lean diagnostic and scalar profile. Failure does not refute a contract.")
        status = 1
    except (OSError, ValueError, ELFError, KeyError, IndexError) as exc:
        report.update(status="error", diagnostic=str(exc))
        status = 2
    data = json.dumps(report, indent=2) + "\n"
    if args.report:
        publish(args.report, data)
    print(data, end="")
    return status
