#!/usr/bin/env python3
"""Build pinned ESP32 components, execute reference vectors and check RV2Lean certificates."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess as sp

from elftools.elf.elffile import ELFFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "build"
PINS = {
    "esp-dsp": "84c1e1abdc8cac1e72d788c7a21c4cb5817b04c4",
    "esp32-camera": "823cf9d4056e47a926a095d9f7a3a250a9ee99cd",
}
SOURCE_DIGEST = "093e5cde8f78b9da6f6c3ba6cd922a7449f8ec1ba815ef5e14340f9d9106360c"
GCC = "riscv64-unknown-elf-gcc"
COMPILERS = {"gcc": [GCC], "clang": ["clang-19", "--target=riscv32-unknown-elf"]}
TARGET = ["-march=rv32imc", "-mabi=ilp32"]
MODULES = OUT / "esp-dsp/modules"
CAMERA = OUT / "esp32-camera/conversions"
INCLUDES = [HERE / "include", MODULES / "common/include_sim", CAMERA / "private_include"]
INCLUDES += [MODULES / folder / "include" for folder in
             ("common", "math/add", "math/sub", "math/mul", "math/mulc", "dotprod", "matrix/mul")]

# Link the matrix-vector caller and its dot-product callee next to each other.
SOURCES = {
    MODULES / "common/misc/dsps_pwroftwo.cpp": ["dsp_is_power_of_two", "dsp_power_of_two"],
    **{MODULES / f"math/{op}/fixed/dsps_{op}_{bits}_ansi.c": [f"dsps_{op}_{bits}_ansi"]
       for op in ("add", "sub", "mul") for bits in ("s8", "s16")},
    MODULES / "math/mulc/fixed/dsps_mulc_s16_ansi.c": ["dsps_mulc_s16_ansi"],
    MODULES / "dotprod/fixed/dspi_dotprod_u8_ansi.c": ["dspi_dotprod_u8_ansi"],
    CAMERA / "yuv.c": ["yuv2rgb"],
    MODULES / "matrix/mul/fixed/dspm_mult_mxn_1xm_int8_ansi.c": ["dspm_mult_mxn_1xm_int8_ansi"],
    MODULES / "dotprod/fixed/dsps_dp_s8_ansi.c": ["dsps_dp_s8_ansi"],
    MODULES / "dotprod/fixed/dsps_dotprod_s16_ansi.c": ["dsps_dotprod_s16_ansi"],
    MODULES / "matrix/mul/fixed/dspm_mult_s16_ansi.c": ["dspm_mult_s16_ansi"],
}
CALLEES = {"dspm_mult_mxn_1xm_int8_ansi": ["dsps_dp_s8_ansi"]}


def output(*cmd):
    return sp.check_output(cmd, text=True).strip()


def fetch():
    OUT.mkdir(exist_ok=True)
    for repo, rev in PINS.items():
        d = OUT / repo
        if not d.exists():
            sp.run(["git", "init", "-q", d], check=True)
            sp.run(["git", "-C", d, "fetch", "--depth=1",
                    f"https://github.com/espressif/{repo}.git", rev], check=True)
            sp.run(["git", "-C", d, "checkout", "--detach", "-q", rev], check=True)
        if (output("git", "-C", d, "rev-parse", "HEAD") != rev
                or output("git", "-C", d, "status", "--porcelain", "--ignored")):
            raise SystemExit(f"Expected a clean {repo} at {rev} in {d}")


def compile_image(cc, compiler, output_dir, optimization):
    directory = output_dir / cc
    directory.mkdir(exist_ok=True)
    objects = []
    for src in [HERE / "smoke.c", *SOURCES]:
        obj = directory / (src.name + ".o")
        sp.run([*compiler, *TARGET, "-" + optimization, "-ffreestanding", "-ffunction-sections",
                "-fno-unroll-loops", "-DIRAM_ATTR=", *[f"-I{d}" for d in INCLUDES],
                "-c", src, "-o", obj], check=True)
        objects.append(obj)
    runtime = output(GCC, *TARGET, "-print-libgcc-file-name")
    elf = directory / "esp32.elf"
    sp.run(["ld.lld-19", "-m", "elf32lriscv", "--gc-sections", "--build-id=none",
            "-T", ROOT / "examples/firmware/c3.ld", *objects, runtime, "-o", elf], check=True)
    test = sp.run(["qemu-riscv32", elf], timeout=10)
    if test.returncode:
        raise SystemExit(f"{cc} QEMU failure (smoke.c line or signal {test.returncode})")
    print(f"{cc} QEMU checks passed", flush=True)
    return elf


def lift(cc, elf, symbol, digest):
    extras = list(CALLEES.get(symbol, []))
    if cc == "gcc" and symbol in ("dsps_dotprod_s16_ansi", "dspm_mult_s16_ansi"):
        # Size-optimized code calls libgcc. GCC can emit both shifts inline
        # at -O2. Missing call targets still fail validation in RV2Lean.
        with elf.open("rb") as f:
            symbols = ELFFile(f).get_section_by_name(".symtab")
            extras.extend(s for s in ("__ashldi3", "__ashrdi3") if symbols.get_symbol_by_name(s))
    module = elf.parent / f"Esp32_{cc}_{symbol}.lean"
    report = module.with_suffix(".json")
    log = module.with_suffix(".log")
    module.unlink(missing_ok=True)
    report.unlink(missing_ok=True)
    layout = HERE / "layouts" / (symbol + ".json")
    options = ["--layout", layout, "--require-summary"] if layout.exists() else []
    p = sp.run([ROOT / "bin/rv2lean", elf, module, *options, "--symbol", symbol,
                *[arg for name in extras for arg in ("--include", name)],
                "--esp32-c3", "--report", report],
               stdout=sp.PIPE, stderr=sp.STDOUT, text=True, timeout=180)
    log.write_text(p.stdout)
    if p.returncode:
        reason = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
        if not reason.startswith("rv2lean: ") or "exit status" in reason:
            raise RuntimeError(f"Verification error, see {log}")
        result = dict(status="rejected", reason=reason)
    else:
        info = json.loads(report.read_text())
        if info["sha256"] != digest or not module.is_file():
            raise RuntimeError(f"Missing or mismatched output for {module}")
        kind = info["certificate"]
        if kind == "whole state only":
            status = "state-only"
        elif kind == "guarded structured + whole state":
            status = "guarded"
        elif kind.startswith("total ") and kind.endswith(" + whole state"):
            status = "total"
        else:
            raise RuntimeError(f"Unknown certificate {kind!r}")
        span = info["selection"]
        result = dict(status=status, certificate=kind, calls=len(info["calls"]),
                      loops=len(info["loops"]), span_bytes=int(span["end"], 16) - int(span["start"], 16))
    if layout.exists():
        result["layout"] = str(layout.relative_to(HERE))
    if extras:
        result["include"] = extras
    print(cc, symbol, result.get("reason", result["status"]), flush=True)
    return result


def check_missing_callee(elf):
    # The call target must lie inside the checked span, even when present elsewhere in the ELF.
    module = elf.parent / "MissingCallee.lean"
    module.unlink(missing_ok=True)
    p = sp.run([ROOT / "bin/rv2lean", elf, module, "--esp32-c3",
                "--symbol", "dspm_mult_mxn_1xm_int8_ansi"],
               stdout=sp.PIPE, stderr=sp.STDOUT, text=True, timeout=180)
    if p.returncode != 1 or "rv2lean: invalid target at" not in p.stdout or module.exists():
        raise RuntimeError(f"Expected an out-of-span call error for {elf}, got {p.stdout}")


def prove_contracts(output_dir):
    # Build the modules used by the independent cross-compiler specifications.
    symbols = [name for names in SOURCES.values() for name in names]
    paths = []
    for cc in COMPILERS:
        directory = output_dir / cc
        for name in symbols:
            module = directory / f"Esp32_{cc}_{name}.lean"
            sp.run(["lake", "env", "lean", "-DwarningAsError=true", "-R", directory,
                    "-o", module.with_suffix(".olean"), module], cwd=ROOT, check=True)
        paths.append(str(directory))
    env = os.environ.copy()
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    for proof in ("Power.lean", "Vectors.lean", "Scale.lean", "Dot.lean", "Runs.lean", "Camera.lean"):
        sp.run(["lake", "env", "lean", "--tstack=90000", "-DwarningAsError=true", HERE / proof],
               cwd=ROOT, env=env, check=True)
        print(f"{proof} specifications and axiom audit passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opt-level", choices=("Os", "O2"), default="Os",
                        help="use a separate pinned corpus for each optimization level")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--smoke-only", action="store_true", help="build and run QEMU only")
    mode.add_argument("--write", type=Path, help="save a candidate baseline to the specified path")
    args = parser.parse_args()
    fetch()
    sources = set(SOURCES)
    for folder in INCLUDES:
        if folder.is_relative_to(OUT):
            sources.update(folder.glob("*.h"))
    checksum = sha256()
    for name in sorted(sources):
        checksum.update(f"{sha256(name.read_bytes()).hexdigest()}  {name.relative_to(OUT).as_posix()}\n".encode())
    if checksum.hexdigest() != SOURCE_DIGEST:
        raise SystemExit(f"Upstream source checksum mismatch, got {checksum.hexdigest()}")

    output_dir = OUT if args.opt_level == "Os" else OUT / args.opt_level
    output_dir.mkdir(exist_ok=True)
    baseline = HERE / ("results.json" if args.opt_level == "Os" else f"results-{args.opt_level}.json")
    images = {cc: compile_image(cc, cmd, output_dir, args.opt_level) for cc, cmd in COMPILERS.items()}
    if args.smoke_only:
        return
    results = {}
    for cc, elf in images.items():
        check_missing_callee(elf)
        digest = sha256(elf.read_bytes()).hexdigest()
        functions = {name: lift(cc, elf, name, digest) for names in SOURCES.values() for name in names}
        summary = {s: sum(f["status"] == s for f in functions.values())
                   for s in ("total", "guarded", "state-only", "rejected")}
        print(cc, summary, flush=True)
        results[cc] = dict(sha256=digest, summary=summary, functions=functions)
    encoded = json.dumps(results, indent=2, sort_keys=True) + "\n"
    (output_dir / "actual.json").write_text(encoded)
    prove_contracts(output_dir)
    if args.write:
        args.write.write_text(encoded)
    elif encoded != baseline.read_text():
        raise SystemExit(f"Benchmark drift. Compare {output_dir / 'actual.json'} and {baseline}.")


if __name__ == "__main__":
    main()
