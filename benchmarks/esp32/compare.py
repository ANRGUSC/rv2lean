#!/usr/bin/env python3
"""Check both compiler manifests and count byte-identical entry functions once."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path

from elftools.elf.elffile import ELFFile

HERE = Path(__file__).resolve().parent


def symbols(elf_path, report):
    if sha256(elf_path.read_bytes()).hexdigest() != report["sha256"]:
        raise ValueError(f"{elf_path} differs from the checked ELF")
    with elf_path.open("rb") as handle:
        elf = ELFFile(handle)
        symtab = elf.get_section_by_name(".symtab")
        for name, result in report["functions"].items():
            symbol, = symtab.get_symbol_by_name(name)
            if symbol["st_info"]["type"] != "STT_FUNC" or not symbol["st_size"]:
                raise ValueError(f"Expected a sized function for {name}")
            section = elf.get_section(symbol["st_shndx"])
            start = symbol["st_value"] - section["sh_addr"]
            end = start + symbol["st_size"]
            if not 0 <= start < end <= section.data_size:
                raise ValueError(f"{name} falls outside its section")
            status = result["status"]
            if result.get("certificate") == "total layout + whole state":
                if status != "total" or not result.get("layout"):
                    raise ValueError(f"Missing total layout evidence for {name}")
                status = "layout"
            yield name, section.data()[start:end], status


def row(label, statuses):
    counts = Counter(statuses)
    total = counts["total"] + counts["layout"]
    print(f"| {label} | {counts.total()} | {total} | {counts['layout']} | {counts['guarded']} | {counts['state-only']} "
          f"| {counts['rejected']} | {counts['mixed']} |")


def main():
    print("| Scope | Count | Total | Of which use layouts | Guarded | State only | Rejected | Mixed |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    unique = defaultdict(set)
    by_compiler = defaultdict(lambda: defaultdict(set))
    corpus = None
    for opt, variant, manifest in (("Os", "", "results.json"), ("O2", "O2", "results-O2.json")):
        folder = HERE / "build" / variant
        results = json.loads((folder / "actual.json").read_text())
        if results != json.loads((HERE / manifest).read_text()):
            raise ValueError(f"Benchmark drift at -{opt}")
        for compiler in ("gcc", "clang"):
            statuses = {}
            for name, code, status in symbols(folder / compiler / "esp32.elf", results[compiler]):
                unique[code].add(status)
                by_compiler[compiler][code].add(status)
                statuses[name] = status
            if corpus is None:
                corpus = set(statuses)
            if set(statuses) != corpus:
                raise ValueError(f"Different function set for {compiler} -{opt}")
            row(f"{compiler} -{opt}", statuses.values())

    # The same entry bytes can call different code or use different loads.
    # Never count a mixed group as an unconditional success.
    for label, groups in [*by_compiler.items(), ("all", unique)]:
        row(f"{label} distinct bytes",
            (next(iter(s)) if len(s) == 1 else "mixed" for s in groups.values()))


if __name__ == "__main__":
    main()
