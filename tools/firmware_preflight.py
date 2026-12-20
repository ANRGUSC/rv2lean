"""Inventory a linked ESP32-C3 ELF and its app-only BIN, not a proof."""
import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile

from idf import inspect, require


def digest(data):
    return sha256(data).hexdigest()


def preflight(raw, app, expected_elf=None, expected_app=None):
    """Bind and compare all file-backed allocated executable ELF sections."""
    elf_hash, app_hash = digest(raw), digest(app)
    for name, actual, expected in (("ELF", elf_hash, expected_elf),
                                   ("app BIN", app_hash, expected_app)):
        if expected is not None:
            require(re.fullmatch(r"[0-9a-f]{64}", expected), f"invalid expected {name} SHA-256")
            require(actual == expected, f"{name} SHA-256 differs from the recorded build")
    elf = ELFFile(BytesIO(raw))
    require(elf.elfclass == 32 and elf.little_endian and
            elf["e_type"] == "ET_EXEC" and elf["e_machine"] == "EM_RISCV" and
            elf["e_flags"] in (0, 1), "expected a linked soft-float RV32 ELF")
    require(not any(seg["p_type"] in {"PT_INTERP", "PT_DYNAMIC"}
                    for seg in elf.iter_segments()), "dynamic ELF not supported")
    entry = elf["e_entry"]
    alignment = 2 if elf["e_flags"] else 4
    require(entry % alignment == 0, "misaligned ELF boot entry")
    sections = []
    for section in elf.iter_sections():
        if section["sh_flags"] & 6 != 6 or not section["sh_size"]:
            continue
        require(section["sh_type"] != "SHT_NOBITS" and not section["sh_flags"] & 0x800,
                f"{section.name}: executable section is not plain file-backed code")
        addr, offset, size = (section[key] for key in ("sh_addr", "sh_offset", "sh_size"))
        require(0 <= offset <= len(raw) - size, f"{section.name}: invalid ELF extent")
        sections.append((addr, offset, size, section.name))
    require(bool(sections), "no allocated executable ELF sections")
    sections.sort()
    for (addr, _, size, name), following in zip(sections, sections[1:]):
        require(addr + size <= following[0], f"{name}: overlapping executable sections")
    boot = [s for s in sections if s[0] <= entry <= s[0] + s[2] - alignment]
    require(len(boot) == 1, "boot entry is not in file-backed executable code")
    addr, off, size, _ = boot[0]
    report = {}
    # The shared parser validates chip, image/ELF digest binding, load regions,
    # aliases, checksum, boot entry and flash alignment before section matching.
    inspect(app, raw, entry, (addr, None, None, raw[off:off + size]), report)
    result = []
    for addr, off, size, name in sections:
        matches = []
        for seg in report["idf"]["segments"]:
            base = int(seg["address"], 16)
            if seg["kind"] in {"iram", "irom"} and base <= addr and addr + size <= base + seg["size"]:
                matches.append(seg["offset"] + addr - base)
        require(len(matches) == 1, f"{name}: not wholly in one app code segment")
        (bin_offset,) = matches
        data = raw[off:off + size]
        require(app[bin_offset:bin_offset + size] == data,
                f"{name}: executable bytes differ in app BIN")
        result.append({"name": name, "address": hex(addr), "size": size,
                       "elf_offset": off, "app_offset": bin_offset, "sha256": digest(data)})
    return {"schema": 1, "target": "esp32c3", "gate": "executable-section-identity-only",
            "proof_status": "not_attempted", "elf_sha256": elf_hash, "app_sha256": app_hash,
            "entry": hex(entry), "executable_sections": result}


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("app_bin", type=Path)
    p.add_argument("--expect-elf", metavar="SHA256", help="require the frozen ELF digest")
    p.add_argument("--expect-app", metavar="SHA256", help="require the frozen app BIN digest")
    args = p.parse_args(argv)
    try:
        report = preflight(args.elf.read_bytes(), args.app_bin.read_bytes(),
                           args.expect_elf, args.expect_app)
    except (OSError, ValueError, ELFError) as exc:
        p.exit(2, f"firmware preflight rejected: {exc}\n")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
