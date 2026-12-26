"""Replay EM-D code and data bindings against one ESPHome development pair.

This is an image inspection tool. It never admits a TLS-bearing program to
the static proof loader or claims that the inspected bytes execute at runtime.
"""
import argparse
from io import BytesIO
import json
from pathlib import Path

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile

from firmware_preflight import digest, preflight
from idf import inspect, require

ELF_SHA = "d0f82aa3009453b8f8dad4f897ab1546b015849138c3fd94c6a72b71e9813d02"
APP_SHA = "cc2785ff0836ac45c5c5e2991c8c21fde5ce5a3e0a3c4bcfaef59466f75730d6"
PROOF_INPUT = Path(__file__).resolve().parents[1] / "benchmarks/firmware-c3/EmonWindows.lean"

# Half-open windows in the pinned linked image. Instruction boundaries
# and control-flow targets used by the proofs are checked again by Lean.
CODE = (
    ("strncmp", 0x40385EF4, 0x40385F66),
    ("registerSensor", 0x42010210, 0x42010230),
    ("registerV", 0x420108B6, 0x420108CC),
    ("registerP", 0x42010936, 0x4201094C),
    ("registerE", 0x420109B4, 0x420109C6),
    ("matchPrefix", 0x42010FF6, 0x4201103E),
    ("shortLine", 0x42011060, 0x42011066),
    ("number", 0x420109E8, 0x42010A2E),
    ("parseToken", 0x42010BA6, 0x42010C6A),
    ("integerResult", 0x42010CE8, 0x42010D1E),
    ("tokenEpilogue", 0x42010D98, 0x42010DAC),
    ("numericCall", 0x42012DD4, 0x42012DEE),
    ("unsignedCase", 0x42012E4E, 0x42012E5A),
    ("setInteger", 0x42012C14, 0x42012C54),
    ("asFloat", 0x42011530, 0x4201159A),
    ("unsignedToFloat", 0x420115D4, 0x420115E6),
    ("writeByte", 0x42010B8C, 0x42010BA6),
    ("isPaused", 0x42010EDE, 0x42010EF0),
    ("sendVersion", 0x42010F68, 0x42010FA0),
    ("requestVersion", 0x42010FA0, 0x42010FAE),
    ("readCount", 0x4201103E, 0x42011052),
    ("compareCount", 0x42011052, 0x4201105E),
    ("chooseParser", 0x4201130A, 0x42011334),
    ("sendCommand", 0x420113A6, 0x42011420),
    ("callback", 0x42011522, 0x42011530),
    ("sensor", 0x420117CA, 0x420117E2),
)

DATA = (
    ("jsonPrefix", 0x3C0C3020, b'{"MSG":\0'),
    ("textPrefix", 0x3C0C3018, b"MSG:\0"),
    ("versionPrefix", 0x3C0C3028, b"  - Version:\0"),
    ("tagV", 0x3C0B4C88, b"V1\0"),
    ("tagP", 0x3C0B4CA0, b"P1\0"),
    ("tagE", 0x3C0B4CB8, b"E1\0"),
    ("versionString", 0x3C0B4E8C, b"v\0"),
    ("uartVtable", 0x3C0C3410, (0x42018044).to_bytes(4, "little")),
)


# The app descriptor binds this ELF, including its symbol table. The two
# storage slots are zero-initialized at boot. Their addresses and capacities
# can be checked here, but the runtime contents are board preconditions.
BSS_START = 0x3FC92110
BSS_END = 0x3FC9A180
STORAGE = {
    "_ZL34emontx__emontx_emontx_id__pstorage": (0x3FC94E98, 1088),
    "_ZL28uart__monitor_uart__pstorage": (0x3FC952D8, 72),
}


def check_storage(elf):
    symbols = elf.get_section_by_name(".symtab")
    require(symbols is not None and symbols["sh_type"] == "SHT_SYMTAB",
            "missing static storage symbol table")
    # Startup maps this exact zero-fill range, so checking only the object
    # slots would allow a relocated or extended BSS on a fresh rebuild.
    sections = [(i, s) for i, s in enumerate(elf.iter_sections()) if s.name == ".dram0.bss"]
    require(len(sections) == 1, "missing or ambiguous .dram0.bss")
    index, section = sections[0]
    require(section["sh_type"] == "SHT_NOBITS" and section["sh_flags"] & 7 == 3
            and section["sh_addr"] == BSS_START and section["sh_size"] == BSS_END - BSS_START,
            "unexpected .dram0.bss layout")
    for name, value in (("_bss_start", BSS_START), ("_bss_end", BSS_END)):
        bounds = symbols.get_symbol_by_name(name) or []
        require(len(bounds) == 1 and bounds[0]["st_shndx"] == "SHN_ABS"
                and bounds[0]["st_value"] == value, f"unexpected BSS boundary {name}")
    for name, (base, size) in STORAGE.items():
        matches = symbols.get_symbol_by_name(name) or []
        require(len(matches) == 1, f"missing or ambiguous storage for {name}")
        symbol = matches[0]
        require(symbol["st_info"]["type"] == "STT_OBJECT"
                and symbol["st_value"] == base and symbol["st_size"] == size,
                f"unexpected storage layout for {name}")
        require(symbol["st_shndx"] == index and BSS_START <= base and base + size <= BSS_END,
                f"unmapped storage for {name}")


# The UART observations use distinct entries of the linked virtual table.
UART_METHODS = (
    ("_ZN7esphome4uart16IDFUARTComponent11write_arrayEPKhj", 0x3c0c3410, 0x42018044),
    ("_ZN7esphome4uart16IDFUARTComponent10read_arrayEPhj", 0x3c0c3418, 0x420181ba),
    ("_ZN7esphome4uart16IDFUARTComponent9availableEv", 0x3c0c341c, 0x4201808c),
)


def check_uart(elf, elf_data, app_data):
    symbols = elf.get_section_by_name(".symtab")
    require(symbols is not None, "missing UART symbol table")
    for name, address, target in UART_METHODS:
        matches = symbols.get_symbol_by_name(name) or []
        require(len(matches) == 1 and matches[0]["st_info"]["type"] == "STT_FUNC"
                and matches[0]["st_value"] == target, f"unexpected UART target {name}")
        for label, data in (("ELF", elf_data), ("app", app_data)):
            require(window(data, address, address + 4) == target.to_bytes(4, "little"),
                    f"unexpected {label} UART method at {address:#x}")


def packets(code):
    """Determine only widths here. The pinned Lean decoder checks semantics."""
    result = []
    while code:
        width = 4 if code[0] & 3 == 3 else 2
        require(len(code) >= width, "incomplete instruction")
        parts = [f"0x{x:02x}" for x in code[:width]]
        result.append(".half " + " ".join(parts) if width == 2 else
                      ".full (" + ", ".join(parts) + ")")
        code = code[width:]
    return ",\n   ".join(result)


def window(sections, start, end):
    hits = [data[start-base:end-base] for base, data in sections
            if base <= start < end <= base + len(data)]
    require(len(hits) == 1, f"missing or ambiguous window at {start:#x}")
    return hits[0]


def render(executable, drom):
    lines = ["import RV2Lean.C3Segments", "", "-- Generated by tools/firmware_emon.py",
             f"-- ELF {ELF_SHA}", f"-- BIN {APP_SHA}", "namespace EmonWindows", "open RV2Lean"]
    for name, start, end in CODE:
        code = packets(window(executable, start, end))
        lines += ["", f"def {name} : C.Image := ⟨{start:#x}, {start:#x},", f"  [{code}]⟩"]
    for name, start, expected in DATA:
        data = window(drom, start, start + len(expected))
        require(data == expected, f"unexpected {name} bytes")
        lines += ["", f"def {name} : DataSegment :=",
                  f'  ⟨⟨{start:#x}, {len(data)}, false⟩, "{data.hex()}"⟩']
    return "\n".join(lines + ["", "end EmonWindows", ""])


def generate(raw, app, *, compare_build=False):
    # Compare mode keeps the reference module's provenance header. A match
    # is only on the listed slices and never reassigns their provenance.
    identity = preflight(raw, app) if compare_build else preflight(raw, app, ELF_SHA, APP_SHA)
    executable = [(int(s["address"], 16), raw[s["elf_offset"]:s["elf_offset"]+s["size"]])
                  for s in identity["executable_sections"]]
    entry = int(identity["entry"], 16)
    boot = window(executable, entry, entry+2)
    initialized = inspect(app, raw, entry, (entry, None, None, boot), {})
    drom = [(base, data) for base, _, writable, data in initialized if not writable]
    elf = ELFFile(BytesIO(raw))
    check_storage(elf)
    elf_drom = [(s["sh_addr"], s.data()) for s in elf.iter_sections()
                if s["sh_flags"] & 7 == 2 and s["sh_type"] == "SHT_PROGBITS"]
    check_uart(elf, elf_drom, drom)
    for _, start, expected in DATA:
        require(window(elf_drom, start, start+len(expected)) == expected,
                f"unexpected ELF data at {start:#x}")
    return render(executable, drom).encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("app", type=Path)
    p.add_argument("--compare-build", action="store_true",
                   help="compare only listed windows on a different complete ELF/BIN pair")
    args = p.parse_args()
    try:
        raw, app = args.elf.read_bytes(), args.app.read_bytes()
        generated = generate(raw, app, compare_build=args.compare_build)
        require(generated == PROOF_INPUT.read_bytes(), "Lean input differs from the linked image")
    except (OSError, ELFError, ValueError) as exc:
        p.exit(2, f"EM-D binding rejected: {exc}\n")
    actual_elf, actual_app = digest(raw), digest(app)
    gate = "EM-D-window-comparison-only" if args.compare_build else "EM-D-exact-byte-binding"
    print(json.dumps({"gate": gate, "elf_sha256": actual_elf, "app_sha256": actual_app,
                      "reference_elf_sha256": ELF_SHA, "reference_app_sha256": APP_SHA,
                      "exact_pair": (actual_elf, actual_app) == (ELF_SHA, APP_SHA),
                      "reference_lean_input_sha256": digest(generated),
                      "storage_objects": len(STORAGE), "uart_methods": len(UART_METHODS),
                      "code_windows": len(CODE), "data_windows": len(DATA),
                      "application_guarantees_closed": 0}, indent=2))


if __name__ == "__main__":
    main()
