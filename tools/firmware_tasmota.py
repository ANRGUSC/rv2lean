"""Check the TS-D packet table against both original executable files.

This is a host-side byte and symbol check. Run TasmotaReplay.lean separately.
The windows are static code observations, not a TLS or boot-loader model.
"""
import argparse
from io import BytesIO
import json
from pathlib import Path

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile
from firmware import Symbols, require
from firmware_preflight import digest, preflight
from idf import inspect

ROOT = Path(__file__).resolve().parents[1]
IMAGE = ROOT / "benchmarks/firmware-c3/TasmotaImage.lean"
ELF_SHA256 = "b347df7d4dcb3b747e5e900de74ee0518c387f52791fa2e76912a59be2115434"
APP_SHA256 = "5e092824920caef2b9f2aa335f46fb9ec6341428ef06a5caa5e0f87860826c85"

# Half-open ranges within exact, unique sized symbols. Unselected blocks
# (e.g. power lock handling) have no instruction semantics in this replay.
WINDOWS = {
    "__riscv_save_12": [(0x40387760, 0x40387792)],
    "__riscv_save_0": [(0x40387794, 0x403877a0)],
    "__riscv_restore_12": [(0x403877a0, 0x403877c8)],
    "_Z13DecodeCommandPKcPKPFvvEPKh": [(0x420014c6, 0x420014de), (0x420014fc, 0x42001520)],
    "_Z9CmndPowerv": [(0x420016ba, 0x420016fc)],
    "_Z19ExecuteCommandPowerjjj": [
        (0x4200fcfa, 0x4200fd66), (0x4200fd76, 0x4200fdb8),
        (0x4200fdc8, 0x4200fdda), (0x4200fe7c, 0x4200ff22),
        (0x4200ffd2, 0x4200ffe2), (0x4201004c, 0x42010056)],
    "_Z14SetDevicePowerjj": [
        (0x4200e750, 0x4200e79e), (0x4200e7b2, 0x4200e7bc),
        (0x4200e814, 0x4200e846), (0x4200e87c, 0x4200e890),
        (0x4200e898, 0x4200e8ac), (0x4200e8e8, 0x4200e914),
        (0x4200e924, 0x4200e92c), (0x4200e98e, 0x4200e992)],
    "_Z12DigitalWritejjj": [(0x42004a80, 0x42004ac8), (0x42004adc, 0x42004aee)],
    "_Z7PinUsedjj": [(0x4200196e, 0x4200198c)],
    "_Z3Pinjj": [(0x403802da, 0x40380316)],
    "_Z16CmndPowerOnStatev": [(0x42010092, 0x420100a8), (0x420100be, 0x420100ca)],
    "_Z12SettingsSaveh": [(0x42002cca, 0x42002cf6)],
    "_Z5setupv": [(0x42004e2a, 0x42004e64), (0x42004f8a, 0x42004faa),
                  (0x42006782, 0x42006796)],
}

# Reached call boundaries. Env returns in the witness are explicit contracts.
BOUNDARIES = {
    "_Z23_SendDeviceGroupMessagei19DevGroupMessageTypez": 0x420106a2,
    "_Z12XdrvXsnsCallj": 0x4200df72, "_Z8XdrvCallj": 0x4207ae66,
    "digitalWrite": 0x420b8916, "_Z24DomoticzUpdatePowerStateh": 0x42029f6a,
    "_Z13SetPulseTimerjj": 0x4200e348, "_Z21MqttPublishPowerStatej": 0x4201d26e,
    "_Z13ResponseClearv": 0x420016a6,
    "_Z11TfsSaveFilePKcPKhj": 0x4203d5ce, "_Z7NvmSavePKcS0_PKvj": 0x4200c2a2,
    "_Z11TfsLoadFilePKcPhj": 0x4203dd48, "_Z7NvmLoadPKcS0_Pvj": 0x4200c252,
}


DROM = {
    0x3c170598: b"|WifiNoSleep|Upgrade|Upload|OtaUrl|SerialLog|Restart|Backlog|Delay|Power|",
    0x3c170a10: b"\x01\x7f",
    0x3c170418: (0x420016ba).to_bytes(4, "little"),  # TasmotaCommand[7]
    0x3c1e77ac: b"/.settings\x00",
    0x3c1e5ab4: b"main\x00",
    0x3c1e79d0: b"Settings\x00",
}


def check_drom(regions):
    for addr, data in DROM.items():
        matches = [buf[addr-base:addr-base+len(data)] for base, size, writable, buf in regions
                   if not writable and base <= addr and addr + len(data) <= base + size]
        require(matches == [data], f"changed read-only data at {addr:#x}")


def packets(base, body, lo, hi):
    require(base % 2 == 0 and base <= lo < hi <= base + len(body),
            f"invalid range at {lo:#x}")
    # Walk from the symbol entry to reject a mid-instruction start or end.
    pc, result = base, []
    while pc < hi:
        offset = pc - base
        width = 4 if body[offset] & 3 == 3 else 2
        require(not pc < lo < pc + width and pc + width <= hi,
                f"not an instruction boundary at {pc:#x}")
        if pc >= lo:
            result.append((pc, body[offset:offset + width]))
        pc += width
    return result


def extract(raw, identity):
    elf = ELFFile(BytesIO(raw))
    symbols = Symbols(elf)
    check_drom([(s["sh_addr"], s["sh_size"], False, s.data())
                for s in elf.iter_sections()
                if s["sh_type"] == "SHT_PROGBITS" and s["sh_flags"] & 7 == 2])

    def code(name):
        base, size = symbols.select(name)
        matches = [x for x in identity["executable_sections"]
                   if int(x["address"], 16) <= base and
                   base + size <= int(x["address"], 16) + x["size"]]
        require(len(matches) == 1, f"{name} outside executable sections")
        section, = matches
        start = section["elf_offset"] + base - int(section["address"], 16)
        return base, raw[start:start + size]

    for name, address in BOUNDARIES.items():
        require(code(name)[0] == address, f"changed call boundary for {name}")
    chunks = []
    for name, ranges in WINDOWS.items():
        base, body = code(name)
        for lo, hi in ranges:
            chunks.append((lo, hi, name, packets(base, body, lo, hi)))
    return sorted(chunks)


def image_source(chunks):
    lines = [
        "import RV2Lean.C3Segments", "",
        "-- Generated by tools/firmware_tasmota.py from Tasmota v15.6.0 (GPL-3.0).",
        "-- https://github.com/arendst/Tasmota/tree/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892",
        f"-- ELF {ELF_SHA256}", f"-- BIN {APP_SHA256}",
        "namespace Tasmota", "open RV2Lean", "",
        "def window (pc : Nat) : Option C.Image :=",
    ]
    end = 0
    for lo, hi, name, seq in chunks:
        require(end <= lo, f"overlapping code at {lo:#x}")
        end = hi
        lines += [f"  -- {name}", f"  if {lo:#x} ≤ pc && pc < {hi:#x} then",
                  f"    some ⟨{lo:#x}, {lo:#x}, ["]
        for pc, buf in seq:
            fmt = ".half 0x%02x 0x%02x" if len(buf) == 2 else ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)"
            lines.append(f"      {fmt % tuple(buf)}, -- {pc:#x}")
        lines += ["    ]⟩", "  else"]
    lines += ["  none", "", "end Tasmota", ""]
    return "\n".join(lines)


def check(raw, binary, table, *, compare_build=False):
    hashes = (None, None) if compare_build else (ELF_SHA256, APP_SHA256)
    identity = preflight(raw, binary, *hashes)
    entry = int(identity["entry"], 16)
    section, = [s for s in identity["executable_sections"]
                if int(s["address"], 16) <= entry < int(s["address"], 16) + s["size"]]
    pos = section["elf_offset"] + entry - int(section["address"], 16)
    check_drom(inspect(binary, raw, entry, (entry, None, None, raw[pos:pos+2]), {}))
    chunks = extract(raw, identity)
    require(image_source(chunks).encode() == table, "Lean packet table differs from TS-D")
    gate = "window-comparison-only" if compare_build else "exact-pair-packet-binding-only"
    return {"gate": gate, "application_guarantees_closed": 0,
            "same_pair": (identity["elf_sha256"], identity["app_sha256"]) ==
                         (ELF_SHA256, APP_SHA256),
            "executable_sections": identity["executable_sections"],
            "elf_sha256": identity["elf_sha256"], "app_sha256": identity["app_sha256"],
            "table_sha256": digest(table), "windows": len(chunks),
            "packets": sum(len(row[3]) for row in chunks),
            "boundaries": {k: hex(v) for k, v in BOUNDARIES.items()}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("app", type=Path)
    parser.add_argument("--compare-build", action="store_true",
                        help="compare only the windows and literals on a new paired build")
    args = parser.parse_args()
    try:
        result = check(args.elf.read_bytes(), args.app.read_bytes(), IMAGE.read_bytes(),
                       compare_build=args.compare_build)
    except (OSError, ELFError, ValueError) as exc:
        parser.exit(2, f"TS-D binding rejected: {exc}\n")
    print(json.dumps(result, indent=2))
