"""Regenerate the TS-D local OFF command image from the pinned ELF/app pair.

By default verify both tables and print a JSON report. With --emit-lean,
write the reconstructed command table to standard output. Only --compare-build
allows a different pair with matching windows and literals. The kernel checks the checkpoint equalities separately.
"""
import argparse
from io import BytesIO
import json
from pathlib import Path

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile
from firmware import Symbols, require
from firmware_preflight import digest, preflight
from firmware_tasmota import (APP_SHA256, ELF_SHA256, IMAGE as RELAY, ROOT,
                              check as check_relay, packets)
from idf import inspect

IMAGE = ROOT / "benchmarks/firmware-c3/TasmotaOffImage.lean"
# DecodeCommand's epilogue and dispatch are already in TasmotaImage.
RANGES = {
    "_Z8XdrvCallj": [(0x4207ae66, 0x4207af08)],
    "_Z12XdrvXsnsCallj": [(0x4200df72, 0x4200df8e)],
    "_Z23_SendDeviceGroupMessagei19DevGroupMessageTypez": [(0x420106a2, 0x4201073a)],
    "_Z24DomoticzUpdatePowerStateh": [(0x42029f6a, 0x42029f98)],
    "_Z13SetPulseTimerjj": [(0x4200e348, 0x4200e392)],
    "_Z14ExecuteCommandPKcj": [(0x42006ef0, 0x42006ff0)],
    "_Z14CommandHandlerPcS_j": [(0x42006ad2, 0x42006ef0)],
    "_Z13DecodeCommandPKcPKPFvvEPKh": [(0x42001456, 0x420014c6), (0x420014de, 0x420014fc)],
    "_Z14GetTextIndexedPcjjPKc": [(0x420013ac, 0x420013ee)],
    "_Z14GetCommandCodePcjPKcS1_": [(0x420013ee, 0x42001456)],
    "_Z14GetStateNumberPKc": [(0x42001532, 0x42001566)],
    "isspace": [(0x42152c38, 0x42152c4a)],
    "isalpha": [(0x42152c2a, 0x42152c38)],
    "toupper": [(0x42152c5a, 0x42152c68)],
    "strcasecmp": [(0x4214d1d2, 0x4214d208)],
    "atoi": [(0x4214d09a, 0x4214d0a2)],
    "strtol": [(0x4214f59a, 0x4214f69a)],
    "memcpy": [(0x4038ab20, 0x4038abf2)],
    "strcmp": [(0x4038ae6a, 0x4038af80)],
    "strncmp": [(0x4038afdc, 0x4038b04e)],
}
# Addresses at which the replay calls a model. ROM symbols are absolute.
CALLS = {
    "_Z8XsnsCallj": 0x4207af08,
    "strlen": 0x40000374, "strrchr": 0x40000408, "strstr": 0x40000378,
    "strlcpy": 0x400003f0, "memset": 0x40000354,
    "_Z12SettingsTextj": 0x4200068a, "_Z18GetFallbackTopic_PPcPKc": 0x4201110e,
    "_Z10Response_PPKcz": 0x4200172a, "malloc": 0x4038aaa2, "free": 0x4038aaaa,
    "_Z16EscapeJSONStringPKc": 0x420ad076, "snprintf": 0x4214f478,
    "_ZN6String10invalidateEv": 0x420b654a, "_Z6AddLogjPKcz": 0x42002040,
    "millis": 0x420b7ef6, "_Z12ResponseDatav": 0x4200167a,
    "_Z14ResponseLengthv": 0x4200169a,
}
DROM = {
    0x3c177010: bytes.fromhex(
        "58fa01427a0b0242a00f02421a700242deb602423ac60242acb0024248a50242"
        "52f9024218370342a60e034272680342864e0342a42f0342c6310342745e0342"
        "2c79034250b90342c0e00342a2d10342948103429ab2034244870342ec500442"
        "debf0442440a0542840e0542bacd044212170542aa1e05428423054228dd0442"
        "ace00442e26705422080054208a405429e860542c4c1054236c80542d0a90542"
        "1e6e0342"
    ),
    0x3c170158: b"OFF|", 0x3c1701f4: b"\x00",
    0x3c170598: b"|WifiNoSleep|Upgrade|Upload|OtaUrl|SerialLog|Restart|Backlog|Delay|Power|",
    0x3c170a10: b"\x01\x7f", 0x3c1e79c0: bytes(4), 0x3c1e80b8: b"_1\0\0",
    0x3c1e80ac: b"SERIALSEND\0", 0x3c1ffdb0: b"?\x00\x00\x00",
}


def literals(regions):
    for addr, data in DROM.items():
        matches = [buf[addr-base:addr-base+len(data)] for base, size, writable, buf in regions
                   if not writable and base <= addr and addr + len(data) <= base + size]
        require(matches == [data], f"OFF literal mismatch at {addr:#x}")


DRIVER_IDS = (1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 21, 24, 26, 27, 29,
              34, 35, 38, 50, 52, 59, 60, 62, 63, 66, 67, 68, 71, 73, 75, 82, 86, 87, 88, 91, 121)


def driver_targets(symbols, table):
    require(len(table) == 4 * len(DRIVER_IDS), "wrong driver table size")
    for i, number in enumerate(DRIVER_IDS):
        name = f"Xdrv{number:02d}"
        addr, _ = symbols.select(f"_Z{len(name)}{name}j")
        require(addr == int.from_bytes(table[4*i:4*i+4], "little"),
                f"OFF driver target changed for {name}")


def extract(raw, binary, *, compare_build=False):
    hashes = (None, None) if compare_build else (ELF_SHA256, APP_SHA256)
    identity = preflight(raw, binary, *hashes)
    elf = ELFFile(BytesIO(raw))
    symbols = Symbols(elf)
    driver_targets(symbols, DROM[0x3c177010])
    literals([(s["sh_addr"], s["sh_size"], False, s.data()) for s in elf.iter_sections()
              if s["sh_type"] == "SHT_PROGBITS" and s["sh_flags"] & 7 == 2])
    entry = int(identity["entry"], 16)
    section, = [s for s in identity["executable_sections"]
                if int(s["address"], 16) <= entry < int(s["address"], 16) + s["size"]]
    pos = section["elf_offset"] + entry - int(section["address"], 16)
    literals(inspect(binary, raw, entry, (entry, None, None, raw[pos:pos+2]), {}))
    for name, addr in CALLS.items():
        require(symbols.select(name)[0] == addr, f"OFF call boundary changed for {name}")
    chunks = []
    for name, spans in RANGES.items():
        base, size = symbols.select(name)
        matches = [s for s in identity["executable_sections"]
                   if int(s["address"], 16) <= base and
                   base + size <= int(s["address"], 16) + s["size"]]
        require(len(matches) == 1, f"OFF code section mismatch for {name}")
        section, = matches
        offset = section["elf_offset"] + base - int(section["address"], 16)
        for lo, hi in spans:
            seq = packets(base, raw[offset:offset+size], lo, hi)
            for i in range(0, len(seq), 12):
                part = seq[i:i+12]
                chunks.append((part[0][0], part[-1][0] + len(part[-1][1]), name, part))
    return sorted(chunks)


def render(chunks):
    lines = ["import TasmotaImage", "",
             "-- TS-D Tasmota v15.6.0, GPL-3.0. Generated by tools/firmware_off.py.",
             "-- https://github.com/arendst/Tasmota/tree/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892",
             f"-- ELF {ELF_SHA256}", f"-- BIN {APP_SHA256}", "",
             "namespace TasmotaOff", "open RV2Lean", "", "def drom : List DataSegment := ["]
    for addr, buf in DROM.items():
        lines.append(f'  ⟨⟨{addr:#x}, {len(buf)}, false⟩, "{buf.hex()}"⟩,')
    drivers = DROM[0x3c177010]
    require(len(drivers) == 41*4, "wrong driver table size")
    lines += ["]", "", "def drivers : List Nat := ["]
    for i in range(0, len(drivers), 4):
        lines.append(f"  {int.from_bytes(drivers[i:i+4], 'little'):#x},")
    lines += ["]", ""]
    end = 0
    for k, (lo, hi, name, seq) in enumerate(chunks):
        require(end <= lo, f"overlapping command code at {lo:#x}")
        end = hi
        lines += [f"-- {name}", f"private def chunk{k} : C.Image := ⟨{lo:#x}, {lo:#x}, ["]
        for pc, buf in seq:
            fmt = ".half 0x%02x 0x%02x" if len(buf) == 2 else ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)"
            lines.append(f"  {fmt % tuple(buf)}, -- {pc:#x}")
        lines += ["]⟩", ""]

    def tree(first, last, prefix):
        if last == first + 1:
            lo, hi = chunks[first][:2]
            return [f"{prefix}if {lo:#x} ≤ pc && pc < {hi:#x} then some chunk{first} else Tasmota.window pc"]
        mid = (first + last) // 2
        return ([f"{prefix}if pc < {chunks[mid][0]:#x} then"] + tree(first, mid, prefix+"  ") +
                [prefix+"else"] + tree(mid, last, prefix+"  "))

    lines += ["def code (pc : Nat) : Option C.Image :="] + tree(0, len(chunks), "  ")
    return "\n".join(lines+["", "end TasmotaOff", ""])


def check(raw, app, image, relay, *, compare_build=False):
    original = check_relay(raw, app, relay, compare_build=compare_build)
    chunks = extract(raw, app, compare_build=compare_build)
    require(render(chunks).encode() == image, "OFF command image differs from TS-D")
    return {"elf_sha256": original["elf_sha256"], "app_sha256": original["app_sha256"],
            "gate": "TS-D-command-window-comparison" if compare_build else "TS-D-command-windows-and-literals",
            "same_pair": original["same_pair"], "application_guarantees_closed": 0,
            "table_sha256": digest(image), "relay_sha256": original["table_sha256"],
            "packets": sum(len(c[3]) for c in chunks), "literals": len(DROM), "calls": len(CALLS)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("app", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compare-build", action="store_true",
                      help="compare windows and literals without requiring the original hashes")
    mode.add_argument("--emit-lean", action="store_true",
                        help="emit the regenerated command table instead of comparing it")
    args = parser.parse_args()
    try:
        raw = args.elf.read_bytes()
        binary = args.app.read_bytes()
        if args.emit_lean:
            check_relay(raw, binary, RELAY.read_bytes())
            print(render(extract(raw, binary)), end="")
        else:
            report = check(raw, binary, IMAGE.read_bytes(), RELAY.read_bytes(),
                           compare_build=args.compare_build)
            print(json.dumps(report, indent=2))
    except (OSError, ELFError, ValueError) as exc:
        parser.exit(2, f"OFF binding rejected: {exc}\n")
