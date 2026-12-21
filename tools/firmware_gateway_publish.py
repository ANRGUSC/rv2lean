"""Reconstruct the Lean dispatch witness image from a paired gateway ELF and BIN."""
import argparse
import json
from pathlib import Path

from firmware_preflight import preflight
from idf import inspect

ORIGINAL = ("1c7f1cafd589e27cc12e9e4b1ff834676434189d7925bd8a466976fbf5fce83b",
            "7051d62967dc8622a6ce798fd5e7f7229dc3a5255f77b8d81f88c2ff4c1d402d")
TARGET = Path(__file__).resolve().parents[1] / "benchmarks/firmware-c3/GatewayPublishImage.lean"

# Prefix through stack allocation, and the caller's complete counter window.
# Rebinding the shared Lean constants prevents an independent byte table
# from silently drifting from the actual theorems.
BOUNDARIES = (
    ("GatewayParseDispatch.guardCode", 0x42054156, 2),
    ("GatewayParseDispatch.callCode", 0x42054182, 6),
    ("GatewayParseDispatch.dispatchCode", 0x42053F7A, 2),
    ("GatewayDispatchReturn.block", 0x42054188, 18),
)
# Only code paths needed for a topic-only object, with MQTT disabled or offline.
BODY = (
    ("prologue", 0x42053F7C, 0x42053FCC),
    ("topicTest", 0x42053FD4, 0x42053FE4),
    ("epilogue", 0x42053FFC, 0x42054010),
    ("getMember", 0x42037A48, 0x42037A52),
    ("getSlot", 0x420368A8, 0x420368D4),
    ("safeCompare", 0x42036834, 0x42036850),
    ("nextSlot", 0x42036850, 0x42036860),
    ("compareHead", 0x40392106, 0x40392144),
    ("compareDifferent", 0x40392196, 0x403921D4),
    ("compareTail", 0x403921EC, 0x403921F8),
)
LITERALS = (("origin", 0x3C18779C), ("topic", 0x3C1876FC))


def window(parts, pc, size):
    matches = [data[pc-base:pc-base+size] for base, data in parts
               if base <= pc and pc+size <= base+len(data)]
    if len(matches) != 1:
        raise ValueError(f"missing or ambiguous bytes at {pc:#x}")
    return matches[0]


def image(pc, data):
    packets = []
    while data:
        width = 4 if data[0] & 3 == 3 else 2
        if len(data) < width or data[0] & 31 == 31:
            raise ValueError(f"incomplete or unsupported instruction in window {pc:#x}")
        args = [f"0x{x:02x}" for x in data[:width]]
        packets.append(".half " + " ".join(args) if width == 2 else ".full (" + ", ".join(args) + ")")
        data = data[width:]
    rows = [", ".join(packets[i:i+3]) for i in range(0, len(packets), 3)]
    return f"⟨{pc:#x}, {pc:#x},\n  [" + ",\n   ".join(rows) + "]⟩"


def render(code, drom):
    lines = ["import GatewayParseDispatch", "import GatewayDispatchReturn", "",
             "-- Generated from GW-D by tools/firmware_gateway_publish.py.",
             "namespace GatewayPublishImage", "open RV2Lean", ""]
    for name, pc, size in BOUNDARIES:
        lines.extend([f"example : {name} = {image(pc, window(code, pc, size))} := rfl", ""])
    for name, pc, end in BODY:
        lines.extend([f"def {name} : C.Image := {image(pc, window(code, pc, end-pc))}", ""])
    for name, addr in LITERALS:
        data = window(drom, addr, 8)
        if data.split(b"\0", 1)[0] != name.encode():
            raise ValueError(f"unexpected {name} literal at {addr:#x}")
        lines.append(f'def {name}Key : DataSegment := ⟨⟨{addr:#x}, 8, false⟩, "{data.hex()}"⟩')
    lines += ["", "def body := [" + ", ".join(name for name, _, _ in BODY) + "]",
              "", "end GatewayPublishImage", ""]
    return "\n".join(lines)


def extract(raw, app, require_original=False):
    report = preflight(raw, app, *(ORIGINAL if require_original else (None, None)))
    code = [(int(s["address"], 16), raw[s["elf_offset"]:s["elf_offset"]+s["size"]])
            for s in report["executable_sections"]]
    # The DROM keys are loaded from the actual app segments, not from
    # separately assumed text. Reuse the image parser's checked mapping.
    entry = int(report["entry"], 16)
    data = inspect(app, raw, entry, (entry, None, None, window(code, entry, 2)), {})
    drom = [(addr, payload) for addr, _, writable, payload in data if not writable]
    return render(code, drom), (report["elf_sha256"], report["app_sha256"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("app", type=Path)
    parser.add_argument("--require-original", action="store_true",
                        help="reject any change to either full development artifact")
    args = parser.parse_args()
    try:
        source, pair = extract(args.elf.read_bytes(), args.app.read_bytes(), args.require_original)
        if source.encode() != TARGET.read_bytes():
            raise ValueError("dispatch windows or data differ from the checked Lean image")
    except (OSError, ValueError) as exc:
        parser.exit(2, f"gateway dispatch binding rejected: {exc}\n")
    print(json.dumps({"elf_sha256": pair[0], "app_sha256": pair[1], "original_pair": pair == ORIGINAL,
                      "code_windows": len(BOUNDARIES)+len(BODY), "drom_keys": len(LITERALS),
                      "gate": "dispatch-windows-only", "application_guarantees_closed": 0}, indent=2))


if __name__ == "__main__":
    main()
