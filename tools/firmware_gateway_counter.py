"""Validate the actual gateway firmware slice used by the counter-resume theorem."""
import argparse
import json
from pathlib import Path
from types import SimpleNamespace

from firmware import select
from firmware_preflight import preflight

EXPECTED = bytes.fromhex("15d93727ca3f832707c885072320f7c815b7")
ADDRESS = 0x42054188
SYMBOL = "_Z10emptyQueuev"


def match_slice(base, code):
    start = ADDRESS - base
    if start < 0 or code[start:start + len(EXPECTED)] != EXPECTED:
        raise ValueError("gateway counter return bytes differ from the reviewed proof")
    return code[start:start + len(EXPECTED)]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("app", type=Path)
    args = p.parse_args()
    raw, binary = args.elf.read_bytes(), args.app.read_bytes()
    identity = preflight(raw, binary)
    option = SimpleNamespace(symbol=SYMBOL, include=[], esp32_c3=True,
                             idf_app=args.app, size=None, address=None)
    (base, _, _, code), _ = select(raw, option, {})
    chunk = match_slice(base, code)
    print(json.dumps({"elf_sha256": identity["elf_sha256"], "app_sha256": identity["app_sha256"],
                      "symbol": SYMBOL, "pc": hex(ADDRESS), "instruction_hex": chunk.hex(),
                      "match": "trusted host check against the reviewed theorem's code slice",
                      "application_guarantees_closed": 0}, indent=2))


if __name__ == "__main__":
    main()
