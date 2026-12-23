"""Validate the actual gateway firmware slice used by the dispatch and counter theorems."""
import argparse
import json
from pathlib import Path
from types import SimpleNamespace

from firmware import select
from firmware_preflight import preflight

EXPECTED = bytes.fromhex("15d93727ca3f832707c885072320f7c815b7")
ADDRESS = 0x42054188
SYMBOL = "_Z10emptyQueuev"


def match_slice(base, code, address=ADDRESS, expected=EXPECTED):
    start = address - base
    if start < 0 or code[start:start + len(expected)] != expected:
        raise ValueError(f"gateway bytes at {address:#x} differ from the reviewed proof")
    return code[start:start + len(expected)]


PARSE_TO_DISPATCH = (
    (SYMBOL, 0x42054156, bytes.fromhex("15c5")),
    (SYMBOL, 0x42054182, bytes.fromhex("2800eff07fdf")),
    ("_Z12jsonDispatchRN18ArduinoJson6185_D19ObjectRefE", 0x42053f7a, bytes.fromhex("0111")),
    ("_Z12jsonDispatchRN18ArduinoJson6185_D19ObjectRefE", 0x42053fbe,
     bytes.fromhex("03c507000dcd83c7370001458deb")),
    ("_Z12jsonDispatchRN18ArduinoJson6185_D19ObjectRefE", 0x42053ffc,
     bytes.fromhex("f2406244232449c9d2444249b249224a05618280")),
)


def selected(raw, app, symbol):
    option = SimpleNamespace(symbol=symbol, include=[], esp32_c3=True,
                             idf_app=app, size=None, address=None)
    (base, _, _, code), _ = select(raw, option, {})
    return base, code


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("app", type=Path)
    args = p.parse_args()
    raw, binary = args.elf.read_bytes(), args.app.read_bytes()
    identity = preflight(raw, binary)
    windows = {SYMBOL: selected(raw, args.app, SYMBOL)}
    chunk = match_slice(*windows[SYMBOL])
    connected = []
    for symbol, pc, expected in PARSE_TO_DISPATCH:
        if symbol not in windows:
            windows[symbol] = selected(raw, args.app, symbol)
        matched = match_slice(*windows[symbol], pc, expected)
        connected.append({"symbol": symbol, "pc": hex(pc), "instruction_hex": matched.hex()})
    print(json.dumps({"elf_sha256": identity["elf_sha256"], "app_sha256": identity["app_sha256"],
                      "symbol": SYMBOL, "pc": hex(ADDRESS), "instruction_hex": chunk.hex(),
                      "parse_to_dispatch": connected,
                      "match": "trusted host check against the reviewed theorem's code slice",
                      "application_guarantees_closed": 0}, indent=2))


if __name__ == "__main__":
    main()
