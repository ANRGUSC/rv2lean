"""Bind reviewed gateway push, copy and pop windows to a paired OpenMQTTGateway ELF and BIN."""
import argparse
import json
from pathlib import Path

from firmware_gateway_counter import SYMBOL, match_slice, selected
from firmware_preflight import digest, preflight

# Recovered from gateway-c3-intake artifact 17376439496, in memory byte order.
WINDOWS = (
    ("take_and_test", 0x42054088, bytes.fromhex(
        "03a549c62ec68565938585bb978033fee780c09c0ded")),
    ("front_reader_and_parser_call", 0x420540d6, bytes.fromhex(
        "37bac93f93078a639c47225680009443d84332d652563697a28532d8c8082946"
        "b6d4bad6230c010223040104caca23020106a3080106cada02ddeff02fc4")),
    ("pop_and_release", 0x42054132, bytes.fromhex(
        "13058a63efd01fd203a549c6814601468145977033fee7808033")),
)

PRODUCER = "_Z17enqueueJsonObjectRKN18ArduinoJson6185_D118StaticJsonDocumentILj1024EEEi"


NORMAL = (
    ("push_copy_and_increment", PRODUCER, 0x42055544, bytes.fromhex(
        "37b7c93f130487631c50084cca85a1176302f502ef105ec71c4ce1071ccc")),
    ("copy_constructor", "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEC1ERKS4_",
     0x420371cc, bytes.fromhex(
        "d041797122d426d24ad02a8406d6210508c032cebd4703a90500b28463fbc700"
        "8145680832c6eff06fd9f244324608c004c4ca85ef409ee11c4044c0a6972380"
        "0700b25022549254025945618280")),
    ("copy_one", "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE7_S_copyEPcPKcj",
     0x4201c018, bytes.fromhex("05486317060183c705002300f500828009c6176337fe6700e3e48280")),
    ("pop_same_block", "_ZNSt5dequeINSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEESaIS5_EE9pop_frontEv",
     0x42051e56, bytes.fromhex("411122c42a841c48084506c6a117630bf500efa00cf01c44e107b2401cc4224441018280")),
    ("string_dispose", "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE10_M_disposeEv",
     0x4201c568, bytes.fromhex("aa870841138787006308e5008c47850517731100670043e18280")),
)


def bind_normal(windows):
    return [
        {"role": name, "symbol": symbol, "pc": hex(pc),
         "instruction_hex": match_slice(*windows[symbol], pc, code).hex()}
        for name, symbol, pc, code in NORMAL
    ]


def bind_windows(base, code):
    return [
        {"role": name, "pc": hex(pc),
         "instruction_hex": match_slice(base, code, pc, expected).hex()}
        for name, pc, expected in WINDOWS
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("app", type=Path)
    args = parser.parse_args()
    raw, binary = args.elf.read_bytes(), args.app.read_bytes()
    identity = preflight(raw, binary)
    consumer = bind_windows(*selected(raw, args.app, SYMBOL))
    producer_pc, producer_code = selected(raw, args.app, PRODUCER)
    normal = {symbol: selected(raw, args.app, symbol) for _, symbol, _, _ in NORMAL}
    print(json.dumps({
        "gate": "byte-binding-not-semantic-refinement",
        "elf_sha256": identity["elf_sha256"],
        "app_sha256": identity["app_sha256"],
        "consumer_symbol": SYMBOL,
        "consumer_windows": consumer,
        "normal_path_windows": bind_normal(normal),
        "producer_symbol": PRODUCER,
        "producer_entry": hex(producer_pc),
        "producer_size": len(producer_code),
        "producer_sha256": digest(producer_code),
        "application_guarantees_closed": 0,
    }, indent=2))


if __name__ == "__main__":
    main()
