"""Kernel-check the gateway proof images against paired ELF/BIN function bodies."""
import argparse
from io import BytesIO
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile

from firmware import Symbols, select
import firmware_gateway_publish as publish
from firmware_gateway_counter import PARSE_TO_DISPATCH, SYMBOL
from firmware_gateway_queue import NORMAL, PRODUCER
from firmware_preflight import digest, preflight

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "benchmarks" / "firmware-c3"
SYMBOLS = {role: symbol for role, symbol, _, _ in NORMAL}
DISPATCH = PARSE_TO_DISPATCH[-1][0]

PUBLICATION = {
    "prologue": DISPATCH, "topicTest": DISPATCH, "epilogue": DISPATCH,
    "getMember": ("_ZN18ArduinoJson6185_D115objectGetMemberINS_13StringAdapterIPKcLb0EvEEE"
                  "EPNS_11VariantDataEPKNS_14CollectionDataET_"),
    "getSlot": ("_ZNK18ArduinoJson6185_D114CollectionData7getSlotINS_13StringAdapterIPKcLb0EvEEE"
                "EPNS_11VariantSlotET_.isra.0"),
    "safeCompare": "_ZN18ArduinoJson6185_D111safe_strcmpEPKcS1_",
    "nextSlot": "_ZN18ArduinoJson6185_D111VariantSlot4nextEv",
    "compareHead": "strcmp", "compareDifferent": "strcmp", "compareTail": "strcmp",
}

# Symbol, start PC, reviewed byte count. The bytes themselves come only from the
# supplied artifact. Even identical or overlapping images are checked separately.
IMAGES = {
    "GatewayContentHeap.create": (
        "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE9_M_createERjj.isra.0",
        0x42036788, 72),
    "GatewayContentHeap.bulk": ("memcpy", 0x40391eb2, 90),
    "GatewayGuard.producerGuard": (PRODUCER, 0x42055426, 62),
    "GatewayGuard.producerLog": (PRODUCER, 0x42055464, 46),
    "GatewayGuard.producerCount": (PRODUCER, 0x4205549a, 58),
    "GatewayGuard.producerTake": (PRODUCER, 0x420554d4, 112),
    "GatewayGuard.producerExit": (PRODUCER, 0x42055582, 16),
    "GatewayGuard.consumerGuard": (SYMBOL, 0x42054026, 70),
    "GatewayGuard.consumerTake": (SYMBOL, 0x4205406c, 86),
    "GatewayGuard.consumerCheck": (SYMBOL, 0x420540c2, 12),
    "GatewayGuard.consumerExit": (SYMBOL, 0x4205419a, 16),
    "GatewayPublishJoined.afterParser": (SYMBOL, 0x42054114, 30),
    "GatewayPublishJoined.give": (SYMBOL, 0x4205413a, 18),
    "GatewayPublishJoined.afterGive": (SYMBOL, 0x4205414c, 10),
    "GatewayPublishJoined.errorConversion": (
        "_ZNK18ArduinoJson6185_D120DeserializationErrorcvMS0_KFvvEEv.isra.0", 0x4205118e, 22),
    "GatewayQueueScenario.pushCaller": (PRODUCER, 0x42055544, 24),
    "GatewayQueueLocal.copyCtor": (SYMBOLS["copy_constructor"], 0x420371cc, 78),
    "GatewayQueueLocal.copyOne": (SYMBOLS["copy_one"], 0x4201c018, 28),
    "GatewayJSON.copyWords": ("memcpy", 0x40391e78, 58),
    "GatewayJSON.copyTail": ("memcpy", 0x40391f32, 24),
    "GatewayEdge.edgeCaller": (PRODUCER, 0x42055578, 10),
    "GatewayEdge.popFull": (SYMBOLS["pop_same_block"], 0x42051e56, 70),
    "GatewayEdge.pushAux": (
        "_ZNSt5dequeINSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEESaIS5_EE16_M_push_back_auxIJRKS5_EEEvDpOT_",
        0x420526ce, 228),
    "GatewayEdge.distance": (
        "_ZStmiRKSt15_Deque_iteratorINSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEERS5_PS5_ESA_",
        0x420523b0, 60),
    "GatewayQueueLocal.pushPostCopy": (PRODUCER, 0x4205555c, 6),
    "GatewayScheduleWitness.giveProducer": (PRODUCER, 0x42055562, 22),
    "GatewayQueueLocal.readFront": (SYMBOL, 0x420540d6, 24),
    "GatewayQueueScenario.parserCaller": (SYMBOL, 0x420540d6, 62),
    "GatewayQueueScenario.popCaller": (SYMBOL, 0x42054132, 8),
    "GatewayQueueLocal.pop": (SYMBOLS["pop_same_block"], 0x42051e56, 36),
    "GatewayQueueLocal.dispose": (SYMBOLS["string_dispose"], 0x4201c568, 26),
    "GatewayParseDispatch.guardCode": (SYMBOL, 0x42054156, 2),
    "GatewayParseDispatch.callCode": (SYMBOL, 0x42054182, 6),
    "GatewayParseDispatch.dispatchCode": (DISPATCH, 0x42053f7a, 2),
    "GatewayMQTTGate.code": (DISPATCH, 0x42053fbe, 14),
    "GatewayCleanupWitness.flagCode": (DISPATCH, 0x42053fbe, 14),
    "GatewayCleanupWitness.epilogue": (DISPATCH, 0x42053ffc, 20),
    "GatewayCleanupWitness.callerResume": (SYMBOL, 0x42054188, 2),
    "GatewayDispatchReturn.block": (SYMBOL, 0x42054188, 18),
    **{f"GatewayPublishImage.{name}": (PUBLICATION[name], pc, end - pc)
       for name, pc, end in publish.BODY},
}

# Derive packets from complete symbols in the kernel. Starting in the second
# half of a wide instruction, or ending partway through one, returns none.
BIND = """
open Machine.RiscV RV2Lean
namespace GatewayArtifact
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def packets : List Byte → Nat → Nat → Option (List C.Packet)
  | _, 0, 0 => some []
  | a :: b :: rest, skip, size =>
    if a.val % 32 = 31 then none
    else if a.val % 4 = 3 then
      match rest with
      | c :: d :: tail =>
        if skip ≥ 4 then packets tail (skip - 4) size
        else if skip = 0 ∧ size ≥ 4 then
          (packets tail 0 (size - 4)).map (.full (a,b,c,d) :: ·)
        else none
      | _ => none
    else if skip ≥ 2 then packets rest (skip - 2) size
    else if skip = 0 ∧ size ≥ 2 then
      (packets rest 0 (size - 2)).map (.half a b :: ·)
    else none
  | _, _, _ => none

def extract (code : List Byte) (base pc size : Nat) : Option C.Image :=
  if base ≤ pc ∧ base % 2 = 0 ∧ 0 < size ∧ pc + size ≤ 2^32 then
    (packets code (pc-base) size).map (fun text => ⟨pc, pc, text⟩)
  else none

def leading : Option C.Image → Option Byte
  | some ⟨_, _, .half a _ :: _⟩ => some a
  | some ⟨_, _, .full (a,_,_,_) :: _⟩ => some a
  | _ => none

theorem unequal {a b : Option C.Image} (h : leading a ≠ leading b) : a ≠ b :=
  fun e => h (congrArg leading e)

example : packets [0x1f,0,0,0] 0 4 = none := by rfl
example : packets [0x03,0,0,0] 2 2 = none := by rfl
example : packets [0x03,0,0,0] 0 2 = none := by rfl
"""


def certificate(functions):
    modules = sorted({name.split(".")[0] for name in IMAGES})
    lines = [f"import {module}" for module in modules] + [BIND]
    labels = {}
    for index, (symbol, (_, data)) in enumerate(sorted(functions.items())):
        labels[symbol] = f"fn{index}"
        values = ", ".join(f"0x{b:02x}" for b in data)
        lines.append(f"def fn{index} : List Byte := [{values}]")
    windows = []
    for name, (symbol, pc, size) in IMAGES.items():
        base, data = functions[symbol]
        offset = pc - base
        if not (0 <= offset <= len(data) - size and size > 0):
            raise ValueError(f"{name}: extent outside {symbol}")
        windows.append({"image": name, "symbol": symbol, "pc": hex(pc),
                        "instruction_hex": data[offset:offset+size].hex()})
        label = name.replace(".", "_")
        bounds = f"{base:#x} {pc:#x} {size}"
        lines.append(f"theorem {label} : extract {labels[symbol]} {bounds} = some {name} := by rfl")
        # Alter one operand bit without changing the instruction width.
        altered = f"({labels[symbol]}.set {offset} {data[offset] ^ 0x80})"
        lines.append(f"theorem {label}_mutation : extract {altered} {bounds} ≠ some {name} "
                     ":= unequal (by decide +kernel)")
    return "\n".join(lines + ["end GatewayArtifact", ""]), windows


def functions_for_images(raw, app):
    # The linker emits four identically named getSlot clones. Never select the
    # first match. Require one sized symbol covering all of its requested PCs.
    table = Symbols(ELFFile(BytesIO(raw)))
    functions = {}
    for symbol in sorted({v[0] for v in IMAGES.values()}):
        ranges = [(pc, size) for sym, pc, size in IMAGES.values() if sym == symbol]
        matches = [(base, n) for base, n in table.names[symbol]
                   if all(base <= pc and pc + size <= base + n for pc, size in ranges)]
        if len(matches) != 1:
            raise ValueError(f"no unique containing function for {symbol}")
        base, length = matches[0]
        options = SimpleNamespace(symbol=None, include=[], esp32_c3=True, idf_app=app,
                                  size=length, address=base)
        (start, _, _, code), _ = select(raw, options, {})
        functions[symbol] = start, code
    return functions


def derive(raw, binary, work, prior=None, require_original=False):
    old = {} if prior is None else prior
    if not isinstance(old, dict):
        raise ValueError("invalid prior report")
    identity = preflight(raw, binary, old.get("elf_sha256"), old.get("app_sha256"))
    rendered, pair = publish.extract(raw, binary, require_original)
    if rendered.encode() != publish.TARGET.read_bytes():
        raise ValueError("dispatch data or code differs from the checked Lean image")
    # Use exactly the preflighted input even if the original file is replaced.
    app = work / "app.bin"
    app.write_bytes(binary)
    functions = functions_for_images(raw, app)
    source, windows = certificate(functions)
    report = {
        "schema": 1, "gate": "kernel_image_equality", "application_guarantees_closed": 0,
        "elf_sha256": identity["elf_sha256"], "app_sha256": identity["app_sha256"],
        "original_pair": pair == publish.ORIGINAL, "lean_sha256": digest(source.encode()),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "proof_sources": {f.name: digest(f.read_bytes()) for f in sorted(SOURCES.glob("Gateway*.lean"))},
        "images": windows, "negative_control": "first byte of every image changed independently",
        "trust": "host ELF/BIN and symbol selection; Lean checks packet boundaries and image equality",
    }
    if prior is not None and prior != report:
        raise ValueError("stale or altered gateway replay report")
    return source, report


def check(source, work):
    proof = work / "GatewayArtifact.lean"
    proof.write_text(source)
    p = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(proof)],
                       cwd=ROOT, capture_output=True, text=True)
    if p.returncode:
        raise ValueError((p.stdout + p.stderr)[-3000:])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("app", type=Path)
    parser.add_argument("--replay", type=Path, help="require exact previous artifacts and report")
    parser.add_argument("--require-original", action="store_true",
                        help="require the exact GW-D development ELF and BIN")
    args = parser.parse_args(argv)
    try:
        prior = json.loads(args.replay.read_text()) if args.replay else None
        if args.replay and not isinstance(prior, dict):
            raise ValueError("invalid prior report")
        with tempfile.TemporaryDirectory(prefix="rv2lean-gateway-") as directory:
            work = Path(directory)
            source, report = derive(args.elf.read_bytes(), args.app.read_bytes(), work, prior,
                                    args.require_original)
            subprocess.run(["lake", "build", *sorted({key.split(".")[0] for key in IMAGES})], cwd=ROOT, check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            check(source, work)
    except (OSError, ValueError, ELFError, subprocess.CalledProcessError) as exc:
        why = exc.output[-3000:] if isinstance(exc, subprocess.CalledProcessError) else str(exc)
        parser.exit(2, f"gateway replay rejected: {why}\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
