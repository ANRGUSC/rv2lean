"""Check one direct call/jump in the exact linked app and separate open obligations."""
import argparse
from functools import reduce
from operator import xor
from struct import unpack_from
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace

from firmware import select
from firmware_preflight import preflight

ROOT = Path(__file__).resolve().parents[1]


def direct_jump(buf):
    """Untrusted RISC-V operands; Lean must independently decode them."""
    word = int.from_bytes(buf, "little")
    if len(buf) == 4 and word & 127 == 0x6f:
        rd = (word >> 7) & 31
        imm = (((word >> 21) & 1023) << 1) | (((word >> 20) & 1) << 11) | (word & 0xff000)
        return rd, imm - ((word >> 31) << 20)
    if len(buf) == 2 and word & 3 == 1 and word >> 13 in (1, 5):
        def bits(shift, n=1):
            return (word >> shift) & ((1 << n) - 1)
        imm = (bits(8) << 10) | (bits(9, 2) << 8) | (bits(6) << 7)
        imm |= (bits(7) << 6) | (bits(2) << 5) | (bits(11) << 4) | (bits(3, 3) << 1)
        return (1 if word >> 13 == 1 else 0), imm - (bits(12) << 11)
    raise ValueError("instruction is not a supported direct JAL/C.J/C.JAL")


def direct_edge_fields(pc, packet):
    rd, displacement = direct_jump(packet)
    return {"pc": hex(pc), "instruction_hex": packet.hex(),
            "destination": hex((pc + displacement) % (1 << 32)), "width": len(packet),
            "link_register": rd}


def packet_at(base, code, pc):
    start = 0
    while start < len(code):
        width = 4 if code[start] & 3 == 3 else 2
        if start + width > len(code):
            break
        if pc == base + start:
            return code[start:start + width]
        start += width
    raise ValueError("requested call site is not a complete instruction start in the selected function")


def lean_text(code, base, buf, pc, rd, displacement):
    packet = (".half 0x%02x 0x%02x" if len(buf) == 2 else ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)") % tuple(buf)
    width = len(buf)
    dest = (pc + displacement) % (1 << 32)
    link = (pc + width) % (1 << 32)
    values = ", ".join(f"0x{b:02x}" for b in code)
    return f"""import RV2Lean.Compressed
open Machine.RiscV RV2Lean
namespace FirmwareEdgeCertificate

set_option maxRecDepth 8192

-- Selected function bytes, extracted by the host from the pinned ELF/app pair.
def functionBytes : List Byte := [{values}]

def packetAtBoundary : List Byte → Nat → Option C.Packet
  | a :: b :: rest, i =>
    if a.val % 4 = 3 then
      match rest with
      | c :: d :: tail =>
        if i = 0 then some (.full (a,b,c,d))
        else if 4 ≤ i then packetAtBoundary tail (i - 4) else none
      | _ => none
    else if i = 0 then some (.half a b)
    else if 2 ≤ i then packetAtBoundary rest (i - 2) else none
  | _, _ => none

def packet : C.Packet := {packet}

theorem kernel_selected :
    packetAtBoundary functionBytes ({pc} - {base}) = some packet := by
  rfl

theorem independently_decoded :
    C.unpack packet = some ({width}, .jal {rd} ({displacement})) := by
  decide +kernel

theorem selected_instruction_effect (s : State) (entry : s.pc = {pc}) :
    (do
      let selected ← packetAtBoundary functionBytes ({pc} - {base})
      let (width, instruction) ← C.unpack selected
      C.execute width instruction s) =
      some {{write s {rd} {link} with pc := {dest}}} := by
  rw [kernel_selected]
  change (do
    let (width, instruction) ← C.unpack packet
    C.execute width instruction s) = _
  rw [independently_decoded]
  change C.execute {width} (.jal {rd} ({displacement})) s = _
  simp only [C.execute, C.jumpTo, entry] <;> rfl

end FirmwareEdgeCertificate
"""


def derive(raw, binary, symbol, pc, work, expected=None):
    recorded = expected or {}
    identity = preflight(raw, binary, recorded.get("elf_sha256"), recorded.get("app_sha256"))
    # Keep default loader restrictions, including PT_TLS refusal.
    image = work / "input.bin"
    image.write_bytes(binary)
    options = SimpleNamespace(symbol=symbol, include=[], esp32_c3=True, idf_app=image,
                              size=None, address=None)
    selected = {}
    (base, _, offset, code), _ = select(raw, options, selected)
    buf = packet_at(base, code, pc)
    rd, displacement = direct_jump(buf)
    text = (f'-- ELF SHA-256: {identity["elf_sha256"]}\n'
            f'-- App BIN SHA-256: {identity["app_sha256"]}\n'
            + lean_text(code, base, buf, pc, rd, displacement))
    report = {"schema": 2, "status": "checked_single_direct_edge",
              "application_guarantees_closed": 0,
              "elf_sha256": identity["elf_sha256"], "app_sha256": identity["app_sha256"],
              "caller_symbol": symbol, "selected_function_start": hex(base),
              "selected_function_sha256": sha256(code).hexdigest(),
              **direct_edge_fields(pc, buf), "lean_sha256": sha256(text.encode()).hexdigest(),
              "binding": "trusted host ELF/app parsing and SHA-256; kernel-checked slice-to-packet and effect",
              "open": ["callee execution", "return composition", "application property"]}
    return report, text, identity, offset + pc - base


def run_lean(text, work, *, reject=False):
    proof = work / "FirmwareEdgeCertificate.lean"
    proof.write_text(text)
    p = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(proof)],
                       cwd=ROOT, capture_output=True, text=True)
    diagnostic = p.stderr + p.stdout
    if reject:
        if not p.returncode or "rfl" not in diagnostic:
            raise ValueError("changed-instruction negative control did not reject as expected")
    elif p.returncode:
        raise ValueError(diagnostic[-3000:])


def replay(raw, binary, prior, certificate, work):
    if (not isinstance(prior, dict) or prior.get("schema") != 2 or
            not all(isinstance(prior.get(key), str)
                    for key in ("elf_sha256", "app_sha256", "caller_symbol", "pc", "lean_sha256"))):
        raise ValueError("invalid edge replay record")
    record, expected, _, _ = derive(raw, binary, prior["caller_symbol"], int(prior["pc"], 0),
                                    work, expected=prior)
    if any(record.get(key) != prior.get(key) for key in
           ("pc", "caller_symbol", "selected_function_sha256", "instruction_hex",
            "destination", "width", "link_register", "lean_sha256")):
        raise ValueError("edge record does not match the regenerated selection")
    if certificate != expected or sha256(certificate.encode()).hexdigest() != prior["lean_sha256"]:
        raise ValueError("stale or changed Lean module")
    run_lean(certificate, work)
    return {"status": "replayed_single_direct_edge", "application_guarantees_closed": 0,
            "elf_sha256": record["elf_sha256"], "app_sha256": record["app_sha256"],
            "lean_sha256": record["lean_sha256"]}


def changed_pair(raw, binary, identity, pc, elf_offset, width):
    """Negative control: a new internally consistent pair, not a malformed image."""
    matches = [part for section in identity["executable_sections"]
               for part in section["app_parts"]
               if int(part["address"], 16) <= pc < int(part["address"], 16) + part["size"]]
    if len(matches) != 1:
        raise ValueError("cannot map selected instruction's first byte to the app")
    part = matches[0]
    app_offset = part["app_offset"] + pc - int(part["address"], 16)
    new_elf, new_app = bytearray(raw), bytearray(binary)
    flip = 0x08 if width == 2 else 0x80
    new_elf[elf_offset] ^= flip
    new_app[app_offset] ^= flip
    new_app[176:208] = sha256(new_elf).digest()
    pos, checksum = 24, 0xef
    for _ in range(new_app[1]):
        _, size = unpack_from("<II", new_app, pos)
        pos += 8
        checksum = reduce(xor, new_app[pos:pos + size], checksum)
        pos += size
    new_app[-33] = checksum
    new_app[-32:] = sha256(new_app[:-32]).digest()
    return bytes(new_elf), bytes(new_app)


def check_edge(elf, app, symbol, pc, work, proof_out=None):
    raw, binary = elf.read_bytes(), app.read_bytes()
    record, text, identity, offset = derive(raw, binary, symbol, pc, work)
    # Use the exact same path used by subsequent external replayers.
    replay(raw, binary, record, text, work)
    old = bytes.fromhex(record["instruction_hex"])
    width = record["width"]
    new = bytes([old[0] ^ (0x08 if width == 2 else 0x80)]) + old[1:]
    # Keep the old packet/contract but change the slice bytes; kernel extraction
    # must reject even if all host artifact-hash checks are bypassed in this test.
    original = ", ".join(f"0x{b:02x}" for b in old)
    changed = ", ".join(f"0x{b:02x}" for b in new)
    marker = "def functionBytes : List Byte := ["
    start = text.index(marker) + len(marker) + 6 * (pc - int(record["selected_function_start"], 0))
    if text[start:start+len(original)] != original:
        raise ValueError("could not locate the known selected bytes in the emitted slice")
    run_lean(text[:start] + changed + text[start+len(original):], work, reject=True)
    mutated_elf, mutated_binary = changed_pair(raw, binary, identity, pc, offset, width)
    preflight(mutated_elf, mutated_binary)
    try:
        replay(mutated_elf, mutated_binary, record, text, work)
    except ValueError as err:
        if "differs from the recorded build" not in str(err):
            raise
    else:
        raise ValueError("stale certificate accepted on a re-bound changed executable")
    if proof_out is not None:
        if proof_out.suffix != ".lean":
            raise ValueError("proof output must end in .lean")
        with proof_out.open("x") as handle:
            handle.write(text)
    record["negative_control"] = ["kernel_rejected_changed_selected_bytes",
                                  "replay_rejected_valid_rebound_elf_and_bin"]
    return record


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("app_bin", type=Path)
    p.add_argument("--symbol")
    p.add_argument("--pc", type=lambda value: int(value, 0))
    p.add_argument("--proof-out", type=Path, help="write the checked module without replacing an existing file")
    p.add_argument("--replay", nargs=2, type=Path, metavar=("REPORT_JSON", "SOURCE_LEAN"),
                   help="replay an existing certificate against these exact artifact inputs")
    args = p.parse_args(argv)
    if args.replay and (args.symbol is not None or args.pc is not None or args.proof_out is not None):
        p.error("--replay supplies the prior symbol and site; omit generation options")
    if not args.replay and (args.symbol is None or args.pc is None):
        p.error("provide generation options --symbol and --pc, or --replay")
    try:
        with tempfile.TemporaryDirectory(prefix="rv2lean-edge-") as root:
            work = Path(root)
            if args.replay:
                report, source = args.replay
                result = replay(args.elf.read_bytes(), args.app_bin.read_bytes(), json.loads(report.read_text()),
                                source.read_text(), work)
            else:
                result = check_edge(args.elf, args.app_bin, args.symbol, args.pc, work, args.proof_out)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        p.exit(2, f"direct-edge check rejected: {exc}\n")
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
