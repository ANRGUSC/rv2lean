"""Check one direct call/jump in the exact linked app and separate open obligations."""
import argparse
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


def lean_text(buf, pc, rd, displacement):
    packet = (".half 0x%02x 0x%02x" if len(buf) == 2 else ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)") % tuple(buf)
    width = len(buf)
    dest = (pc + displacement) % (1 << 32)
    link = (pc + width) % (1 << 32)
    return f"""import RV2Lean.Compressed
open Machine.RiscV RV2Lean
namespace FirmwareEdgeCertificate

def packet : C.Packet := {packet}

theorem independently_decoded :
    C.unpack packet = some ({width}, .jal {rd} ({displacement})) := by
  rfl

theorem selected_instruction_effect (s : State) (entry : s.pc = {pc}) :
    (do
      let (width, instruction) ← C.unpack packet
      C.execute width instruction s) =
      some {{write s {rd} {link} with pc := {dest}}} := by
  rw [independently_decoded]
  change C.execute {width} (.jal {rd} ({displacement})) s = _
  simp only [C.execute, C.jumpTo, entry] <;> rfl

end FirmwareEdgeCertificate
"""


def check_edge(elf, app, symbol, pc, work, proof_out=None):
    raw, binary = elf.read_bytes(), app.read_bytes()
    identity = preflight(raw, binary)
    # Keep certificate loader restrictions, including default TLS refusal.
    # Use a private immutable working copy of the bytes already inspected.
    image = work / "input.bin"
    image.write_bytes(binary)
    options = SimpleNamespace(symbol=symbol, include=[], esp32_c3=True, idf_app=image,
                              size=None, address=None)
    selected = {}
    (base, _, _, code), _ = select(raw, options, selected)
    buf = packet_at(base, code, pc)
    rd, displacement = direct_jump(buf)
    text = (f'-- ELF SHA-256: {identity["elf_sha256"]}\n'
            f'-- App BIN SHA-256: {identity["app_sha256"]}\n'
            + lean_text(buf, pc, rd, displacement))
    proof = work / "FirmwareEdgeCertificate.lean"
    proof.write_text(text)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(proof)],
                   cwd=ROOT, check=True)
    bad = bytes([buf[0] ^ (0x08 if len(buf) == 2 else 0x80)]) + buf[1:]
    proof.write_text(lean_text(bad, pc, rd, displacement))
    rejection = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(proof)],
                               cwd=ROOT, capture_output=True, text=True)
    if rejection.returncode == 0 or "independently_decoded" not in (rejection.stderr + rejection.stdout) and "rfl" not in (rejection.stderr + rejection.stdout):
        raise ValueError("changed-instruction negative control did not reject for the expected reason")
    if proof_out is not None:
        if proof_out.suffix != ".lean":
            raise ValueError("proof output must end in .lean")
        with proof_out.open("x") as handle:
            handle.write(text)
    return {"status": "checked_single_direct_edge", "application_guarantees_closed": 0,
            "elf_sha256": identity["elf_sha256"], "app_sha256": identity["app_sha256"],
            "caller_symbol": symbol, "pc": hex(pc), "instruction_hex": buf.hex(),
            "destination": hex((pc + displacement) % (1 << 32)), "width": len(buf),
            "link_register": rd, "lean_sha256": sha256(text.encode()).hexdigest(),
            "negative_control": "changed_instruction_rejected",
            "open": ["callee execution", "return composition", "application property"]}


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("app_bin", type=Path)
    p.add_argument("--symbol", required=True)
    p.add_argument("--pc", required=True, type=lambda value: int(value, 0))
    p.add_argument("--proof-out", type=Path, help="write the checked module without replacing an existing file")
    args = p.parse_args(argv)
    try:
        with tempfile.TemporaryDirectory(prefix="rv2lean-edge-") as root:
            result = check_edge(args.elf, args.app_bin, args.symbol, args.pc, Path(root), args.proof_out)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        p.exit(2, f"direct-edge check rejected: {exc}\n")
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
