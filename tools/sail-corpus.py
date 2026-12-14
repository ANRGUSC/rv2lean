"""Emit Lean obligations for code words, without supplying decoded answers."""
from pathlib import Path
import argparse
import struct

ROOT = Path(__file__).resolve().parents[1]
# tests/opcodes.S linked by tests/coverage.sh, in issue order.
OPS = [int(s, 16) for s in """
12345537 54321597 0a8000ef feb50ae3 0ab51063 feb546e3 08b55c63 feb562e3
08b57863 fff58503 0015c503 ffe59503 0025d503 ffc5a503 fea58fa3 00a59123
fea5ae23 80058513 7ff5a513 fff5b513 fff5c513 fff5e513 07f5f513 01f59513
0015d513 41f5d513 00c58533 40c58533 00c59533 00c5a533 00c5b533 00c5c533
00c5d533 40c5d533 00c5e533 00c5f533 02c58533 02c59533 02c5a533 02c5b533
02c5c533 02c5d533 02c5e533 02c5f533 00008067
""".split()]


def segment(path):
    """Use the sole executable load segment of a pinned ELF32 fixture."""
    raw = path.read_bytes()
    off, = struct.unpack_from("<I", raw, 28)
    step, count = struct.unpack_from("<HH", raw, 42)
    segments = [struct.unpack_from("<8I", raw, off + i * step) for i in range(count)]
    (_, start, base, _, size, _, _, _), = [s for s in segments if s[0] == 1 and s[6] == 5]
    stop = start + size
    if raw[:6] != b"\x7fELF\x01\x01" or stop > len(raw) or size == 0:
        raise ValueError(f"bad ELF32 fixture {path}")
    entry, = struct.unpack_from("<I", raw, 24)
    return base, entry, raw[start:stop]


def packets(path):
    _, _, raw = segment(path)
    start, stop = 0, len(raw)
    while start < stop:
        width = 4 if raw[start] & 3 == 3 else 2
        if start + width > stop:
            raise ValueError(f"truncated packet in {path}")
        yield width, int.from_bytes(raw[start:start + width], "little")
        start += width


def emit_images(images):
    """Specialize replay_sound to the actual packet list at each load address."""
    print("""import Words
import Halves
import Replay
open Bridge.Decoder RV2Lean.C
namespace Bridge.Mixed
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
""")
    names = []
    for path in images:
        module = ("IMC_" if path.parent.name == "imc" else "IM_") + path.stem
        base, entry, _ = segment(path)
        cells, proofs = [], []
        for size, w in packets(path):
            byte = [f"0x{b:02x}" for b in w.to_bytes(size, "little")]
            cells.append(".half " + " ".join(byte) if size == 2 else ".full (" + ",".join(byte) + ")")
            proofs.append(f"cover_cons packet_{w:08x} (")
        chain = "\n    ".join(proofs) + "by simp" + ")" * len(proofs)
        names.append("``" + module + "_replay")
        print(f"""def {module} : Image :=
  ⟨{base:#x},{entry:#x},[{", ".join(cells)}]⟩

theorem {module}_covered : ∀ p ∈ {module}.text, Covered p := by
  unfold {module}
  dsimp only
  exact {chain}

theorem {module}_replay (n : Nat) (s t : CPU) (ok : replay {module} n s = some t) :
    run {module} n s = some t :=
  replay_sound {module} {module}_covered n s t ok
""")
    print("""
open Lean in
run_meta do
  let pinned ← collectAxioms ``Bridge.add_word
  for name in [""" + ", ".join(names) + """] do
    let actual ← collectAxioms name
    unless actual.all pinned.contains do
      throwError "Unexpected dependencies for {name} in {actual}"
  logInfo "Checked """ + str(len(names)) + """ image replay proofs"
end Bridge.Mixed""")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check-ops", type=Path)
    ap.add_argument("--half", action="store_true")
    ap.add_argument("--images", action="store_true")
    args = ap.parse_args()
    if args.check_ops:
        if list(packets(args.check_ops)) != [(4, w) for w in OPS]:
            raise ValueError("Sail word list and assembled opcodes.S differ")
        return
    images = sorted((ROOT / "artifacts").glob("**/*.elf"))
    if len(images) != 18:
        raise ValueError("review changes to the ELF corpus")
    if args.images:
        emit_images(images)
        return
    words = {w for path in images for size, w in packets(path) if size == (2 if args.half else 4)}
    if not args.half:
        words.update(OPS)
        # FENCE iorw,iorw, ECALL and EBREAK. These are model-only tests.
        words.update([0x0ff0000f, 0x00000073, 0x00100073])
    if not words:
        raise ValueError("empty decoder corpus")
    print("import Decoder")
    if args.half:
        print("import Mixed")
    print("""
open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge.Decoder
set_option maxRecDepth 65000
set_option maxHeartbeats 4000000
""")
    proofs = []
    for w in sorted(words):
        name = f"packet_{w:08x}"
        proofs.append("``" + name)
        predicate = "HalfOK" if args.half else "WordOK"
        print(f"""theorem {name} : {predicate} {w:#x} := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro s cfg""")
        if args.half:
            print("""  have hc := Mixed.enabled s cfg.isa
  repeat' sailQuery [hc]
  rfl""")
        else:
            print("""  have hp := pause_guard s
  have hl := landing_guard s cfg.toConfigured
  have hm := enabledM s cfg
  have hu := enabledMul s cfg
  repeat' sailQuery [hp hl hm hu]
  rfl""")
    print("""
open Lean in
run_meta do
  let allowed ← collectAxioms ``Bridge.add_word
  for name in [""" + ", ".join(proofs) + """] do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected dependency {ax} in {name}"
  logInfo "Checked """ + str(len(words)) + " distinct " + predicate + """ decoder results"
end Bridge.Decoder""")


if __name__ == "__main__":
    main()
