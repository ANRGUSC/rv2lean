"""RV32IMC ELF producer. Instruction width, decoding and all effects are rechecked in Lean."""


def generate(raw, name, image, decode, action, lit, cond, branches, scalar, require):
    import hashlib
    base, entry, offset, code = image
    offsets, widths, cells = [], [], []
    cursor = 0
    while cursor < len(code):
        w = 4 if code[cursor] & 3 == 3 else 2
        require(cursor+w <= len(code), f"truncated instruction at 0x{base+cursor:x}")
        buf = code[cursor:cursor+w]
        offsets.append(cursor)
        widths.append(w)
        cells.append((".half 0x%02x 0x%02x" if w == 2 else ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)") % tuple(buf))
        cursor += w
    require(entry-base in offsets, "entry splits an instruction")
    program = decode(code, base, offsets)
    blocks, ops = [], []
    for pc, w, ins in zip(offsets, widths, program):
        op, a = ins.op, ins.args
        if op in branches:
            test = cond(ins, lambda r: f"(read s {r})")
            result = f"C.choose s {w} {lit(a[2])} ({test})"
        elif op in ("jal", "jalr"):
            result = action(ins).replace("jump s ", f"C.jumpTo s {w} ", 1)
        else:
            result = f"C.data {w} s ({action(ins)})"
        blocks.append(f"/- {base+pc:08x} {ins.pretty()} -/ ({w}, fun s => {result})")
        ops.append(f"({w}, .{op} " + " ".join(map(lit, a)) + ")")
    sep = ",\n    "
    body = f"""-- RV32IMC. ELF SHA-256 {hashlib.sha256(raw).hexdigest()}  file offset {offset}
import RV2Lean.Compressed

open Machine.RiscV RV2Lean
namespace {name}
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x{base:08x}
  entry := 0x{entry:08x}
  text := [
    {sep.join(cells)} ]

def blocks : C.Plan := [
    {sep.join(blocks)} ]

theorem checked : C.Valid image blocks := by
  apply C.validate [{", ".join(ops)}]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

"""
    return body, scalar(program, offsets.index(entry-base), offsets, widths)
