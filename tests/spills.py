"""Produce the multi-spill module. pipeline.sh checks it once with Lean."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import calls
import lift
from structured import Layout

out = Path(sys.argv[1])
raw = (out / "shared.elf").read_bytes()
module = lift.generate(raw, "Shared")
if "def callMemory " not in module or "theorem call_in_bounds" not in module:
    raise RuntimeError("missing total multi-spill summary")
(out / "Shared.lean").write_text(module)

# Adversarial changes to decoded hints. All collisions must fall back,
# even if the store and load still have matching offsets.
if int.from_bytes(raw[36:40], "little") == 0:
    base, entry, _, code = lift.extract(raw)
    program = lift.decode(code, base)
    start = (entry-base) // 4
    def summarize(ops):
        return calls.compose(Layout(base, ops, start=start), start, lift.alu)
    assert summarize(program)
    slots = {ins.args[1]: ins.args[2] for ins in program[start:]
             if ins.op == "sw" and ins.args[0] == 2}
    assert set(slots) == {1, 8, 9}
    for bad in [slots[8], -4, 3, 16]:
        def change(ins):
            if ((ins.op == "sw" and ins.args[:2] == (2,9)) or
                (ins.op == "lw" and ins.args[:2] == (9,2))):
                return lift.Insn(ins.op, (*ins.args[:2], bad))
            return ins
        if summarize([change(ins) for ins in program]):
            raise RuntimeError(f"invalid slot at offset {bad} accepted")
