"""Exercise the untrusted rank search and kernel-check its resulting contract."""
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import lift
from cfg import CFG
from deep import enrich, infer
from probe import search


# Two latches at one header. Each inner step subtracts 100. On exhaustion,
# restart at 200 and decrement the outer counter. Neither individual word
# strictly decreases each time, and coefficients bounded by 64 cannot
# compensate for the reset. This trace is a hint, not a proof assumption.
CODE = struct.pack("<7I",
                   0x00058663,   # beq  a1, zero, +12
                   0xf9c58593,   # addi a1, a1, -100
                   0xff9ff06f,   # jal  zero, -8
                   0xfff50513,   # addi a0, a0, -1
                   0x0c800593,   # addi a1, zero, 200
                   0xfe0516e3,   # bne  a0, zero, -20
                   0x00008067)   # ret

# Minimal ELF32 executable with one RX segment, no symbols or sections.
ELF = (struct.pack("<16sHHIIIIIHHHHHH", b"\x7fELF\x01\x01\x01", 2, 243, 1, 4096,
                   52, 0, 0, 52, 32, 1, 0, 0, 0) +
       struct.pack("<8I", 1, 84, 4096, 4096, len(CODE), len(CODE), 5, 4) + CODE)
RANK = "4294967296 * v.get 10 + v.get 11"


def samples(pairs):
    return [[0]*10 + [a, b] + [0]*20 for a, b in pairs]


class Ranking(unittest.TestCase):
    def generate(self):
        with patch.object(lift, "prepared", True):
            ops = lift.decode(CODE, 4096)
            graph = CFG(ops, list(range(4096, 4096+len(CODE), 4)), 0)
            plan = search(graph, (2,200,1,1,1,1,1,1), 0, {}, 100)
            self.assertEqual(plan["steps"], 21)
            report = dict(rescue="latch", witnessed=True)
            enrich(graph, [plan], report)
            code = lift.generate(ELF, "Rows", report=report)
        self.assertEqual(report["flow"]["ranks"], {"0x1000": RANK})
        self.assertIn("Flow.Layout.Cert.loop 10 11 (fun x y => 4294967296 * x + y)", code)
        return lift.layout_contract(dict(size=1048576, sp=1048576, args=plan["args"]), code, "Rows")

    def test_two_latches(self):
        self.assertIn("theorem transform_frame", self.generate())

    def test_increasing_and_reentry(self):
        rows = samples([(1,0),(1,100),(1,200),(2,0),(2,100),(2,200)])
        self.assertEqual(infer(rows),
                         "4294967296 * (4294967295 - v.get 10) + (4294967295 - v.get 11)")
        # Enter the loop again. The restart itself is not a back edge.
        self.assertEqual(infer(rows + rows, [1,2,3,4,5,7,8,9,10,11]), infer(rows))
        self.assertIsNone(infer(rows + rows))

    def test_stagnant_and_scalar(self):
        self.assertIsNone(infer(samples([(2,1),(2,1),(2,0)])))
        self.assertEqual(infer(samples([(2,1),(1,2)]), prefer=[10]), "v.get 10")

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_checked_reset_and_rejected_scalar(self):
        code = self.generate()
        # Keep the bytes and input fixed. A rank using the outer count alone
        # cannot certify the first inner step. Check rejection positively.
        bad = code.split("theorem accepted :")[0].replace(RANK, "v.get 10").replace(
            "fun x y => 4294967296 * x + y", "fun x _ => x")
        bad += "theorem rejected : accepts certifiedLayout = false := by decide +kernel\nend Rows\n"
        with tempfile.TemporaryDirectory() as folder:
            subprocess.run(["lake", "build", "RV2Lean.Layout"], cwd=ROOT, check=True)
            for name, source in (("Rows", code), ("Rejected", bad)):
                path = Path(folder) / (name + ".lean")
                path.write_text(source)
                subprocess.run(["lake", "env", "lean", "-s65536", str(path)], cwd=ROOT,
                               check=True, timeout=120)
