"""Checks for the untrusted producer, routing and proof variants."""
import random
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tools"))
from budget import priority_stage, NO_LAYOUT, NO_PATH, options
from fast import decode, selection, directory, workspace
from flow import counted_block
from lift import Insn, alu, decode_words


class Speed(unittest.TestCase):
    def test_reference_decoder(self):
        rng = random.Random(426)
        words = [rng.getrandbits(32) for _ in range(8192)]
        words += [0x73,0x100073,0x8067,0xfff58593,0xfe059ee3,0xffdff06f,0x100f,0xffffffff]
        ref = decode_words(list(map(str,words)),"tools/Decode.lean")
        for word,ins in zip(words,ref,strict=True):
            self.assertEqual(decode(word),(ins.op,ins.args) if ins else None,hex(word))

    def test_selection_scope_and_policy(self):
        args = SimpleNamespace(symbol="f",address=None,size=None,target=[],explore=True,
                               sparse=True,rescue=None)
        calls = []
        def choose(raw,args,report):
            calls.append(True)
            report["discovered_pcs"] = [16]
            return (16,16,4,b"abcd"),"data"
        def get(key):
            report = dict(sha256=key)
            selection(b"data",args,report,directory.get(),choose)
            self.assertEqual(report.pop("discovered_pcs"),[16])
        with workspace() as folder:
            get("a")
            get("a")
            self.assertEqual(len(calls),1)
            get("b")
            args.rescue = "callee"
            get("a")
            args.target = ["16=bar"]
            get("a")
            self.assertEqual(len(calls),4)
        self.assertFalse(Path(folder).exists())
        self.assertIsNone(directory.get())

    def test_no_duplicate_or_lost_fallback(self):
        rows = [dict(tier="refine",status="rejected",reason=NO_LAYOUT)]
        self.assertEqual(priority_stage(rows),"deep")
        rows.append(dict(tier="deep",status="rejected",reason=NO_LAYOUT))
        self.assertEqual(priority_stage(rows),"latch")
        rows.append(dict(tier="latch",status="rejected",reason=NO_LAYOUT))
        self.assertEqual(priority_stage(rows),"repair")
        rows = [dict(tier="refine",status="rejected",reason=NO_PATH,hint="callee")]
        self.assertEqual(priority_stage(rows),"callee")
        rows.append(dict(tier="callee",status="rejected",reason=NO_PATH))
        self.assertEqual(priority_stage(rows),"regions")
        rows.append(dict(tier="regions",status="rejected",reason=NO_PATH))
        self.assertIsNone(priority_stage(rows,False))
        self.assertIn("--require-unblocked",options("sparse",[dict(status="total",method="restricted-inputs")])[0])

    def test_counted_guards(self):
        ops = [Insn("sw",(10,11,0)),Insn("addi",(12,12,-1)),Insn("addi",(10,10,8)),Insn("bne",(12,0,-12))]
        self.assertIn("stridedFill 4 8",counted_block(ops,alu)[1])
        for i,bad in enumerate([Insn("sw",(10,11,4)),Insn("addi",(12,12,-2)),
                                Insn("addi",(10,10,2)),Insn("bne",(12,0,-8))]):
            self.assertIsNone(counted_block(ops[:i]+[bad]+ops[i+1:],alu))
        ops = [Insn("lw",(10,10,0)),Insn("xor",(11,11,10)),*ops[1:3],Insn("bne",(12,0,-16))]
        self.assertIsNone(counted_block(ops,alu))


if __name__=="__main__":
    unittest.main()
