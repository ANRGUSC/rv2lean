"""Late-stage policy, memory replay and optional SMT regression tests."""
import importlib.util
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"benchmarks/corpus"),str(ROOT/"tools")]
import adaptive
from budget import next_attempt, score, NO_LAYOUT, NO_PATH
from cfg import CFG
from lift import Insn
from probe import proposals


def failed(tier,reason):
    return dict(tier=tier,status="rejected",reason=reason)


class Rescue(unittest.TestCase):
    def test_archived_policy(self):
        solved = 0
        for rows in adaptive.read_ledger(adaptive.HERE/"adaptive.csv"):
            for i,row in enumerate(rows):
                self.assertEqual(next_attempt(rows[:i]),row["tier"])
            if any(map(score,rows)):
                self.assertIsNone(next_attempt(rows))
                solved += 1
        self.assertEqual(solved,711)

    def test_guards(self):
        rows = [failed("refine",NO_LAYOUT)]
        self.assertEqual(next_attempt(rows),"repair")
        rows.append(failed("repair",NO_PATH))
        self.assertEqual(next_attempt(rows),"regions")
        rows.append(failed("regions",NO_PATH))
        self.assertEqual(next_attempt(rows),"joint")
        self.assertIsNone(next_attempt(rows,False))
        self.assertIsNone(next_attempt([dict(tier="refine",status="timeout")]))
        self.assertIsNone(next_attempt([failed("refine","unsupported instruction")]))
        self.assertEqual(next_attempt([failed("regions",NO_PATH)]),"smt")
        self.assertEqual(next_attempt([failed("smt",NO_PATH)]),"joint")

    def test_stack_and_fields(self):
        from collections import Counter
        from probe import search, ABIS, SIZE
        from inputs import explored
        ops = [Insn("lw",(5,2,4)),Insn("jalr",(0,1,0))]
        g = CFG(ops,[4,8],0)
        stops = Counter()
        self.assertIsNone(search(g,ABIS[0],0,{},16,stops=stops))
        self.assertEqual(stops,{("stack bounds",4):1})
        plan = proposals(g,dict(pointer_slots={},rescue="stack",refine=True))[0]
        self.assertEqual(plan["sp"],SIZE-256)
        self.assertIn("| 2 => 1048320",explored("end Test\n","Test",plan))
        # 25 distinct words influence one branch.
        ops = []
        for i in range(25):
            ops.extend([Insn("lw",(6,10,4*i)),Insn("xor",(5,5,6))])
        ops.extend([Insn("bne",(5,0,4)),Insn("jalr",(0,1,0))])
        g = CFG(ops,list(range(4,4*len(ops)+1,4)),0)
        self.assertIsNone(search(g,ABIS[0],0,{},100,stops=stops))
        self.assertEqual(stops["field cap",208],1)
        self.assertEqual(len(search(g,ABIS[0],0,{},100,field_limit=128)["fields"]),25)
        for mode in ("stack","fields"):
            rows = [dict(failed("refine",NO_PATH),retry=mode)]
            self.assertEqual(next_attempt(rows,False),mode)
            self.assertEqual(next_attempt(rows+[failed(mode,NO_LAYOUT)]),"regions")
            self.assertIsNone(next_attempt(rows+[dict(tier=mode,status="total",method="inputs")]))

    def test_regions(self):
        # Repeated negative offsets require two levels of initialized pointers.
        ops = [Insn("lw",(5,10,8)),Insn("lw",(6,5,-256)),Insn("lw",(7,6,-512)),
               Insn("jalr",(0,1,0))]
        g = CFG(ops,[4,8,12,16],0)
        r = dict(pointer_slots={},rescue="regions")
        plans = proposals(g,r)
        self.assertTrue(any(len(p["patches"])>=8 for p in plans))
        self.assertLessEqual(r["rescue_trials"],96)

    @unittest.skipUnless(importlib.util.find_spec("z3"),"optional z3-solver")
    def test_joint(self):
        ops = [Insn("lw",(5,10,8)),Insn("lbu",(6,5,5)),Insn("mul",(6,6,6)),
               Insn("addi",(7,0,529)),Insn("bne",(6,7,8)),Insn("jalr",(0,1,0)),
               Insn("jalr",(0,3,0))]
        g = CFG(ops,list(range(4,32,4)),0,{}, {28:"unknown"})
        self.assertFalse(proposals(g,dict(pointer_slots={},rescue="smt")))
        r = dict(pointer_slots={},rescue="joint")
        plans = proposals(g,r)
        self.assertTrue(plans)
        for p in plans:
            memory = dict(p["patches"])
            addr = p["args"][0]+8
            pointer = sum(memory[addr+i]<<(8*i) for i in range(4))
            self.assertEqual(memory[pointer+5],23)
        self.assertLessEqual(r["solver"]["checks"],80)


if __name__=="__main__":
    unittest.main()
