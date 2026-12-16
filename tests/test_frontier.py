import sys
import unittest
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tools"))
from budget import adaptive_stage, NO_LAYOUT, NO_PATH
from deep import infer


class Frontier(unittest.TestCase):
    def test_no_retry_after_a_winner(self):
        for method in ("inputs","restricted-descriptors"):
            self.assertIsNone(adaptive_stage([dict(tier="refine",status="total",method=method)]))

    def test_routing_without_solver(self):
        rows = [dict(tier="refine",status="rejected",reason=NO_PATH,hint="callee"),
                dict(tier="regions",status="rejected",reason=NO_PATH)]
        self.assertEqual(adaptive_stage(rows,False),"callee")
        rows[0]["hint"] = "wide"
        self.assertEqual(adaptive_stage(rows,False),"wide")
        rows[0]["reason"] = NO_LAYOUT
        self.assertEqual(adaptive_stage(rows,False),"deep")
        rows.append(dict(tier="deep",status="rejected",reason=NO_LAYOUT))
        self.assertEqual(adaptive_stage(rows,False),"latch")
        rows.append(dict(tier="latch",status="rejected",reason=NO_LAYOUT))
        self.assertIsNone(adaptive_stage(rows,False))
        self.assertEqual(adaptive_stage([dict(tier="refine",status="timeout")]),"extended")

    def test_ranks(self):
        def trace(xs):
            return [[0,x]+[0]*30 for x in xs]
        self.assertEqual(infer(trace([3,2,1])),"v.get 1")
        self.assertEqual(infer(trace([2,3,4])),"4294967295 - v.get 1")
        self.assertEqual(infer(trace([2,1,2,1]),[1,3]),"v.get 1")
        self.assertIsNone(infer(trace([2,2])))
        self.assertEqual(infer(trace([2])),"v.get 0")


if __name__=="__main__":
    unittest.main()
