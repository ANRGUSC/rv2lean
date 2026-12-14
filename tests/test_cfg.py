"""Independent graph and induction checks. Run from tools/verify.sh."""
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from cfg import CFG
from lift import Insn


def cfg(ops, entry=0):
    return CFG(ops, range(0,4*len(ops),4), entry)


def reachable(g, start, omit=None):
    seen = set()
    todo = [start]
    while todo:
        i = todo.pop()
        if i != omit and i not in seen:
            seen.add(i)
            todo.extend(g.succ[i])
    return seen


class GraphTests(unittest.TestCase):
    def test_dominance_and_cycles(self):
        # Removing the candidate dominator must break every path to a node.
        # SCC membership is mutual reachability. Neither reference uses DFS order.
        rnd = random.Random(3221)
        for n in range(1,36):
            for _ in range(120):
                ops = [Insn("jal",(0,4*(rnd.randrange(n)-i))) if i == n-1 or rnd.randrange(5) == 0
                       else Insn("bge",(12,0,4*(rnd.randrange(n)-i))) for i in range(n)]
                g = cfg(ops,rnd.randrange(n))
                nodes = reachable(g,g.entry)
                self.assertEqual(nodes,g.reachable)
                paths = {i:reachable(g,i) for i in nodes}
                expected = set()
                for i in nodes:
                    self.assertEqual(nodes - reachable(g,g.entry,i),
                                     {j for j in nodes if g.dominates(i,j)})
                    component = frozenset(j for j in paths[i] if i in paths[j])
                    if len(component) > 1 or i in g.succ[i]:
                        expected.add(component)
                self.assertEqual(expected, set(map(frozenset,g.cycles())))
                # Deleting the advertised cutpoints must leave an acyclic graph.
                left = nodes - {j for _,j in g.feedback}
                while left:
                    ends = {i for i in left if not (g.succ[i] & left)}
                    self.assertTrue(ends)
                    left -= ends

    def test_irreducible(self):
        g = cfg([Insn("beq",(10,11,8)),Insn("jal",(0,4)),
                 Insn("bne",(10,12,-4)),Insn("jalr",(0,1,0))])
        self.assertFalse(g.loops)
        region, = g.report()["cycle_regions"]
        self.assertEqual(region["entries"], ["0x4","0x8"])
        self.assertTrue(region["irreducible"])
        self.assertEqual(region["exits"],["0xc"])
        self.assertEqual(len(region["cutpoints"]), 1)

    def test_induction(self):
        ops = [Insn("lb",(14,10,-1)),Insn("addi",(10,10,3)),Insn("sb",(10,14,2)),
               Insn("addi",(12,12,-1)),Insn("bne",(12,0,-16)),Insn("jalr",(0,1,0))]
        loop, = cfg(ops).report()["loops"]
        stream,count = loop["induction"]
        self.assertEqual([(s["offset"],s["byte_step"]) for s in stream["streams"]],[(-1,3),(5,3)])
        guard, = count["rank_candidates"]
        self.assertEqual((guard["bound_register"],guard["continue_if"]),(0,"!="))
        self.assertTrue(guard["requires_exact_hit"])
        # A branch bypassing the update defeats the stride argument.
        ops[0] = Insn("beq",(11,0,8))
        loop, = cfg(ops).report()["loops"]
        self.assertEqual([x["register"] for x in loop["induction"]],[12])
        # An ascending index with the operands in reverse order.
        ops[3:5] = [Insn("addi",(12,12,1)),Insn("bgeu",(13,12,-16))]
        count, = cfg(ops).report()["loops"][0]["induction"]
        self.assertEqual(count["rank_candidates"][0]["continue_if"],"<=")

    def test_long_chain(self):
        g = cfg([Insn("addi",(10,10,1))] * 12000 + [Insn("jalr",(0,1,0))])
        self.assertTrue(g.dominates(11000,12000))
        self.assertFalse(g.loops)
        self.assertFalse(g.feedback)


if __name__ == "__main__":
    unittest.main()
