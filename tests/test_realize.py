"""Probe and artifact checks independent of the development fixtures."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from realize import alternate_returns, propose, refinement, modules
from inputs import windowed

WORDS = (256,768,8,4,2,1,3,5)


def segment(addr,*words):
    return addr,addr,0,b''.join(w.to_bytes(4,'little') for w in words)


class Realization(unittest.TestCase):
    def test_target_guard_and_nonzero_protocol(self):
        caller = segment(0x1000,0x00058067)  # jr a1
        cb = segment(768,0x00150513,0x00008067)
        plan,*_ = propose(caller,WORDS,{},cb)
        self.assertEqual(plan['transfers'],[('0x1000','0x300')])
        with self.assertRaisesRegex(ValueError,'indirect mismatch'):
            propose(caller,WORDS,{},segment(772,0x00008067))
        with self.assertRaisesRegex(ValueError,'overlapping'):
            propose(caller,WORDS,{},segment(4096,0x00008067))
        with self.assertRaisesRegex(ValueError,'nonzero'):
            propose(caller,WORDS[:-1]+(0,),{},cb)

    def test_alternate_link_return_requires_consistent_nesting(self):
        code = segment(0x1000,
            0x008002ef,  # jal t0,+8
            0x00000013,  # continuation
            0x008000ef,  # nested jal ra,+8
            0x00028067,  # jr t0
            0x00008067)  # ret
        trace = [0x1000,0x1008,0x1010,0x100c,0x1004]
        self.assertEqual(alternate_returns([code], trace), {0x100c})
        self.assertEqual(alternate_returns([code], trace + [0x100c,0x1004]), set())
        self.assertEqual(alternate_returns([code], trace[:-1] + [0x1000]), set())

    def test_refinement(self):
        # The entry is revisited through jal ra. Neither a summary nor
        # a proof is obtained merely by observing an edge.
        self.assertEqual(refinement(segment(16,0xef),[16],[16]*5)['reentries'],4)
        path = refinement(segment(16,0x00000463,0x13,0x8067),[16,20,24],[16,20,24])
        self.assertEqual(path['_cut_edges'],{(16,24)})

    def test_window_little_endian(self):
        src = windowed('end Demo\n','Demo',
            dict(args=WORDS,fields=['0x100','0x103','0x300'],fill=0,
                 patches=[(0x100,1),(0x101,2),(0x300,4)]))
        self.assertIn('[(256, 4), (768, 1)]',src)
        self.assertIn('0x201 >>>',src)
        self.assertIn('windows.inhabited',src)

    def test_no_cut_inside_component(self):
        src = 'namespace Caller\n'+' '*310000
        self.assertEqual(modules(src,'Proof'),[('Proof',src)])


if __name__=='__main__':
    unittest.main()
