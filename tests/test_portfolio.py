"""Guard the separation of strict extensions, provider proofs and frozen results."""
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import unittest
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'tools'),str(ROOT/'benchmarks/corpus')]
from blind_report import score
from broaden import inputs
from deep import infer
from portfolio import audit,authenticate
from recheck_batch import batches,response
from realize import realize
from inputs import with_inputs

class Extensions(unittest.TestCase):
    def test_header_grouping_and_response(self):
        with TemporaryDirectory() as d:
            files=[Path(d)/f'{i}.lean' for i in range(4)]
            for i,f in enumerate(files):
                f.write_text(f'-- {i}\nimport '+('RV2Lean.Layout' if i<3 else 'RV2Lean.Inputs')+'\n')
            self.assertEqual(list(batches(files,2,512)),[files[:2],files[2:3],files[3:]])
            self.assertEqual(list(batches(files,10,1)),[[p] for p in files])
            files[0].write_text('example : False := by sorry')
            with self.assertRaisesRegex(ValueError,'unchecked'):
                list(batches(files,2,512))
        self.assertEqual(response('verified 0 10\nverified 1 0\n',2),[10,0])
        for text in ('verified 0 10','verified 1 5\nverified 0 1','verified 0 -5\nverified 1 1'):
            with self.assertRaises(ValueError): response(text,2)

    def test_mismatched_elf_and_missing_entry(self):
        raw=b'elf'
        report={'sha256':hashlib.sha256(raw).hexdigest()}
        with self.assertRaisesRegex(ValueError,'ELF digest'):
            inputs(raw,'-- mismatched',report)
        with patch('realize.image',return_value=((4096,4096,0,b'\x01\x02\x03\x04'),{})):
            src='def image : Sparse.Code where entry := 0x1000 locations := [0x1000] text := [(0x1,0x2,0x3,0x4)]'
            authenticate(raw,src,4096,False)
            for bad in (src.replace('0x2','0x1'),src.replace('0x1000','0x1004',1),src+'\naxiom fake : False'):
                with self.assertRaises(ValueError): authenticate(raw,bad,4096,False)
            with self.assertRaises(ValueError): authenticate(raw,src,4096,True)

    def test_strictness_audit(self):
        entries=['preserve','retain','strict','transform_correct','transform_frame']
        log=[f"'Combined.{s}' depends on axioms: [propext, Quot.sound]" for s in entries]
        audit('\n'.join(log))
        with self.assertRaises(ValueError): audit('\n'.join(log[0:2]+log[3:]))
        with self.assertRaises(ValueError): audit('\n'.join(log).replace('propext','sorryAx'))

    def test_rank_preference_and_frame(self):
        a,b=[0]*32,[0]*32
        a[15]=1
        b[5]=16
        self.assertEqual(infer([a,b],[1],prefer=range(10,18)),'v.get 15')
        self.assertNotEqual(infer([b,a],[1],prefer=range(10,18)),'v.get 15')
        prior=with_inputs('end Demo\n','Demo')
        new=with_inputs('end Demo\n','Demo',shared_frame=True)
        self.assertEqual(new,prior.replace('layoutCheck.result_frame h.2 v (Flow.Layout.entry_inputs v h.1) i sep',
                                           'layoutCheck.domain_frame v h i sep'))

    def test_project_disjoint_scoring(self):
        r=dict(project='a',symbol='f',winner='1',status='total',method='restricted-inputs',
               cuts='1',digest='a'*64,proof_bytes='2')
        keys={('a','f')}
        self.assertEqual(score([r],keys),{('a','f'):'restricted'})
        for rows in ([r,r],[dict(r,cuts='0')],[dict(r,status='conditional')],[dict(r,winner='0')],[]):
            with self.assertRaises(ValueError): score(rows,keys)
        c=dict(r,status='conditional',sparse='0',callbacks='1',timeout='False',exit='0')
        self.assertEqual(score([c],keys,True),{('a','f'):'conditional'})
        with self.assertRaises(ValueError): score([dict(c,callbacks='0')],keys,True)

    def test_unexecuted_provider(self):
        with patch('realize.image',return_value=((4096,4096,0,b'\x67\x80\0\0'),{})):
            with self.assertRaisesRegex(ValueError,'additional entries'):
                realize(b'elf','Example',[1]*8,{},entries=[0x80004])

if __name__=='__main__': unittest.main()
