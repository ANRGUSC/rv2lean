"""Exercise the coverage audit without the corpus. Lean and Clang are optional."""
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
import admission as a
import budget


class Machine(unittest.TestCase):
    def program(self, words, data=()):
        """One RX segment at 0x20000 and optional read-only data at 0x30000."""
        code = struct.pack(f"<{len(words)}I",*words)
        parts = [(0x20000,5,code)]+([(0x30000,4,bytes(data))] if data else [])
        head = struct.pack("<16sHHIIIIIHHHHHH",b"\x7fELF\x01\x01\x01",2,243,1,0x20000,52,0,0,52,32,len(parts),0,0,0)
        at, table = 52+32*len(parts), b""
        for lo,flags,raw in parts:
            table += struct.pack("<8I",1,at,lo,lo,len(raw),len(raw),flags,4)
            at += len(raw)
        return a.Program(head+table+b"".join(p[2] for p in parts))

    def run_words(self, words, regs=(), data=()):
        program = self.program(words,data)
        x = [0]*32
        x[2] = a.SP
        for i,v in dict(regs).items(): x[i] = v
        return program.run(0x20000,x,bytearray(program.base),64)

    def test_arithmetic_edges(self):
        m, low = a.MASK, a.SIGN
        for op,x,y,want in [("div",low,m,low),("rem",low,m,0),("div",7,0,m),("rem",7,0,7),("divu",7,0,m),
                            ("remu",7,0,7),("div",m-6,2,m-2),("rem",m-6,2,m),("mulh",low,low,1 << 30),
                            ("mulhsu",m,m,m),("mulhu",m,m,m-1),("sra",low,31,m),("sll",1,33,2),
                            ("slt",low,0,1),("sltu",low,0,0),("sltiu",5,-1,1),("andi",m,-1,m)]:
            self.assertEqual(a.compute(op,x,y) & m,want,(op,x,y))

    def test_return_and_frame(self):
        self.assertEqual(self.run_words([0x8067])["status"],"return")
        # addi s0, s0, 1; ret
        self.assertEqual(self.run_words([0x00140413,0x8067])["why"],"ABI frame")

    def test_null_transfer_is_not_a_return(self):
        for word in (0x00030067,0x000300e7):  # jr t1, jalr t1
            self.assertEqual(self.run_words([word])["status"],"null")

    def test_access_discipline(self):
        load = [0x00052503,0x8067]  # lw a0, 0(a0); ret
        self.assertEqual(self.run_words(load,{10:a.ARENA})["status"],"return")
        self.assertEqual(self.run_words(load,{10:0})["status"],"violation")
        self.assertEqual(self.run_words(load,{10:a.ARENA+2})["why"],"unaligned")
        self.assertEqual(self.run_words(load,{10:a.RAM-2})["status"],"fault")
        self.assertEqual(self.run_words(load,{10:0x30000},b"\1\2\3\4")["regs"][10],0x04030201)
        store = [0x00a52023,0x8067]  # sw a0, 0(a0); ret
        self.assertEqual(self.run_words(store,{10:0x30000},b"\1\2\3\4")["status"],"violation")

    def test_initial_reads_exclude_stored_bytes(self):
        # sw a1, 0(a0); lw a2, 0(a0); lw a3, 4(a0); ret
        out = self.run_words([0x00b52023,0x00052603,0x00452683,0x8067],{10:a.ARENA})
        self.assertEqual(out["reads"],[a.ARENA+4])

    def test_unknown_predicate_is_refused(self):
        with self.assertRaisesRegex(ValueError,"unsupported entry predicate"):
            a.driver("def entryConditions (v : Flow.Values) := True","X")

    def test_sampling_is_reproducible(self):
        self.assertEqual(a.Sampler(3).state(),a.Sampler(3).state())
        self.assertNotEqual(a.Sampler(3).state(),a.Sampler(4).state())

    def test_attribution(self):
        def run(pcs,edge): return dict(pcs=set(pcs),edges={edge},status="return")
        good = [run([1],(1,2)),run([1],(1,2)),run([1,9],(1,9)),run([1],(1,3))]
        bad = [dict(run([1],(1,4)),status="null")]
        r = a.summarize(good,bad,[(True,True),(False,True),(False,False),(False,False),(False,False)],{9})
        self.assertEqual(r["causes"],{"admitted":1,"unlisted memory word":1,"refused path":1,"checker precision":1})
        self.assertEqual((r["rate"],r["observable_rate"],r["paths"],r["path_rate"]),(.25,.5,3,round(.5/3,4)))
        self.assertEqual((r["null_controls"],r["null_controls_admitted"]),(1,0))


class Deadlines(unittest.TestCase):
    def test_timeout_stops_the_whole_process_group(self):
        """`lake env lean` is a child of lake, so killing lake alone leaks it."""
        with tempfile.TemporaryDirectory() as folder:
            mark = Path(folder)/"pid"
            with self.assertRaises(subprocess.TimeoutExpired):
                budget.bounded(["sh","-c",f"sleep 60 & echo $! > {mark}; wait"],1)
            child = int(mark.read_text())
            for _ in range(50):
                state = subprocess.run(["ps","-o","stat=","-p",str(child)],capture_output=True,text=True).stdout.strip()
                if not state or state.startswith("Z"): break
                time.sleep(.1)
            self.assertTrue(not state or state.startswith("Z"),state)

    def test_output_and_status_pass_through(self):
        r = budget.bounded(["sh","-c","echo out; echo err >&2; exit 3"],10)
        self.assertEqual((r.returncode,r.stdout,r.stderr),(3,"out\n","err\n"))

    def test_slow_preview_is_rejected(self):
        report = {"_preview":""}
        attempt = ("inputs","def witnessRegs := 0\nset_option maxRecDepth 1\ntheorem witness_ok : true = true := rfl",{})
        with tempfile.TemporaryDirectory() as folder:
            with self.assertRaisesRegex(ValueError,"preview screening timed out"):
                budget.screen(report,[attempt],Path(folder)/"X.lean",["sh","-c","sleep 60","x"],seconds=1)


@unittest.skipUnless(all(map(shutil.which,("lake","clang-19","ld.lld-19"))),"needs Lean, Clang 19 and LLD 19")
class Certificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.dir = Path(cls.folder.name)
        obj = cls.dir/"x.o"
        subprocess.run(["clang-19","--target=riscv32-unknown-elf","-march=rv32im","-mabi=ilp32","-Os","-ffreestanding",
                        "-ffunction-sections","-c",ROOT/"tests/admission.c","-o",obj],check=True)
        for name in ("walk","pick","forward"):
            subprocess.run(["ld.lld-19","-m","elf32lriscv","--gc-sections","--build-id=none","-Ttext=0x20000",
                            "-u",name,"-e",name,obj,"-o",cls.dir/(name+".elf")],check=True)
        subprocess.run(["lake","build","RV2Lean.Admission","RV2Lean.Counted"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)

    @classmethod
    def tearDownClass(cls):
        cls.folder.cleanup()

    def guided(self, name):
        module = self.dir/(name.capitalize()+".lean")
        subprocess.run([sys.executable,ROOT/"tools/workload.py",self.dir/(name+".elf"),module],check=True,
                       stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        return module

    def test_union_of_paths_generalizes(self):
        for name in ("walk","pick"):
            r = a.audit(self.dir/(name+".elf"),self.guided(name),seed=7,samples=60)
            self.assertEqual((r["evaluated"],r["admitted"],r["fault_controls_admitted"]),(60,60,0),(name,r))

    def test_wrong_image_and_changed_bytes_fail(self):
        module = self.guided("walk")
        with self.assertRaisesRegex(ValueError,"different ELF"):
            a.audit(self.dir/"pick.elf",module)
        code = module.read_text()
        cell = "(0x67, 0x80, 0x0, 0x0)"
        self.assertIn(cell,code)
        module.write_text(code.replace(cell,"(0x67, 0x80, 0x1, 0x0)"))
        with self.assertRaisesRegex(ValueError,"does not check"):
            a.audit(self.dir/"walk.elf",module)

    def test_unresolved_callback_has_no_certificate(self):
        r = subprocess.run([sys.executable,ROOT/"tools/workload.py",self.dir/"forward.elf",self.dir/"Forward.lean"],
                           capture_output=True,text=True)
        self.assertNotEqual(r.returncode,0)
        self.assertFalse((self.dir/"Forward.lean").exists())

    def test_null_tail_call_is_a_model_return(self):
        """Pin the known boundary. Changing the return sentinel must update this proof."""
        subprocess.run(["lake","env","lean","-DwarningAsError=true","tests/NullReturn.lean"],cwd=ROOT,check=True)


if __name__ == "__main__":
    unittest.main()
