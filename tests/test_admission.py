"""Exercise the coverage audit without the corpus. Lean and Clang are optional."""
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
import admission as a
import budget
import probe
import workload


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

    def test_return_goes_to_the_caller(self):
        link = [0x00058093,0x8067]  # mv ra, a1; ret
        self.assertEqual(self.run_words(link,{11:0})["status"],"null")
        self.assertEqual(self.run_words(link,{11:a.CALLER})["status"],"return")
        # addi sp, sp, -16; sw ra, 12(sp); lw ra, 12(sp); addi sp, sp, 16; ret
        spill = [0xff010113,0x00112623,0x00c12083,0x01010113,0x8067]
        self.assertEqual(self.run_words(spill)["status"],"return")

    def test_control_sets_are_not_empty(self):
        # With no control, "none admitted" would say nothing.
        for words,want in (([0x00058093,0x8067],dict(fault=20,null=20)),  # mv ra, a1; ret
                           ([0x00052583,0x8067],dict(fault=20))):         # lw a1, 0(a0); ret
            _,controls,_ = a.collect(self.program(words),0x20000,samples=4000,attempts=1000)
            kinds = [c["status"] for c in controls]
            self.assertEqual({k:kinds.count(k) for k in set(kinds)},want)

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


class Audit(unittest.TestCase):
    def test_joined_axioms_are_complete_and_standard(self):
        names = ("preserve","tested","retain","domain_inhabited","transform_correct","transform_frame")
        log = [f"'W.{n}' depends on axioms: [propext, Quot.sound]" for n in names]
        a.axioms("\n".join(log),"W")
        for bad in (log[1:],log[:-1]+["'W.transform_frame' depends on axioms: [propext, sorryAx]"]):
            with self.assertRaises(ValueError): a.axioms("\n".join(bad),"W")


class Dependencies(unittest.TestCase):
    def fields(self, ops, **options):
        """Words that decide a branch on one straight run."""
        pcs = [4096+4*i for i in range(len(ops))]
        graph = SimpleNamespace(pc=pcs,index={pc:i for i,pc in enumerate(pcs)},entry=0,refused={},indirect={},
                                ops=[SimpleNamespace(op=op,args=args) for op,args in ops])
        return probe.search(graph,(256,0,0,0,0,0,0,0),0,{},64,**options)["fields"]

    def test_byte_reloaded_from_a_stored_word(self):
        ops = [("lw",(11,10,12)),("sw",(2,11,-8)),("lbu",(12,2,-6)),("beq",(12,0,4)),("jalr",(0,1,0))]
        self.assertEqual(self.fields(ops),[])
        self.assertEqual(self.fields(ops,shadow={}),["(addImm (mask (r 10)) (12))"])

    def test_word_reloaded_around_a_stored_byte(self):
        # Only byte 1 is overwritten. The word depends on it and on bytes 0, 2 and 3.
        ops = [("lbu",(11,10,40)),("sb",(10,11,1)),("lw",(12,10,0)),("beq",(12,0,4)),("jalr",(0,1,0))]
        self.assertEqual(self.fields(ops),[])
        self.assertEqual(self.fields(ops,shadow={}),sorted(f"(addImm (mask (r 10)) ({k}))" for k in (0,2,3,40)))


class Deadlines(unittest.TestCase):
    def test_timeout_stops_the_whole_process_group(self):
        """`lake env lean` is a child of lake, so killing lake alone leaks it."""
        with tempfile.TemporaryDirectory() as folder:
            mark = Path(folder)/"survived"
            with self.assertRaises(subprocess.TimeoutExpired):
                budget.bounded(["sh","-c",'(sleep 2; : > "$1") & wait',"sh",str(mark)],.5)
            time.sleep(2.5)
            self.assertFalse(mark.exists())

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
        for name in ("walk","pick","forward","token","stride","scale","rare","apply","descend","scan","root","seek","grind"):
            subprocess.run(["ld.lld-19","-m","elf32lriscv","--gc-sections","--build-id=none","-Ttext=0x20000",
                            "-u",name,"-e",name,obj,"-o",cls.dir/(name+".elf")],check=True)
        subprocess.run(["lake","build","RV2Lean.Joined","RV2Lean.Counted"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)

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

    def test_control_sees_a_return_to_zero(self):
        # The ordinary certificate of `mv ra, a1; ret` admits a1 = 0.
        obj, elf, module = self.dir/"every.o", self.dir/"null.elf", self.dir/"NullLink.lean"
        subprocess.run(["clang-19","--target=riscv32-unknown-elf","-march=rv32im","-mabi=ilp32","-c",ROOT/"tests/every.S","-o",obj],check=True)
        subprocess.run(["ld.lld-19","--no-relax","-m","elf32lriscv","-Ttext=0x20000","-e","null_link",obj,"-o",elf],check=True)
        subprocess.run([ROOT/"bin/rv2lean",elf,module,"--symbol","null_link","--adaptive","--witnessed"],check=True,
                       stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        r = a.audit(elf,module,seed=7,samples=1)
        self.assertGreater(r["null_controls"],0)
        self.assertEqual(r["null_controls_admitted"],r["null_controls"])

    def test_unresolved_callback_has_no_certificate(self):
        r = subprocess.run([sys.executable,ROOT/"tools/workload.py",self.dir/"forward.elf",self.dir/"Forward.lean"],
                           capture_output=True,text=True)
        self.assertNotEqual(r.returncode,0)
        self.assertFalse((self.dir/"Forward.lean").exists())

    def joined(self, name, wide=True):
        module, extra = self.dir/f"J{name}.lean", self.dir/f"J{name}Wide.lean"
        subprocess.run([ROOT/"bin/rv2lean",self.dir/(name+".elf"),module,"--symbol",name,"--adaptive","--witnessed",
                        "--adaptive-seconds","60","--report",self.dir/"report.json",*(["--wide",extra] if wide else [])],
                       check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        return module, extra, json.loads((self.dir/"report.json").read_text())

    def test_joined_certificate_keeps_the_ordinary_one(self):
        before = self.joined("pick",wide=False)[0].read_bytes()
        module,extra,report = self.joined("pick")
        self.assertEqual(module.read_bytes(),before)
        self.assertIn(module.read_text().split("namespace ",1)[1],extra.read_text())
        self.assertGreater(len(report["joined"]["arms"]),0)
        old, new = (a.audit(self.dir/"pick.elf",m,seed=7,samples=80) for m in (module,extra))
        self.assertGreaterEqual(new["observable"],old["observable"])
        self.assertEqual((new["observable"],new["fault_controls_admitted"],new["null_controls_admitted"]),(80,0,0))
        # The fixed list of words follows every sampled path of this function.
        self.assertEqual(new["admitted"],80)
        code = extra.read_text()
        # A joined module that lists an arm of other bytes, or drops one, must not check.
        for bad in (code.replace("(0x67, 0x80, 0x00, 0x00)","(0x67, 0x80, 0x10, 0x00)"),code.replace("[arm0","[")):
            self.assertTrue(bad != code)
            extra.write_text(bad)
            with self.assertRaisesRegex(ValueError,"does not check"):
                a.audit(self.dir/"pick.elf",extra)

    def test_split_words_need_single_bytes(self):
        """A word descriptor at p does not determine the byte at p+1."""
        raw = (self.dir/"token.elf").read_bytes()
        with self.assertRaisesRegex(ValueError,"no accepting layout"):
            good,_,_ = a.collect(a.Program(raw),0x20000,seed=101,controls=0)
            workload.build(raw,"Words",0x20000,good,self.dir/"Words.lean")
        code,report = workload.widen(raw,"Bytes",0x20000)
        self.assertFalse(report["certificate"].startswith("total restricted"),report)
        (self.dir/"Bytes.lean").write_text(code)
        r = a.audit(self.dir/"token.elf",self.dir/"Bytes.lean",seed=7,samples=80)
        self.assertEqual((r["observable"],r["fault_controls_admitted"]),(80,0),r)

    def test_counter_moved_through_a_second_register(self):
        _,extra,report = self.joined("stride")
        r = a.audit(self.dir/"stride.elf",extra,seed=7,samples=80)
        self.assertEqual((r["observable"],r["fault_controls_admitted"]),(80,0),r)
        self.assertTrue(report["certificate"].startswith("total restricted"))
        self.assertFalse(report["joined"]["certificate"].startswith("total restricted"),report["joined"])

    def test_measure_avoids_registers_unknown_at_entry(self):
        code,report = workload.widen((self.dir/"scale.elf").read_bytes(),"Scale",0x20000)
        self.assertEqual((report["certificate"],report["training"]["joined"]),
                         ("total inputs + sparse state",report["training"]["states"]),report)
        for rank in report["arms"][0]["ranks"].values():
            self.assertNotIn("v.get 5",rank)

    def test_unsampled_loop_keeps_its_static_measure(self):
        raw = (self.dir/"rare.elf").read_bytes()
        _,report = workload.widen(raw,"Rare",0x20000)
        ranks = report["arms"][0]["ranks"].values()
        self.assertTrue(ranks and "v.get 0" not in ranks,report)

    def test_sampled_runs_resolve_calls_and_recursion(self):
        for name in ("apply","descend"):
            raw = (self.dir/(name+".elf")).read_bytes()
            entry = int.from_bytes(raw[24:28],"little")
            code,report = workload.widen(raw,name.capitalize(),entry)
            (self.dir/"Extra.lean").write_text(code)
            r = a.audit(self.dir/(name+".elf"),self.dir/"Extra.lean",seed=7,samples=80)
            self.assertEqual((r["observable"],r["fault_controls_admitted"],r["null_controls_admitted"]),(80,0,0),(name,report))

    def test_inner_loop_with_unrelated_exits(self):
        raw = (self.dir/"scan.elf").read_bytes()
        code,report = workload.widen(raw,"Scan",0x20000)
        self.assertIn("Flow.cycle ",code)
        self.assertFalse(report["certificate"].startswith("total restricted"),report)
        (self.dir/"Scan.lean").write_text(code)
        r = a.audit(self.dir/"scan.elf",self.dir/"Scan.lean",seed=7,samples=80)
        self.assertEqual((r["observable"],r["fault_controls_admitted"]),(80,0),report)
        subprocess.run(["lake","env","lean","-DwarningAsError=true","tests/Repeat.lean"],cwd=ROOT,check=True,
                       stdout=subprocess.DEVNULL)

    def test_list_length_as_a_measure(self):
        for name in ("root","seek"):
            raw = (self.dir/(name+".elf")).read_bytes()
            code,report = workload.widen(raw,name.capitalize(),0x20000)
            self.assertIn("Flow.chain ",code)
            self.assertEqual(report["training"]["joined"],report["training"]["states"],report)
            (self.dir/"List.lean").write_text(code)
            r = a.audit(self.dir/(name+".elf"),self.dir/"List.lean",seed=7,samples=80)
            self.assertGreaterEqual(r["observable"],78,(name,r))
            self.assertEqual((r["fault_controls_admitted"],r["null_controls_admitted"]),(0,0))

    def test_long_loop_is_trained_beyond_the_usual_limit(self):
        raw = (self.dir/"grind.elf").read_bytes()
        program = a.Program(raw)
        self.assertEqual(a.collect(program,0x20000,seed=101,samples=5,attempts=200)[0],[])
        code,report = workload.widen(raw,"Grind",0x20000)
        self.assertFalse(report["certificate"].startswith("total restricted"),report)
        self.assertEqual(report["training"]["joined"],report["training"]["states"])
        (self.dir/"Grind.lean").write_text(code)
        good,_,_ = a.collect(program,0x20000,seed=7,samples=10,attempts=100,steps=8192)
        self.assertEqual(a.evaluate(self.dir/"Grind.lean",program.base,good),[(True,True)]*10)

    def test_forged_call_target_fails(self):
        """The sampled destination is a hint. Its guard must match the call."""
        raw = (self.dir/"apply.elf").read_bytes()
        code,_ = workload.widen(raw,"Forged",int.from_bytes(raw[24:28],"little"))
        guard = re.search(r"Flow\.Layout\.Cert\.indirect \d+ 0 (0x[0-9a-f]+)",code)
        self.assertTrue(guard)
        (self.dir/"Forged.lean").write_text(code.replace(guard[0],guard[0][:-len(guard[1])]+hex(int(guard[1],0)+4)))
        with self.assertRaisesRegex(ValueError,"does not check"):
            a.audit(self.dir/"apply.elf",self.dir/"Forged.lean")

    def test_null_tail_call_is_a_model_return(self):
        """Pin the known boundary. Changing the return sentinel must update this proof."""
        subprocess.run(["lake","env","lean","-DwarningAsError=true","tests/NullReturn.lean"],cwd=ROOT,check=True)


if __name__ == "__main__":
    unittest.main()
