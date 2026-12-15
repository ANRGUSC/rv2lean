"""Checks of escalation, child accounting and the write-on-success rule."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tools"))
from budget import adaptive, attempt, measure, schedule, score
from cfg import CFG
from lift import Insn
from probe import proposals


def row(tier,method="",widen=False):
    return dict(tier=tier,status="total" if method else "rejected",method=method,widen=widen)


class Budgets(unittest.TestCase):
    def test_missing_tool_is_an_error(self):
        def failed(command,log,seconds,**kwargs):
            log.write_text("rv2lean: [Errno 2] No such file or directory: 'lake'\n")
            return dict(exit=1,timeout=False)
        with tempfile.TemporaryDirectory() as tmp, patch("budget.measure",side_effect=failed):
            result = attempt(Path(tmp)/"in.elf",Path(tmp)/"Test.lean",[],[],1)
            self.assertEqual(result["status"],"error")

    def test_schedule(self):
        rows = []
        for tier in ("standard","explore","sparse","focus","expanded","refine"):
            self.assertEqual(schedule(rows),tier)
            rows.append(row(tier))
        self.assertIsNone(schedule(rows))
        rows[0] = row("standard","scalar")
        self.assertIsNone(schedule(rows[:1]))
        rows = [row("standard"),row("explore","restricted-inputs"),row("sparse","restricted-descriptors")]
        self.assertIsNone(schedule(rows))
        rows[-1]["widen"] = True
        self.assertEqual(schedule(rows),"expanded")
        rows.append(row("expanded"))
        self.assertIsNone(schedule(rows))
        self.assertEqual(max(rows,key=score)["tier"],"explore")

    def test_accounting(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"run.log"
            stats = measure([sys.executable,"-c","print(1)"],path,20)
            self.assertEqual(stats["exit"],0)
            self.assertGreater(stats["rss_kib"],0)
            self.assertTrue(measure([sys.executable,"-c","import time; time.sleep(5)"],path,0.05)["timeout"])

    def test_failed_search_never_replaces_a_proof(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            args = SimpleNamespace(elf=p/"file.elf",output=p/"Test.lean",report=p/"reports"/"test.json",
                                   name=None,address=4,symbol=None,size=4,target=[],check=False,adaptive_seconds=None)
            args.output.write_text("original")
            with patch("budget.attempt",return_value=dict(status="rejected",method="",wall_ms=1,cpu_ms=1,rss_kib=1)):
                with self.assertRaisesRegex(ValueError,"all adaptive"):
                    adaptive(args)
            self.assertEqual(args.output.read_text(),"original")
            self.assertIsNone(json.loads(args.report.read_text())["adaptive"]["winner"])

    def test_retain_restricted_after_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            args = SimpleNamespace(elf=p/"file.elf",output=p/"Test.lean",report=p/"test.json",
                                   name=None,address=4,symbol=None,size=4,target=[],check=False,adaptive_seconds=None)
            def fake(elf,module,selection,flags,seconds):
                tier = module.stem
                result = row(tier,"restricted-inputs" if tier=="explore" else "")
                result.pop("tier")
                if tier=="explore":
                    module.write_text("verified")
                    module.with_suffix(".json").write_text('{"certificate":"restricted"}')
                if tier=="expanded":
                    self.assertIn("--require-unblocked",flags)
                    result["status"] = "timeout"
                    module.write_text("incomplete")
                return dict(result,wall_ms=1,cpu_ms=1,rss_kib=1)
            with patch("budget.attempt",side_effect=fake):
                adaptive(args)
            self.assertEqual(args.output.read_text(),"verified")
            data = json.loads(args.report.read_text())["adaptive"]
            self.assertEqual(data["winner"],"explore")
            self.assertEqual(data["attempts"][-1]["status"],"timeout")

    def test_cumulative_deadline(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            args = SimpleNamespace(elf=p/"file.elf",output=p/"Test.lean",report=p/"test.json",
                                   name=None,address=4,symbol=None,size=4,target=[],check=False,adaptive_seconds=2)
            def fake(elf,module,selection,flags,seconds):
                tier = module.stem
                self.assertEqual(seconds,{"standard":2,"explore":1.25}[tier])
                result = row(tier,"restricted-inputs" if tier=="explore" else "")
                result.pop("tier")
                if tier=="explore":
                    module.write_text("verified")
                    module.with_suffix(".json").write_text('{"certificate":"restricted"}')
                return dict(result,wall_ms=750 if tier=="standard" else 1250,cpu_ms=600,rss_kib=2)
            with patch("budget.attempt",side_effect=fake):
                adaptive(args)
            data = json.loads(args.report.read_text())["adaptive"]
            self.assertEqual((data["wall_ms"],data["cpu_ms"],data["rss_kib"]),(2000,1200,2))
            self.assertTrue(data["exhausted"])
            self.assertEqual(args.output.read_text(),"verified")

    def test_bit_field(self):
        # Bits 4..9 of a halfword at an unaligned-to-word offset must be nonzero.
        ops = [Insn("lhu",(11,0,34)),Insn("slli",(11,11,22)),Insn("srli",(11,11,26)),
               Insn("bne",(11,0,8)),Insn("jalr",(0,5,0)),Insn("jalr",(0,1,0))]
        graph = CFG(ops,[4,8,12,16,20,24],0,{}, {20:"unknown"})
        info = dict(pointer_slots={})
        self.assertFalse(proposals(graph,info))
        info["refine"] = True
        plan = proposals(graph,info)[0]
        self.assertEqual(plan["steps"],5)
        self.assertEqual(dict(plan["patches"])[34],16)

    def test_repair(self):
        # Only a0=73 can jump over a refused instruction. No fixed seed fits.
        ops = [Insn("addi",(11,0,73)),Insn("beq",(10,11,8)),Insn("jalr",(0,5,0)),Insn("jalr",(0,1,0))]
        graph = CFG(ops,[4,8,12,16],0,{}, {12:"unknown"})
        info = dict(pointer_slots={})
        self.assertFalse(proposals(graph,info))
        info["refine"] = True
        self.assertEqual(proposals(graph,info)[0]["args"][0],73)


if __name__=="__main__":
    unittest.main()
