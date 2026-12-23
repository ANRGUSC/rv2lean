import argparse
import concurrent.futures
import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import bootstrap
import client

HERE = Path(__file__).resolve().parent
NOW = 2_000_000_000
TOKEN = "a" * 32


def args(task="triage", **kwargs):
    return argparse.Namespace(**dict(task=task, owner="agent-a", branch="agent/a/triage",
                                   note="In progress", checkpoint=None, scope=[], minutes=5,
                                   token=TOKEN) | kwargs)


def add(board, name, scope, deps=(), kind="development"):
    return client.change(board, "add", args(name, title=name, base="multi-agent",
                         acceptance="Check result", scope=[scope], depends_on=list(deps),
                         kind=kind), NOW)[0]


class Transitions(unittest.TestCase):
    def setUp(self):
        self.board = bootstrap.initial("Example", NOW)
        self.board = add(self.board, "a", "path/src")
        self.board = add(self.board, "b", "path/src/a.py")
        self.board = add(self.board, "c", "path/tests")

    def claim(self, name="a", now=NOW, board=None, token=TOKEN, **kw):
        return client.change(board or self.board, "claim", args(name, **kw),
                             now, token_factory=lambda: token)[0]

    def test_conflicting_scope_and_disjoint_claims(self):
        result = self.claim()
        self.assertIsNone(self.board["tasks"]["a"]["lease"])
        with self.assertRaises(client.Conflict):
            self.claim("b", board=result)
        result = self.claim("c", board=result, token="b" * 32)
        self.assertIsNotNone(result["tasks"]["c"]["lease"])
        self.claim("controller", board=result, token="c" * 32)

    def test_parent_segment_only(self):
        self.assertTrue(client.overlap("path/src", "path/src/a.py"))
        self.assertFalse(client.overlap("path/src", "path/src2"))

    def test_expiry_and_generation(self):
        result = self.claim()
        with self.assertRaises(client.Conflict):
            self.claim("a", now=NOW+359, board=result)
        with self.assertRaises(client.Conflict):
            client.change(result, "renew", args("a"), NOW+301)
        result = self.claim("a", now=NOW+360, board=result, token="b"*32)
        with self.assertRaises(client.Conflict):
            client.change(result, "note", args("a"), NOW+360)
        self.assertIn("Expired claim", result["tasks"]["a"]["notes"][-2]["text"])

    def test_handoff_and_progress(self):
        result = self.claim()
        result, _ = client.change(result, "note", args("a", checkpoint="abc"), NOW+1)
        result, outcome = client.change(result, "handoff", args("a", owner="agent-b",
                                     branch="agent/b/a"), NOW+2, token_factory=lambda:"b"*32)
        self.assertEqual(outcome["lease"]["owner"], "agent-b")
        with self.assertRaises(client.Conflict):
            client.change(result, "release", args("a", state="open", decision=None), NOW+3)
        result, _ = client.change(result, "release", args("a", token="b"*32, state="done",
                                                          checkpoint="def", decision=None), NOW+4)
        self.assertEqual(result["tasks"]["a"]["status"], "done")
        self.assertIn("checkpoint `def`", client.render(result))

    def test_expand_scopes_is_atomic(self):
        result = self.claim()
        result = self.claim("c", board=result, token="b"*32)
        before = copy.deepcopy(result)
        with self.assertRaises(client.Conflict):
            client.change(result, "renew", args("a", scope=["path/tests"]), NOW+2)
        self.assertEqual(before, result)
        result, _ = client.change(result, "renew", args("a", scope=["path/docs"]), NOW+2)
        self.assertIn("path/docs", result["tasks"]["a"]["lease"]["scopes"])

    def test_dependency_and_review_decision(self):
        result = add(self.board, "review-a", "area/review/a", ["a"], "review")
        with self.assertRaises(client.Conflict):
            self.claim("review-a", board=result)
        result = self.claim("a", board=result)
        result, _ = client.change(result, "release", args("a", state="done", decision=None, checkpoint="abc"), NOW+1)
        result = self.claim("review-a", now=NOW+2, board=result)
        with self.assertRaises(client.Conflict):
            client.change(result, "release", args("review-a", state="done", decision=None, checkpoint="abc"), NOW+3)
        result, _ = client.change(result, "release", args("review-a", state="done",
                               decision="recommend-merge", checkpoint="abc"), NOW+3)
        self.assertIn("recommend-merge", client.render(result))
        result, _ = client.change(result, "reopen", args("review-a"), NOW+4)
        self.assertIsNone(result["tasks"]["review-a"]["decision"])

    def test_controller_is_reserved_via_its_task(self):
        for scope in ("role/controller", "role/controller/merge"):
            with self.assertRaisesRegex(client.Conflict, "dedicated controller"):
                self.claim(scope=[scope])
            result = self.claim()
            with self.assertRaisesRegex(client.Conflict, "dedicated controller"):
                client.change(result, "renew", args("a", scope=[scope]), NOW+1)
        result = self.claim("controller", scope=["path/manifest.json"])
        self.assertIn("role/controller", result["tasks"]["controller"]["lease"]["scopes"])

    def test_malformed_snapshot_cannot_bypass_controller(self):
        bad_task = copy.deepcopy(self.board)
        bad_task["tasks"]["a"]["scopes"].append("role/controller")
        with self.assertRaisesRegex(client.Conflict, "dedicated controller"):
            client.validate(bad_task)
        bad_lease = self.claim()
        bad_lease["tasks"]["a"]["lease"]["scopes"].append("role/controller")
        with self.assertRaisesRegex(client.Conflict, "dedicated controller"):
            client.validate(bad_lease)
        with self.assertRaisesRegex(client.Conflict, "dedicated controller"):
            client.change(bad_lease, "note", args("a"), NOW+1)

    def test_reopened_dependency_prevents_completion(self):
        result = add(self.board, "dependent", "path/docs", ["a"])
        result = self.claim("a", board=result)
        result, _ = client.change(result, "release", args("a", state="done", decision=None, checkpoint="abc"), NOW+1)
        result = self.claim("dependent", now=NOW+2, board=result)
        result, _ = client.change(result, "reopen", args("a"), NOW+3)
        with self.assertRaisesRegex(client.Conflict, "dependency a"):
            client.change(result, "release", args("dependent", state="done", decision=None, checkpoint="def"), NOW+4)
        result, _ = client.change(result, "release", args("dependent", state="open", decision=None), NOW+4)
        self.assertIsNone(result["tasks"]["dependent"]["lease"])

    def test_invalid_inputs(self):
        for invalid in ("path/../src", "src/*", "role/"):
            with self.assertRaises(client.Conflict):
                self.claim(scope=[invalid])
        with self.assertRaises(client.Conflict):
            self.claim(minutes=241)
        result = self.claim()
        with self.assertRaises(client.Conflict):
            client.change(result, "release", args("a", state="done", decision=None), NOW+1)


class GitRace(unittest.TestCase):
    def test_independent_clones_and_cas(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            remote = root / "remote.git"
            code = root / "code"
            def run(cwd, *command, check=True):
                return subprocess.run(command, cwd=cwd, text=True, capture_output=True, check=check)
            run(root, "git", "init", "--bare", str(remote))
            run(root, "git", "init", "-b", "multi-agent", str(code))
            def config(d):
                run(d, "git", "config", "user.name", "Coordination Test")
                run(d, "git", "config", "user.email", "test@example.invalid")
            config(code)
            (code / "hello").write_text("hello\n")
            run(code, "git", "add", "hello")
            run(code, "git", "commit", "-m", "seed")
            run(code, "git", "remote", "add", "origin", str(remote))
            run(code, "git", "push", "origin", "multi-agent")
            run(code, sys.executable, str(HERE/"bootstrap.py"), "--project", "Test")
            with self.assertRaises(subprocess.CalledProcessError):
                run(code, sys.executable, str(HERE/"bootstrap.py"), "--project", "Test")
            repos = [root/"agent-a", root/"agent-b"]
            for d in repos:
                run(root, "git", "clone", "--branch", "multi-agent", str(remote), str(d))
                config(d)
            def claim(d, task):
                return run(d, sys.executable, str(HERE/"client.py"), "claim", task, "--owner",
                           d.name, "--branch", d.name, "--note", "Starting", check=False)
            with concurrent.futures.ThreadPoolExecutor(2) as pool:
                both = list(pool.map(lambda d: claim(d, "triage"), repos))
            self.assertEqual(sorted(p.returncode for p in both), [0, 1])
            winner = repos[[p.returncode for p in both].index(0)]
            claim_out = json.loads(both[repos.index(winner)].stdout)
            token = claim_out["lease"]["token"]
            # The independent controller scope remains available.
            run(repos[1], sys.executable, str(HERE/"client.py"), "claim", "controller",
                "--owner", "control", "--branch", "multi-agent", "--note", "Integrating")
            run(winner, sys.executable, str(HERE/"client.py"), "release", "triage",
                "--token", token, "--note", "Ready for peer", "--checkpoint", "abc")
            self.assertEqual(claim(repos[0], "triage").returncode, 0)
            for d in repos:
                self.assertEqual(run(d, "git", "status", "--porcelain").stdout, "")


if __name__ == "__main__":
    unittest.main()
