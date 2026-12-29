import unittest
from rv_scope import classify, covered


class ScopeTest(unittest.TestCase):
    def test_paths(self):
        self.assertEqual(classify([b"docs/file.md", b"benchmarks/firmware-c3/README.md"]), "docs")
        self.assertEqual(classify([b"README.md", b"RELEASES.md"]), "package")
        for paths in ([], [b"docs/x.md", b"RV2Lean.lean"], [b"docs/guide.md", b"docs/test.py"],
                      [b".github/workflows/check.yml"], [b"docs/renamed.md", b"tools/old.py"],
                      [b"tests/injected\n.md"], [b"vendor/a.md"], [b"docs/abc\xff"]):
            self.assertEqual(classify(paths), "full")

    def test_pr_33(self):
        # Historical Markdown-only change that includes wheel metadata.
        paths = [
            b"README.md",
            b"RELEASES.md",
            b"benchmarks/corpus/ADMISSION.md",
            b"benchmarks/firmware-c3/EmonEvidence.md",
            b"benchmarks/firmware-c3/OTHER_APP_REFINEMENT.md",
            b"benchmarks/firmware-c3/README.md",
            b"benchmarks/firmware-c3/Tasmota.md",
            b"docs/validation.md",
        ]
        self.assertEqual(classify(paths), "package")
        self.assertEqual(classify(paths[1:]), "docs")
        self.assertEqual(classify(paths + [b"Audit.lean"]), "full")

    def test_same_pr_run_only(self):
        run = dict(event="pull_request", head_sha="sha", head_branch="topic",
                   head_repository={"full_name": "org/repo"}, status="in_progress")
        def matches(**changes):
            return covered([dict(run, **changes)], "org/repo", "topic", "sha")
        self.assertTrue(matches())
        self.assertTrue(matches(status="completed", conclusion="success"))
        for changes in (dict(status="completed", conclusion="cancelled"),
                        dict(status="completed", conclusion="failure"),
                        dict(head_repository=None), dict(head_repository={"full_name": "fork/repo"}),
                        dict(event="push"), dict(head_sha="old"), dict(head_branch="other")):
            self.assertFalse(matches(**changes))


if __name__ == "__main__":
    unittest.main()
