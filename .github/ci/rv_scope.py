"""Select RV2Lean verification without interpreting arbitrary filenames as text."""
import json
import os
import subprocess
import sys


def covered(runs, repo, branch, sha):
    return any(
        run["event"] == "pull_request"
        and run["head_sha"] == sha
        and run["head_branch"] == branch
        and (run.get("head_repository") or {}).get("full_name") == repo
        and run["status"] in ("queued", "in_progress", "completed")
        and (run["status"] != "completed" or run["conclusion"] == "success")
        for run in runs
    )


def classify(paths):
    # README.md is wheel metadata, so retain the install and reproduction checks.
    def prose(path):
        return path.endswith(b".md") and path.startswith((b"docs/", b"benchmarks/"))

    if not paths or not all(prose(p) or p in (b"README.md", b"RELEASES.md") for p in paths):
        return "full"
    return "package" if b"README.md" in paths else "docs"


if __name__ == "__main__":
    if sys.argv[1] == "--covered":
        env = os.environ
        sys.exit(0 if covered(json.load(sys.stdin)["workflow_runs"], env["GITHUB_REPOSITORY"],
                              env["GITHUB_REF_NAME"], env["GITHUB_SHA"]) else 1)
    base = sys.argv[1]
    paths = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", base, "HEAD", "--"]
    ).split(b"\0")[:-1]
    mode = classify(paths)
    if mode != "full":
        subprocess.run(["git", "diff", "--check", base, "HEAD", "--"], check=True)
    print(mode)
