#!/usr/bin/env python3
"""Initialize a new state-only coordination ledger without modifying code."""
from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile
import time
from pathlib import Path

from client import BOARD, LEDGER, encode, git, render, validate

HERE = Path(__file__).resolve().parent


def initial(project, now):
    def task(title, acceptance, kind, scope):
        return dict(title=title, acceptance=acceptance, kind=kind, scopes=[scope],
                    base="multi-agent", status="open", decision=None, depends_on=[],
                    lease=None, notes=[])
    return {"schema": 1, "project": project, "integration_branch": "multi-agent",
            "updated": now, "tasks": {
                "controller": task("Temporary integration controller",
                                   "Record current integration decisions and release the role between batches.",
                                   "integration", "role/controller"),
                "triage": task("Identify useful focused tasks and review needs",
                               "Add actionable work with explicit scopes and acceptance criteria; avoid duplicating active work.",
                               "coordination", "area/triage")}}


def prepare(directory, board):
    validate(board)
    directory.mkdir(parents=True, exist_ok=False)
    (directory / BOARD).write_text(encode(board))
    (directory / "README.md").write_text(render(board))
    (directory / "coordination").mkdir()
    for name in ("client.py", "README.md", "bootstrap.py", "test_client.py"):
        (directory / "coordination" / name).write_bytes((HERE / name).read_bytes())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project", required=True)
    p.add_argument("--remote", default="origin")
    p.add_argument("--seed", type=Path, help="optional additional tasks in full board schema")
    p.add_argument("--prepare", type=Path, help="write new directory only; use for connector-based bootstrap")
    args = p.parse_args()
    board = json.loads(args.seed.read_text()) if args.seed else initial(args.project, int(time.time()))
    if board["project"] != args.project:
        p.error("seed is for a different project")
    if args.prepare:
        prepare(args.prepare, board)
        return
    if git("branch", "--show-current").stdout.strip() != "multi-agent":
        p.error("initialize from your intended multi-agent code checkout")
    exists = git("ls-remote", "--refs", args.remote, LEDGER).stdout.strip()
    if exists:
        p.error("ledger already exists; use client.py status")
    head = git("rev-parse", "HEAD").stdout.strip()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp) / "state"
        prepare(folder, board)
        env = {**os.environ, "GIT_INDEX_FILE": str(Path(tmp) / "index")}
        git("read-tree", "--empty", env=env)
        for file in sorted(folder.rglob("*")):
            if file.is_file():
                blob = git("hash-object", "-w", str(file)).stdout.strip()
                git("update-index", "--add", "--cacheinfo",
                    f"100644,{blob},{file.relative_to(folder).as_posix()}", env=env)
        tree = git("write-tree", env=env).stdout.strip()
        commit = git("commit-tree", tree, "-p", head, "-m", "coordination: initialize work board").stdout.strip()
        git("push", args.remote, f"{commit}:{LEDGER}")
        print(commit)


if __name__ == "__main__":
    main()
