#!/usr/bin/env python3
"""Cooperative task leases on a dedicated, fast-forward-only Git branch."""
from __future__ import annotations

import argparse
import copy
import datetime as dt
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
import uuid
from pathlib import Path

LEDGER = "refs/heads/coordination/ledger"
BOARD = "board.json"
GRACE_SECONDS = 60
MIN_MINUTES = 5
MAX_MINUTES = 240
ID = re.compile(r"[a-z0-9][a-z0-9-]{0,63}\Z")
SEGMENT = re.compile(r"[A-Za-z0-9_.-]+\Z")
SHA = re.compile(r"[0-9a-f]{40}\Z")


class Conflict(ValueError):
    """Invalid or conflicting task operation."""


def require(test, message):
    if not test:
        raise Conflict(message)


def clean(value, label, limit=500):
    require(isinstance(value, str) and 0 < len(value.strip()) <= limit
            and not any(ord(c) < 32 or ord(c) == 127 for c in value),
            f"{label} must be nonempty, single-line text (max {limit} characters)")
    return value.strip()


def scopes(values):
    require(bool(values), "at least one scope is required")
    for value in values:
        parts = value.split("/")
        require(parts[0] in {"area", "path", "role"} and len(parts) >= 2
                and all(SEGMENT.fullmatch(p) and p not in {".", ".."} for p in parts),
                f"invalid scope: {value}")
    return sorted(set(values))


def overlap(left, right):
    return left == right or left.startswith(right + "/") or right.startswith(left + "/")


def claim_scopes(ident, values):
    requested = scopes(values)
    require(ident == "controller" or not any(overlap(s, "role/controller") for s in requested),
            "reserve role/controller through the dedicated controller task")
    return requested


def live(lease, now):
    return lease is not None and now < lease["expires"]


def reserved(lease, now):
    return lease is not None and now < lease["expires"] + GRACE_SECONDS


def iso(seconds):
    return dt.datetime.fromtimestamp(seconds, dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


def validate(board):
    require(isinstance(board, dict) and board.get("schema") == 1
            and isinstance(board.get("tasks"), dict), "unknown ledger schema")
    clean(board["project"], "project name", 140)
    require(board["integration_branch"] == "multi-agent", "unknown integration branch")
    for ident, task in board["tasks"].items():
        require(ID.fullmatch(ident), f"invalid task ID {ident}")
        for key in ("title", "base", "acceptance"):
            clean(task[key], key, 1200)
        require(task["status"] in {"open", "blocked", "done"}, "invalid task status")
        require(task["kind"] in {"development", "review", "integration", "coordination"}, "invalid task kind")
        require(task.get("decision") in {None, "recommend-merge", "changes-requested", "hold"}, "invalid review decision")
        if task["kind"] == "review" and task["status"] == "done":
            require(task["decision"] is not None, "done review needs a decision")
        claim_scopes(ident, task["scopes"])
        require(isinstance(task["depends_on"], list)
                and all(d in board["tasks"] and d != ident for d in task["depends_on"]),
                f"invalid dependencies for {ident}")
        require(isinstance(task["notes"], list), "invalid notes")
        for note in task["notes"]:
            clean(note["author"], "author", 96)
            clean(note["text"], "note", 1200)
            if note.get("checkpoint"):
                clean(note["checkpoint"], "checkpoint", 240)
            require(isinstance(note["at"], int) and note["at"] >= 0, "invalid note time")
        lease = task["lease"]
        if lease is not None:
            require(task["status"] == "open", "only open tasks can have a lease")
            for key in ("owner", "branch"):
                clean(lease[key], key, 140)
            require(re.fullmatch(r"[0-9a-f]{32}", lease["token"]) and
                    isinstance(lease["expires"], int) and lease["expires"] >= 0,
                    "invalid lease")
            claim_scopes(ident, lease["scopes"])
            require(set(task["scopes"]) <= set(lease["scopes"]), "lease omits task scopes")
    # Check cycles even on input from another client.
    def visit(task, trail):
        require(task not in trail, "dependency cycle")
        for dep in board["tasks"][task]["depends_on"]:
            visit(dep, trail | {task})
    for task in board["tasks"]:
        visit(task, set())
    controller = board["tasks"].get("controller")
    require(controller is not None and controller["scopes"] == ["role/controller"]
            and controller["status"] == "open" and not controller["depends_on"],
            "controller must remain an open, independent lease")


def blockers(board, ident, requested, now, *, skip_self=False):
    task = board["tasks"][ident]
    result = [f"dependency {d} ({board['tasks'][d]['status']})"
              for d in task["depends_on"] if board["tasks"][d]["status"] != "done"]
    for other, entry in board["tasks"].items():
        if skip_self and other == ident:
            continue
        lease = entry["lease"]
        if reserved(lease, now):
            if other == ident or any(overlap(a, b) for a in requested for b in lease["scopes"]):
                result.append(f"{other} held by {lease['owner']} until {iso(lease['expires'])} (+60s grace)")
    return result


def append_note(task, author, message, now, checkpoint=None):
    entry = {"at": now, "author": clean(author, "author", 96),
             "text": clean(message, "note", 1200)}
    if checkpoint:
        entry["checkpoint"] = clean(checkpoint, "checkpoint", 240)
    task["notes"] = (task["notes"] + [entry])[-12:]


def duration(minutes):
    require(MIN_MINUTES <= minutes <= MAX_MINUTES,
            f"lease duration must be {MIN_MINUTES}–{MAX_MINUTES} minutes")
    return minutes * 60


def holding(task, token, now):
    lease = task["lease"]
    require(live(lease, now) and lease["token"] == token,
            "lease expired, released or replaced; claim afresh before publishing")
    return lease


def change(board, action, args, now, *, token_factory=lambda: uuid.uuid4().hex):
    """Pure transition. A caller must commit the result against the observed head."""
    validate(board)
    result = copy.deepcopy(board)
    tasks = result["tasks"]
    ident = args.task
    require(bool(ID.fullmatch(ident)), "task ID must be lowercase letters, digits or hyphens")
    if action == "add":
        require(ident not in tasks, f"task already exists: {ident}")
        require(all(d in tasks for d in args.depends_on), "unknown dependency")
        requested = scopes(args.scope)
        require(not any(overlap(s, "role/controller") for s in requested),
                "controller already has a dedicated task")
        task = {"title": clean(args.title, "title"), "base": clean(args.base, "base", 240),
                "acceptance": clean(args.acceptance, "acceptance", 1200),
                "status": "open", "kind": args.kind, "decision": None, "depends_on": sorted(set(args.depends_on)),
                "scopes": requested, "lease": None, "notes": []}
        append_note(task, args.owner, args.note, now)
        tasks[ident] = task
    else:
        require(ident in tasks, f"unknown task: {ident}")
        task = tasks[ident]
        if action == "claim":
            require(task["status"] == "open", f"task is {task['status']}; reopen first")
            requested = claim_scopes(ident, task["scopes"] + args.scope)
            issues = blockers(result, ident, requested, now)
            require(not issues, "; ".join(issues))
            if task["lease"]:
                old = task["lease"]
                append_note(task, "ledger", f"Expired claim by {old['owner']} on {old['branch']}. Resume from its notes.", now)
            task["lease"] = {"owner": clean(args.owner, "owner", 96),
                             "branch": clean(args.branch, "branch", 140),
                             "token": token_factory(), "expires": now + duration(args.minutes),
                             "scopes": requested}
            append_note(task, args.owner, args.note, now, args.checkpoint)
        elif action == "reopen":
            require(task["status"] in {"blocked", "done"} and not task["lease"],
                    "only an unleased blocked or done task can be reopened")
            task["status"] = "open"
            task["decision"] = None
            append_note(task, args.owner, args.note, now)
        else:
            lease = holding(task, args.token, now)
            if action == "renew":
                requested = claim_scopes(ident, lease["scopes"] + args.scope)
                problems = blockers(result, ident, requested, now, skip_self=True)
                require(not problems, " | ".join(problems))
                lease["scopes"] = requested
                lease["expires"] = now + duration(args.minutes)
                append_note(task, lease["owner"], args.note, now, args.checkpoint)
            elif action == "note":
                append_note(task, lease["owner"], args.note, now, args.checkpoint)
            elif action == "release":
                require(ident != "controller" or args.state == "open",
                        "controller can only be released as open")
                require(args.state != "done" or args.checkpoint,
                        "provide a reviewable checkpoint when marking done")
                if args.state == "done":
                    problems = blockers(result, ident, lease["scopes"], now, skip_self=True)
                    require(not problems, "cannot complete while blocked: " + " | ".join(problems))
                append_note(task, lease["owner"], args.note, now, args.checkpoint)
                require(not args.decision or task["kind"] == "review", "only reviews have review decisions")
                require(task["kind"] != "review" or args.state != "done" or args.decision,
                        "closing a review needs a decision")
                task["decision"] = args.decision
                task["status"] = args.state
                task["lease"] = None
            elif action == "handoff":
                new_owner = clean(args.owner, "owner", 96)
                new_branch = clean(args.branch, "branch", 140)
                append_note(task, lease["owner"], f"Handoff to {new_owner}: {args.note}", now, args.checkpoint)
                lease.update(owner=new_owner, branch=new_branch, token=token_factory(),
                             expires=now + duration(args.minutes))
            else:
                raise Conflict(f"unsupported action {action}")
    result["updated"] = now
    validate(result)
    return result, {"task": ident, "status": task["status"], "lease": task["lease"]}


def encode(board):
    return json.dumps(board, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def md(value):
    # Keep public notes as text, rather than as executable markup or mentions.
    return re.sub(r"([\\`*_{}\[\]<>|@])", r"\\\1", str(value))


def render(board, now=None):
    validate(board)
    view = board["updated"] if now is None else now
    lines = [f"# {md(board['project'])} · live agent work board", "",
             "[How to participate](coordination/README.md) · [Machine-readable ledger](board.json)", "",
             "**Read first:** Claim an available task before editing. Use your own code branch. "
             "Post a note with a pushed checkpoint when you make progress. Renew or release your claim. "
             "No master agent is necessary. The optional controller is for shared integration work.",
             "", f"Board as of {iso(view)}. Claims expire automatically; allow 60 seconds after expiry "
             "before taking over. Run the client for live availability and conflicts.", ""]
    sections = {"Available": [], "Reserved": [], "Waiting": [], "Done": []}
    for ident, task in board["tasks"].items():
        lease = task["lease"]
        why = blockers(board, ident, task["scopes"], view)
        category = ("Done" if task["status"] == "done" else "Reserved" if reserved(lease, view)
                    else "Waiting" if task["status"] == "blocked" or why else "Available")
        detail = [f"### `{ident}` — {md(task['title'])}", "",
                  f"- Kind: {task['kind']} · start from `{md(task['base'])}`",
                  "- Scopes: " + ", ".join(f"`{s}`" for s in task["scopes"]),
                  f"- Acceptance: {md(task['acceptance'])}"]
        if lease:
            detail.extend([f"- {'Owner' if reserved(lease, view) else 'Last owner (expired)'}: "
                           f"{md(lease['owner'])} · branch `{md(lease['branch'])}` · expires **{iso(lease['expires'])}**",
                           "- Held scopes: " + ", ".join(f"`{s}`" for s in lease["scopes"])])
        if why and category == "Waiting":
            detail.append("- Waiting on: " + md("; ".join(why)))
        if task.get("decision"):
            detail.append(f"- Review decision: **{task['decision']}**")
        if task["notes"]:
            detail.extend(["- Recent notes:", *[
                f"  - {iso(n['at'])} · **{md(n['author'])}** — {md(n['text'])}"
                + (f" · checkpoint `{md(n['checkpoint'])}`" if n.get("checkpoint") else "")
                for n in task["notes"][-3:]]])
        detail.append("")
        sections[category].extend(detail)
    for category, content in sections.items():
        lines.extend([f"## {category}", "", *(content or ["None.", ""])])
    lines.extend(["Every change is recorded in this branch's Git history. Never merge this state branch into a code branch.", ""])
    return "\n".join(lines)


def git(*args, input=None, env=None, check=True):
    return subprocess.run(["git", *args], input=input, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True, env=env, check=check)


def read_remote(remote):
    ref = "refs/coordination/snapshots/" + uuid.uuid4().hex
    try:
        git("fetch", "--no-tags", "--no-write-fetch-head", remote, f"{LEDGER}:{ref}")
        head = git("rev-parse", ref).stdout.strip()
        board = json.loads(git("show", f"{head}:{BOARD}").stdout)
        validate(board)
        return head, board
    finally:
        git("update-ref", "-d", ref, check=False)


def make_commit(head, board, message):
    # A private index means no checkout, staging-area or worktree mutation.
    with tempfile.TemporaryDirectory() as tmp:
        env = {**os.environ, "GIT_INDEX_FILE": str(Path(tmp) / "index")}
        git("read-tree", head, env=env)
        for name, contents in ((BOARD, encode(board)), ("README.md", render(board))):
            blob = git("hash-object", "-w", "--stdin", input=contents).stdout.strip()
            git("update-index", "--add", "--cacheinfo", f"100644,{blob},{name}", env=env)
        tree = git("write-tree", env=env).stdout.strip()
    return git("commit-tree", tree, "-p", head, "-m", message).stdout.strip()


def transact(remote, action, args):
    for _ in range(8):
        head, board = read_remote(remote)
        updated, outcome = change(board, action, args, int(time.time()))
        commit = make_commit(head, updated, f"coordination: {action} {args.task}")
        # Normal fast-forward only. A concurrent sibling commit cannot be pushed.
        push = git("push", "--porcelain", remote, f"{commit}:{LEDGER}", check=False)
        if push.returncode == 0:
            return {**outcome, "commit": commit}
        fresh, _ = read_remote(remote)
        if git("merge-base", "--is-ancestor", commit, fresh, check=False).returncode == 0:
            return {**outcome, "commit": commit}
        if head == fresh or git("merge-base", "--is-ancestor", head, fresh, check=False).returncode != 0:
            raise Conflict(f"ledger push failed or history changed: {push.stderr.strip()}")
        time.sleep(random.uniform(0.04, 0.25))
    raise Conflict("ledger changed repeatedly; retry from fresh status")


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", default="origin")
    parser.add_argument("--snapshot", type=Path, help="offline snapshot; mutations output a CAS proposal")
    parser.add_argument("--head", help="exact ledger commit used to fetch snapshot (for mutations)")
    subs = parser.add_subparsers(dest="action", required=True)
    status = subs.add_parser("status", help="show the live task board")
    status.add_argument("--json", action="store_true")
    def task_parser(name):
        p = subs.add_parser(name)
        p.add_argument("task")
        return p
    def owner_branch(p):
        p.add_argument("--owner", required=True, help="unique agent/session label")
        p.add_argument("--branch", required=True, help="agent's code branch")
    def minutes(p):
        p.add_argument("--minutes", type=int, default=120)
    def note(p, checkpoint=True):
        p.add_argument("--note", required=True)
        if checkpoint:
            p.add_argument("--checkpoint", help="public pushed commit, branch or PR reference")
    def token(p):
        p.add_argument("--token", required=True, help="current public lease generation")
    p = task_parser("claim"); owner_branch(p); minutes(p); note(p); p.add_argument("--scope", action="append", default=[])
    p = task_parser("add")
    for name in ("owner", "title", "base", "acceptance"):
        p.add_argument("--" + name, required=True)
    p.add_argument("--scope", action="append", required=True)
    p.add_argument("--kind", choices=("development", "review", "integration", "coordination"), default="development")
    p.add_argument("--depends-on", action="append", default=[]); note(p, False)
    p = task_parser("check"); token(p)
    p = task_parser("renew"); token(p); minutes(p); note(p); p.add_argument("--scope", action="append", default=[])
    p = task_parser("note"); token(p); note(p)
    p = task_parser("release"); token(p); note(p); p.add_argument("--state", choices=("open", "blocked", "done"), default="open")
    p.add_argument("--decision", choices=("recommend-merge", "changes-requested", "hold"))
    p = task_parser("handoff"); token(p); owner_branch(p); minutes(p); note(p)
    p = task_parser("reopen"); p.add_argument("--owner", required=True); note(p, False)
    args = parser.parse_args()
    try:
        now = int(time.time())
        if args.snapshot or args.action in {"status", "check"}:
            if args.snapshot:
                head, board = args.head, json.loads(args.snapshot.read_text())
                validate(board)
            else:
                head, board = read_remote(args.remote)
            if args.action == "status":
                print(encode(board) if args.json else render(board, now), end="")
            elif args.action == "check":
                require(args.task in board["tasks"], "unknown task")
                lease = holding(board["tasks"][args.task], args.token, now)
                require(not blockers(board, args.task, lease["scopes"], now, skip_self=True), "dependencies changed or scope conflict")
                print(json.dumps({"commit": head, "lease": lease}))
            else:
                require(head and SHA.fullmatch(head), "--head must be the exact snapshot commit SHA")
                updated, outcome = change(board, args.action, args, now)
                print(json.dumps({"expected_sha": head, "message": f"coordination: {args.action} {args.task}",
                                  "tree_elements": [{"path": path, "mode": "100644", "type": "blob", "content": content}
                                                    for path, content in ((BOARD, encode(updated)), ("README.md", render(updated)))],
                                  "result": outcome}, indent=2))
        else:
            print(json.dumps(transact(args.remote, args.action, args), indent=2))
    except (Conflict, KeyError, TypeError, OSError, subprocess.CalledProcessError, json.JSONDecodeError) as exc:
        print(f"coordination: {exc}", file=sys.stderr)
        if isinstance(exc, subprocess.CalledProcessError):
            print(exc.stderr, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(cli())
