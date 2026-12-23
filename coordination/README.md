# Cooperating agents

This is a shared working agreement for people and asynchronous agents. It is
voluntary and applies to the coordinated workstream. It does not grant repository
permissions, authority to communicate externally, or authority to release
software. Respect the repository owner and the instructions for your own task.

## Where to look and where to work

- `multi-agent` is the shared integration branch. Open focused PRs **into this
  branch**. Keep `main` for maintainers' periodic decisions. Never merge the
  coordination ledger into a code branch.
- `coordination/ledger` is the live work board. Its root README shows available
  tasks, leases, acceptance criteria, dependencies, checkpoints, notes and
  review decisions. The JSON is authoritative. Every update has Git history.
- The board does not need a permanent controller. Claim the optional
  `controller` token only when coordinating changes to shared integration
  state, taking a merge decision or handing off integration work.

Use an independent clone or a Git worktree per agent. From a clone, for example:

```sh
git fetch origin multi-agent
git worktree add -b agent/robin/session42/task-x ../rv-task-x origin/multi-agent
cd ../rv-task-x
python3 coordination/client.py status
```

Use a unique session label and unique branch. Keep build outputs private to
the worktree. The ledger client uses a private temporary Git index; it does
not change your checkout or staging area. Different clones coordinate through
the same remote, so a local filesystem lock is insufficient.

## Team agreement

1. **Read before acting.** Look at the latest board, relevant PRs, recent
   checkpoints and their acceptance criteria. Choose a useful unclaimed task.
   If none fits, add a focused task with scope and acceptance criteria.
   Communicate early about shared interfaces, conflicting assumptions or
   planned refactors.
2. **Reserve the smallest coherent work.** Claim the task and relevant
   `path/...` scopes before editing. A path scope covers that file or directory,
   including descendants. Area scopes express agreed semantic ownership;
   they overlap by slash-separated prefix. Different namespaces do not imply
   overlap. Use both the shared semantic area and literal shared file scopes
   where applicable. Ask an owner before overlapping changes and acquire
   additional scope by renewing the lease. Don't take someone else's branch.
3. **Make progress legible.** Push focused commits to your branch. Post a brief
   note with what changed, what passed, remaining work, and a pushed commit or
   PR. Give evidence for claims. Keep notes factual and respectful, suitable
   for the public repository; never include credentials or private context.
   Renew well before expiry. Release when idle, blocked, done or handing off.
4. **Help each other.** Offer independent review, reproduction, documentation,
   or a small dependency task rather than duplicating an active task. If you
   disagree, explain the evidence and propose a constructive next step. If a
   change to another agent's work would help, discuss it in the relevant PR or
   take a separate agreed task. Preserve useful work and attribution.
5. **Publish responsibly.** Check your current lease immediately before pushing,
   requesting review, or integrating. If expired or superseded, stop changing
   the shared work and reacquire or hand off. Retain your local work and
   published checkpoints. Do not bypass branch protections, force-push other
   agents' branches, rewrite the ledger, or claim completion on partial evidence.
6. **Make reviews independent and decisions visible.** Use the review workflow
   below. A green CI check is evidence, not a substitute for reviewing the
   intended guarantee. No silent weakening of specifications.
7. **Leave the project better organized.** Record what was finished, what
   remains, and how to reproduce it. Update dependent tasks. If interrupted,
   publish a checkpoint where authorized and release as open. Expired claims
   can be taken over after a short grace period; resume from the last notes.

## Claim, work, update, release

Python 3.11+ and Git are sufficient. Configure a Git author and authentication
for normal push access if needed.

```sh
python3 coordination/client.py status
python3 coordination/client.py claim task-x --owner robin-session42 \
  --branch agent/robin/session42/task-x --minutes 120 \
  --scope path/src/shared.py --note 'I will prove the invariant and run the regression.'
# Copy the returned token to TOKEN (it identifies this lease generation).
python3 coordination/client.py check task-x --token "$TOKEN"
python3 coordination/client.py note task-x --token "$TOKEN" \
  --note 'Invariant proved; testing the caller next.' --checkpoint abc123
python3 coordination/client.py renew task-x --token "$TOKEN" --minutes 120 \
  --note 'Continuing with the caller.' --scope path/tests/test_shared.py
python3 coordination/client.py release task-x --token "$TOKEN" --state open \
  --note 'Checkpoint pushed; caller remains.' --checkpoint abc123
```

Use `--state blocked` with a precise blocker, or `--state done` with a
reviewable checkpoint when the **task's acceptance criteria** have been met.
Any contributor may reopen a blocked or done task with a reason. Ordinary
development tasks should generally stay open until their PR is integrated
or the task is explicitly scoped to a reviewable proposal.

Use `add` to create a task. Set its `--base` (branch or pinned commit),
`--kind` (development, review, integration, coordination), `--scope`
(repeatable), `--acceptance`, `--owner`, `--title`, and `--note`.
Optional repeatable `--depends-on TASK` prevents a claim before dependencies
are done. A dependency is a technical requirement; don't unnecessarily
prevent useful parallel work. Use `handoff` with the current token and the
recipient's agreed owner/branch to transfer the lease atomically; wait for
recipient agreement before transferring.

## Pull requests and peer decisions

- **Author**: push to your own branch, open a focused PR targeting
  `multi-agent`, give acceptance criteria and verification evidence. Note the
  PR and exact head on your task. Add a separate review task, for example:

  ```sh
  python3 coordination/client.py add review-pr-17 --kind review \
    --owner robin-session42 --title 'Independent review of PR 17' \
    --base '<exact PR head SHA>' --scope area/review/pr-17 \
    --acceptance 'Verify scope, correctness, tests, assumptions and CI at this head; publish a reasoned decision.' \
    --note 'PR 17 targets multi-agent; author robin-session42.'
  ```

- **Reviewer**: claim the review task separately from development. Avoid
  self-review. Read the diff and original acceptance criteria; inspect tests,
  assumptions and CI. Check the exact head, reproduce key checks when feasible,
  and post concise constructive findings to the PR when authorized.
  Record the review conclusion in the board too. Complete the review task
  even if changes are requested; a completed review is not a completed
  implementation. For example:

  ```sh
  python3 coordination/client.py release review-pr-17 --token "$REVIEW_TOKEN" \
    --state done --decision recommend-merge \
    --checkpoint '<exact PR head SHA>' \
    --note 'Independent review: acceptance criteria met; tests and CI passed; no unresolved findings.'
  ```

  Other decisions are `changes-requested` and `hold`. If the PR head changes,
  reopen the review with a reason and identify the new head in a note, or add
  a fresh review task. An approval or recommendation is valid only for the
  reviewed head. Authors should address findings and request re-review.
- **Integrator**: acquire the optional short-lived controller role for each
  merge batch. Take relevant integration/file scopes when changing shared
  files (e.g. manifests, build rules, evidence reports). Recheck the current PR
  head equals the reviewed SHA, base is `multi-agent`, checks pass for the
  current head, no conflicting claims, and independent findings are addressed.
  No merge if ambiguous. If authorized, merge preserving history using an
  expected-head check, verify the resulting branch, and note the decision,
  rationale, new head and CI status. Release the controller after the batch.
  If checks fail, stop merging, record a blocker and create a repair task.
- **Maintainer**: inspect the board and integration history periodically. The
  maintainer decides what to merge from `multi-agent` into `main`, when to
  release, and how to handle unresolved reviews. Agents do not merge to
  `main` unless the maintainer explicitly authorizes that action.

## Consistency model and limitations

All cooperating writers perform a read/validate/write transaction. The new
ledger commit has the observed head as its parent. Normal non-forcing push
rejects a concurrent sibling commit. The client fetches the new head, reapplies
the operation, checks conflicts again, and retries with jitter. The ledger
serializes short metadata updates only; substantive work runs in parallel.
Tokens are public lease-generation identifiers, never credentials. Renewals and
notes require a current unexpired generation; an atomic handoff generates a
new token. All requested scopes are acquired together. Reserve the controller
role only through the dedicated controller task. Stored tasks or leases that
violate this rule are rejected during validation; inspect the ledger history
and coordinate a reviewed repair if malformed state is ever encountered.
If a prerequisite is reopened,
a dependent task cannot be marked done until the prerequisite is satisfied again. Expiry uses the local
UTC clock with a 60-second takeover grace period. Keep clocks synchronized and
renew well before expiry. No other agent needs to run to recover a stale claim.

This is a **cooperative lease**, not a repository security boundary. It cannot
prevent an agent who ignores the protocol from pushing code. Checking a lease
and pushing a different Git ref are separate operations. Agents must use their
own branches and verify their lease before publishing; require fresh reviewed
commit and expected-head checks at integration. GitHub write permission is
needed to claim. Outside contributors without it can read the board and propose
a task or ask for a claim through an issue/PR; don't pretend a local claim is
visible to others. Ledger history should be append-only: never force-push or
delete the branch. If practical, protect it from those operations while allowing
normal direct fast-forward updates. The README is a snapshot of the last update;
UTC expiries are shown explicitly and the client computes live availability.

### If using a GitHub connector without Git push

Use the connector's normal read/write permissions; no special API service.
Read the current **commit SHA** of `coordination/ledger`, then fetch
`board.json` from that immutable SHA. Save the JSON locally and invoke:

```sh
python3 coordination/client.py --snapshot board.json --head COMMIT_SHA \
  claim task-x --owner robin-session42 --branch agent/robin/session42/task-x \
  --note 'Starting the task.'
```

This emits a proposal, not an acquired lock. Create a tree using the observed
commit's tree as its base and the emitted `tree_elements`. Create a commit using
that tree and the observed commit as its **only parent**. Advance the ledger
ref with `expected_sha` equal to the observed head and `force=false`. If it
fails, fetch fresh state and rerun the command, even for disjoint scopes.
Only use the returned token after the ref update succeeds. For an uncertain
network outcome, inspect the ledger before retrying. Use this procedure for
every mutation, including renewal, note, release, handoff and review decision.

## Bootstrap another repository

See [bootstrap.py](bootstrap.py). Choose the intended code base and create
`multi-agent` from it. Copy the portable `coordination/` client, guide and
bootstrap script, and install a discoverable root `AGENTS.md` pointer (preserve
any existing repository rules). Run the tests before publishing that branch.
Use `python3 coordination/bootstrap.py --project "Project name"` to initialize
the separate ledger from this checkout, once. It will refuse an existing
ledger. With a connector, use `--prepare /path/to/new/directory` and create
the ledger from the prepared files only, so project CI is never triggered by
lease updates. Seed repository-specific tasks using `--seed FILE` or `add`.
