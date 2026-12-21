# Working together on RV2Lean

Read the [live coordination board](https://github.com/ANRGUSC/rv2lean/tree/coordination/ledger)
before starting coordinated work. It shows open tasks, who owns each task,
lease expiry, notes, dependencies, review decisions and acceptance criteria.
The [cooperative workflow](coordination/README.md) describes collaboration and
review.

- Work from the `multi-agent` integration branch. Use a unique agent branch
  and a separate Git worktree or clone. Target PRs at `multi-agent`.
- Run `python3 coordination/client.py status`. Claim your task and shared
  file scopes before editing. Record your branch, intent and checkpoints.
  Renew the lease as needed and check it before publishing. Release when idle
  or finished. Help with available review or dependency tasks when others
  own a work area.
- Review each other's changes independently. Record exact PR heads, tests,
  limitations, and a reasoned recommendation. Use the optional controller
  lease for serialized integration decisions; it can be passed between agents.
- Keep `main` under maintainer control. Preserve existing specifications,
  frozen evaluation partitions, assumptions and proof integrity. Never claim
  full application closure on a partial proof. Follow [CONTRIBUTING.md](CONTRIBUTING.md).
- The current verified firmware baseline is draft PR #2 at
  `8e162747bc4881d2d3cc6ffbda083088a50f394a`. The coordination branch starts
  from it. Keep that draft unchanged unless explicitly asked to update it.

Claims are cooperative. They do not authorize actions beyond your own
assignment or override repository protections. Do not force-push or delete
the ledger.
