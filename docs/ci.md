# RV2Lean check selection

The RV2Lean workflow reports a scope job on every event. Main, multi-agent,
tags and manual dispatches always run both verification jobs. Feature pushes
look for a queued, running or successful PR run of this workflow from the
same repository, branch and commit. If found, the PR run owns verification.
A first push before a PR exists can still run both jobs. A missing API
response never suppresses verification.

For pull requests the classifier compares the merge tree with its base.
Feature pushes without a matching PR run always verify the full tree.
Unknown ranges, empty diffs, workflow changes, scripts, fixtures and
mixed code changes run the full checks. Changes confined to Markdown in
docs or benchmarks, RELEASES.md and README.md run a whitespace check.
README.md also runs reproduction because it supplies package metadata.
Other workflows retain their own triggers.

Run `python3 .github/ci/tests_scope.py` to test selection. Dispatch RV2Lean
manually for a full verification run on any branch.

Feature pushes use distinct job names so that a skipped push job cannot
stand in for a required PR check. Superseded feature pushes and PR runs
are cancelled within the same event and ref. Integration, tag and manual
runs stay independent. On selector failure both jobs are attempted and
the failing selector keeps the workflow red.

For future branch protection, require a stable PR-specific aggregate
that validates the selected mode and applicable job results. GitHub
can show unevaluated names for skipped jobs. The selector alone does
not prove the verification jobs passed.
