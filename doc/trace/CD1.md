# TRACE CD1. The documentation fast path under `main`'s branch protection

21 December: Tim protected `main` (a pull request is required; `all green` is the one required check). A docs-only pull request got no CI run at all (`paths-ignore`), so it could never report `all green`. Now every pull request runs, and the Lean jobs are skipped when nothing but documentation changed. Check CD1 in `doc/CHECKS.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| Job `changes`: docs-only when the PR's merge into its base changes at least one path, every one under `doc/` or ending in `.md` | Tim, 17 December (docs-only PRs skip the Lean checks) | `.github/workflows/ci.yml`, job `changes`; the same test as `scripts/integrate.py` `docs_only` |
| `build`, `audit`, `imports`, `self-test` skipped for a docs-only PR; `scripts` always runs | Tim, 17 December | `.github/workflows/ci.yml`, the jobs' `if` |
| `all green` for a docs-only PR: the four Lean jobs skipped, `changes` and `scripts` green; otherwise every job green | `main`'s branch protection (Tim, 21 December); K3 of `doc/TASK-I7.md` | `.github/workflows/ci.yml`, job `all-green` |
| The integrator waits for a docs-only PR's `all green` instead of merging on review alone; still no refresh | `CLAUDE.md` step 3; CHECKS rule 5 | `scripts/integrate.py` `decide`, self-test cases "documentation fast path" |
