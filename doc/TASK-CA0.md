# CA0 — Isolate the Agda study in CI

23 December 2026 · Task for Claude Code · [Work streams](STREAMS.md) · [CA1](TASK-CA1.md)

Keep one protected `main` and one integration queue. Preserve all Lean checks. An Agda-only implementation change must run its own verification without starting a Lean build. A Lean-only change must not install Agda.

## Implementation

1. Review [CI](../.github/workflows/ci.yml), [the integrator](../scripts/integrate.py), their tests and [CHECKS](CHECKS.md). Identify every consumer of the documentation-only decision, including speculative builds. Distinguish whether a change requires integration against the current base from which jobs it requires. Agda code always counts as code.
2. Specify one path classification policy. Use one implementation where practicable, otherwise run identical fixtures against each consumer. Keep the classifier's own changes subject to full checks. Treat unavailable or incomplete change lists conservatively. Check both sides of renames, copies and moves, including changes across directories and deletions.
3. Establish a reproducible Agda job with a pinned compiler and a minimal safe Cubical smoke test. Keep executable inputs under `agda/`, including the project's own dependency pins and test scripts. Keep generated files and caches separate from Lake. Give a clean-checkout command. Do not require the study's scientific results to land CA0.
4. Retain the always-running required `all green` check. It must reject a failed classifier or a missing, cancelled, skipped or failed required job. A job deliberately omitted by a successful routing decision is allowed. Preserve the existing protections on base and head revisions and documentation-only integration.

## Routing tests

| Change | Expected jobs in addition to classification and final verdict |
| --- | --- |
| Only known non-executable documentation | Existing documentation path |
| Known Lean-only inputs | Existing Lean suite |
| Agda source, test, pin or build script only | Agda suite |
| Both hosts, shared executable inputs or common workflow logic | Both suites |
| Unknown path, empty or truncated inventory | Both suites or explicit failure |

Test mixed documentation and code, a rename from Lean into Agda, moving code into documentation, a deleted pin and a newly added unrecognised file. Ensure executable inputs such as literate sources or test data cannot bypass checks merely by carrying a Markdown suffix. Keep the existing behaviour for genuine documentation. Exercise deliberate failures of each required job and the final verdict.

## Evidence

Submit a focused infrastructure PR. Include fixtures, results for both consumers, the smoke command, cache keys and updated integration documentation. Show the actual jobs selected on the PR and distinguish simulated cases from live runs. Use CA1's first Agda-only PR to confirm the live routing. If the toolchain cannot be installed or checked, retain the existing checks and report the blocker. Never grant a green result for untested code.
