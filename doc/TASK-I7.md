# Task brief: step I7 (integration: measure by stage, run checks side by side, publish the store by tree, move the queue by script)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 1), `doc/integration/PLAN.md` (P0 to P3), and `doc/DESIGN.md` D29

**Near the root:** nothing. This step edits the workflows, scripts and documentation, and no Lean source. It is a workflow change, so it lands alone, never in a batch.

## Goal and scope

`doc/integration/PLAN.md` gives the evidence. Three structural waits don't depend on how fast Lean compiles: every landing waits about 14 minutes for a run on `main` that verifies nothing new; every run ends with a self-test of four and a half to seven and a half minutes in the one job; and between gates the queue waits for someone to notice.

Parts, in stop order:

- **I7.1** Stage timing from the API.
- **I7.2** Checks as parallel jobs.
- **I7.3** The store published from the landing run, by tree.
- **I7.4** A script that moves the queue.
- **I7.5** The first round under these, reported.

You may edit `.github/workflows/`, `scripts/`, `doc/CHECKS.md`, `doc/integration/`. No other brief edits these, except `doc/TASK-I8.md`, which starts after this step.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

From the API and the repository on 21 December (figures in `doc/integration/PLAN.md`, section 3): thirty push runs on `main` with a mean of 14.4 minutes; the landed merge commit's tree equal to the merge of its parents on four landings; the step durations of the landing runs of 271, 272 and 254. I couldn't read the caches' sizes (the API path is closed to me): I7.3 measures the store's size before choosing a retention.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | The instrument | `scripts/merge-log.py` computes, from the API, for each landed change: opened; last push; each run's queue time, runner start and step durations; Codex's last state and when; approval (the first moment the frozen head had every check complete and no unresolved finding); selection; refresh; merge. And per wait, a cause from a fixed list (own CI, review, waiting for the front, waiting for `main`'s run, refresh run, a gate other than the build, idle after the last gate, held). The hand-kept tables stop; the script's output is appended per round. |
| K2 | Its figures | Per round: median and slowest for each stage; the length of the ready queue over time; landings per busy hour; runner minutes per landing; and N3's two figures (`doc/integration/PLAN.md`). The review's corrections apply: a time at the front can't exceed approval to landing; approval counts only on a frozen head. |
| K3 | Jobs | `build` compiles, runs what must see a fresh build, and saves the run's store. Then, in parallel, each restoring that store: the audit and coverage; the inventory and import rules; the self-test of the checks (split in two if it is still the longest); the small script checks. A required "all green" job depends on all of them. Each job's verdict is what the step's verdict is now. |
| K4 | What stays whole-tree | Every check still runs on every code change. Nothing is skipped because "nothing relevant changed". |
| K5 | The store by tree | The landing run uploads its pruned store as an artifact named by the hash of the tree it tested (`git rev-parse HEAD^{tree}` of the test merge), with a short retention. A run looks for an artifact for its base's tree before `main`'s cache. |
| K6 | Whose artifact | A run restores only an artifact whose producing run tested a head that is now an ancestor of `main`, checked through the API in the restoring run. The repository is public: an artifact from a run on a fork is never restored, whatever its name, and the producing run's repository is checked through the API beside its head. |
| K7 | The rule changed | A refresh no longer waits for `main`'s push run: when the artifact for the new base's tree exists, it starts at once. Where the artifact is missing (expired, failed upload), the old rule applies. `doc/CHECKS.md` and the decision recorded in `doc/integration/merge-log.md` are amended to say so, with the reason (tree identity) and this fallback. |
| K8 | `main`'s run | Stays, as a backstop that nothing waits for. It restores the artifact too, so it builds nothing after a landing. If it ever fails where the landing run passed on the same tree, that is an incident: the difference is a cache path or a flaky check, and it is investigated before the next landing. |
| K9 | Verdict equivalence | `scripts/test-lake-store.sh` gains the artifact path: a store restored from an artifact gives a cold build's verdict, for the cases it already has. A run that restored an artifact says so in its summary, with the artifact's run. |
| K10 | The script | `scripts/integrate.py`, run by the integrator in a loop: take the next ready change from an ordered list; record `main`; update the branch if behind; wait for that pair's required job; recheck both commits; merge with the head pinned; log; next. It stops and reports on a conflict, a red run, an unresolved Codex finding, or a changed head. It never merges two changes at once, and never edits a branch beyond merging `main` into it. |
| K11 | Codex in the script | The rule of `doc/CHECKS.md` rule 5, confirmed by Tim on 21 December: a conflict-free merge of `main` keeps the earlier review. A refresh with a resolved conflict or an edit asks for a new one (`@codex review`) and waits for it. |
| K12 | No token of its own | The script uses the integrator's credentials. No workflow merges or pushes with the repository's token (events from that token start no run, so a refresh it pushed would go untested). |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | The script's stage figures for round 3 against the hand table of `doc/integration/merge-log.md`: each difference listed and explained (the review found two). |
| T2 | A run that builds nothing: wall time before and after K3. |
| T3 | A landing followed at once by a refresh of the next change: it restores the artifact, builds only its own change's downstream modules, and doesn't wait for `main`'s run. Then `main`'s run for that landing: zero built. |
| T4 | An artifact from a run whose head didn't land (a closed pull request): not restored (K6). An artifact with the right name from a run whose head repository isn't this one (simulated in the script's self-test): not restored. |
| T5 | A failed upload: the fallback of K7, logged. |
| T6 | The script on a ready change behind `main`; on one with a conflict; on one whose head moves during its run; on a red run: lands the first and stops with a reason on the other three. |
| T7 | The self-tests of the checks pass in their own job with a cold store and with a restored one (the path that broke `main` on 20 December). |

## Acceptance criteria

1. No check that ran before is absent, and the required job is green only if all are.
2. One round's figures from K1, with the targets of N3 beside them.
3. `main`'s CI green throughout; any difference between a landing run and `main`'s run on one tree is reported as an incident.

## Out of scope

Batching and the merge queue (`doc/TASK-I8.md`). A remote store. Larger runners. Changing what any check decides.

## What to report back

`doc/reports/REPORT-I7.md`, and the entry `doc/trace/I7.md`: where the time went after the change, by cause; the store's size as an artifact and the retention chosen; what the script stopped on.
