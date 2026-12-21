# Report: step I7 (stage timing, checks side by side, the store published by tree, the queue script)

21 December 2026 · `doc/TASK-I7.md` · trace `doc/trace/I7.md` · PR 279 · review: Fable's addendum "21 December: I7 review" in `/mnt/project-files/integration/fable-ruling.md`

This report covers I7.1 to I7.4 as they land in PR 279, and the measures that PR 279's own runs give. The first
round under the new rules (I7.5 proper: where the time went after the change, T3, T5) is appended to
`doc/integration/merge-log.md` by `scripts/merge-log.py` once that round has landed.

## 1. What changed

| Part | Where | Decision |
| --- | --- | --- |
| I7.1 | `scripts/merge-log.py` | K1, K2 |
| I7.2 | `.github/workflows/ci.yml` (jobs `build`, `audit`, `imports`, `self-test` a and b, `scripts`, `all green`); `.github/actions/restore-build`; `scripts/test-checks.sh a|b` | K3, K4 |
| I7.3 | job `build` (publish, find, download, fallback); `scripts/store-artifact.py`; `scripts/test-lake-store.sh` | K5 to K9 |
| I7.4 | `scripts/integrate.py` | K10 to K12 |
| rules | `doc/CHECKS.md` (job layout, C2b, C4, CB1, CB2, CQ1, rule 5); `doc/integration/merge-log.md` §3.6, §4 | K7 |

No check that ran before is absent (acceptance 1): C1, C7, C6, CT2 run in `scripts`; C2 in `build`; C3 and CI2 in
`audit`; CI1, CO1, CS1 in `imports`; C4 in the two `self-test` jobs; `all green` is green only if every job
succeeded (a skipped or cancelled job counts as not green). Fable's review confirmed the ten checks.

## 2. Measures from PR 279's runs

**T2, a run that builds nothing.** Run [50754563177](https://github.com/trbarbour/cleap/actions/runs/50754563177)
(head ae5d15e; the tree differs from `main` only in scripts and docs): 6.0 minutes from start to `all green`
(build 42 s; then audit 1.6 min, imports 1.1 min, self-test a 4.5 min, self-test b 5.0 min, side by side). Before
K3 the same kind of run took 8 minutes in one job (PR 273's landing run 50694506793: build 30 s, coverage 54 s,
self-test 328 s, owner imports 26 s). Each check job's restore and replay took 21 to 31 s and compiled 0 modules.
The self-test halves took 244 and 274 s in CI (211 and 240 s locally); together more than the single self-test
of 328 s, so part of each half's time is per-job start-up and the runners' speed varies. Self-test b is now the
critical path; splitting it again would save at most a minute.

**Runner time.** The same run used about 13 runner-minutes (the jobs' durations summed), against about 8 for one
job: K3 trades runner minutes for wall time. The repository is public, so runner minutes are free.

**K5, the store's size.** The published artifact
(`lakestore-v3-Linux-X64-tree-545975aa….tar.zst`) is 392 MB; packing took 5 s and uploading 4 s. Retention chosen:
two days. A published store serves the refreshes after one landing; an expired one falls back to `main`'s cache.

**T4, live.** `scripts/store-artifact.py find` on PR 279's own tree, before it landed: refused, "its head
ae5d15e0ed has not landed". The fork case and the others are in the self-test (CQ1): ten refusals.

**T7.** The self-tests passed in their own jobs with a restored store (run above) and with a cold one: manual run
[50755604269](https://github.com/trbarbour/cleap/actions/runs/50755604269) with input `cold` on this branch built
724 modules and fetched none (build 11 minutes), then audit, imports, both self-test halves and `all green` passed
on the store that build published.

**T1.** Round 3 recomputed in `doc/integration/merge-log.md` §3.6; five differences from the hand table, each
explained. The review's two: PR 267's approval was taken on a refresh head, not the frozen head; PR 271 landed
before every check had completed, so it was never approved before landing. The new tiling assertion found a third
error, in the script itself: a wait counted twice for 271, fixed before the table was written.

**T6.** `scripts/integrate.py --self-test` (in CQ1): a change behind `main` lands after a refresh that waits for
the published store or `main`'s run; a conflict, a moved head, a red run and a Codex finding stop with a reason;
also `main`'s run failing (K8), the documentation fast path, `main` moving under a change. The live part (the
script on a real ready change) comes with the first round it moves.

## 3. Departures from the brief, and choices

- **K1's cause list** gains "conflict resolution" (the wait from selection to a refresh with a resolved conflict
  or an edit) and splits the refresh wait into "idle before the refresh" and "refresh run queued" (Fable: accept).
  Approval with no run on the frozen head falls back to the landing head, capped at the merge, with a note.
- **CB1's "save only on green"** now means: the store is written only by `build`, after its `--wfail` build
  passed; check jobs only read it (Fable: equivalent to the ruling of 20 December). A later run restores a
  published store only from a run that concluded success.
- **The artifact's name** carries no toolchain hash: the tree fixes `lean-toolchain`. The name lives in
  `store-artifact.py` alone; `ci.yml` asserts the runner is Linux-X64.
- **`integrate.py`** retakes a change when `main` moves under it (at most three times), rather than stopping
  (Fable, against my first version); refreshes through GitHub's update-branch with the head pinned; takes the
  frozen head as the last commit that is not a clean merge (Fable's D1, Codex P1); after merging, checks that the
  merge's first parent is the tested `main` (D2); stops first when `main`'s newest push run failed (D3, K8); keeps
  the documentation fast path (Codex P2).
- **Check jobs fail** if replaying the build compiles anything (Fable, item 5): such a job would not be looking at
  the build job's outputs.

## 4. For Tim (information, no decision needed)

- `main` has no branch protection, so `all green` is required by the procedure and the script, not by GitHub. A
  protection rule would need the documentation fast path handled (docs-only PRs get no CI run).
  *Update, 21 December:* Tim has since enabled branch protection on `main`: a pull request is required, and
  `all green` is the one required check (the branch need not be up to date; admins may bypass). The
  documentation fast path is not handled yet: a docs-only PR gets no `all green`, so it merges only by bypass.
- The per-landing wait for `main`'s run (about 14 minutes, `doc/integration/PLAN.md`) goes once a published store
  exists for the new base; the first landing after PR 279 is the first that can show it (T3).
