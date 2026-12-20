# Task brief: step I6 (land the two held pull requests: the build cache, then V18)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` ("Decisions for this round", section 5 and section 6), `CLAUDE.md`, and `doc/DESIGN.md` D29, Q25

## Goal and scope

Pull requests 258 (the CI build cache, CB1) and 254 (step V18) are held. This step lands them, one at a time, by the procedure of `CLAUDE.md`.

**Order: 258 first, then 254.** The cache shortens every later refresh run, V18's included. Pull request 258 changes `.github/workflows/ci.yml`, `lakefile.toml` and two scripts: it is a code change, whatever any earlier description said, and takes the code path through the queue.

Parts, in stop order:

- **I6.1** Pull request 258: the seed removed; CI green on the recorded pair; merged.
- **I6.2** The cache on the real tree: one observation, recorded.
- **I6.3** Pull request 254: forwarding made local to a path.
- **I6.4** Pull request 254 on current `main`: the corpus comparison repeated; a new baseline; merged.
- **I6.5** The merge log's measures.

Work on the two existing branches. No other brief edits them.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On pull request 258's head `111cb800` (the review looked at `fe14d6e4`):

- The review's two pruner cases, run against `scripts/prune-lake-cache.py`. A store with mapping `in ↦ "a.olean"` and a live file naming `["in","b.olean"]`: refused, "the store's outputs for this input differ from the live file's", store unchanged. A live file naming `["in",null]`: refused, store unchanged. A consistent live file: one artifact dropped; a second run drops nothing. So the pruner repair the review asked for is in this head.
- `scripts/test-lake-store.sh`, run locally on Lean 4.25.0: "cold, fetched, warning, failing test, changed import, removed module, merged stores: verdicts agree; save-on-green hazard present". This is a four-module scratch package, not the CLeaP tree.
- By reading the workflow: when neither the pull request's own store nor `main`'s is found, a step restores an older `.lake` saved by `lean-action`.

On pull request 254's head `34bbd848`, by reading `Cleap/Meta/PairTarget.lean`: `forwards head` decides by the head alone, the application walk sets `fwd` for the last argument, and `receiverOf` then omits a whole-supply recursive call. Codex's open finding gives the counterexample: a real guard wrapped round a second call inside an ordinary constructor branch.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| C1 | The seed | Removed. The `lakestore-v1` namespace starts cold: one slow run, and no argument about what an older cache contained. (The scratch test itself shows that a store kept after a failed build lets a warning pass; a seed is trusted only with a green build behind every ancestor, and that isn't recorded for the old `.lake` caches.) |
| C2 | Whole-tree checks | Still run on every code change. A cache hit replaces compilation, never a check. |
| C3 | One observation on the real tree | After 258 merges: `main` built once cold (a manual run with the restore steps skipped) and once from its store. Recorded in the merge log: restored keys, modules rebuilt, wall time, and that the audit, inventory and coverage verdicts are identical. A difference stops the queue. |
| C4 | Pruner | As in the head: plan before delete, each kept mapping compared with the live file, single scope enforced, refusal leaves the store untouched, a valid prune is idempotent. Add the review's remaining cases to the self-test if absent: a missing output, conflicting duplicate entries for one input, and whichever empty-output shapes Lake 4.25 permits. |
| C5 | 254: forwarding | A permission to treat a recursive call on the whole supply as a continuation of the current invocation is local to one syntactic path: the enclosing administrative alternative, with the original scrutinee and the forwarded arguments unchanged. One criterion for guard, choice and registered narrowing. No list of head names decides it. |
| C6 | 254: authority | The production checks stay authoritative, before and after the repair. The validator reports. |
| C7 | 254: refresh | Brought up to date over G8, E11 and the rest of `main`; the corpus comparison is run again, including open projection choices, lambda numbering, the renamed addition and the owner-generated auxiliaries; only then is a new baseline pinned (per module). Bodies with no record are counted apart from validation failures. |
| C8 | Codex | After each refresh that changes a file or resolves a conflict: `@codex review`, and its state on the new head with no unresolved finding. |
| C9 | The log | Per pull request: time from approval to landing, time at the front of the queue, refreshes, CI minutes that produced no merge, and incidents of a broken `main`; withdrawn pull requests listed apart; the cache policy each run used. The summary attributes nothing to the cache or to the serial rule alone, since both changed in one period. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | C4's added pruner cases. |
| T2 | The workflow with no store to restore: a cold build, and no `.lake` restored from elsewhere (C1). |
| T3 | C3's two runs. |
| T4 | For C5, each must be refused by the validator: Codex's example (a guard round a second call in an ordinary constructor branch); the same under a nested binding; a sibling call; a changed forwarded argument. The real administrative branch is still accepted. The same four for choice and for registered narrowing. |
| T5 | V18's own regressions (`mutTwo`, `mutConst`, a digit alias, a swapped receiver) after the refresh. |
| T6 | After both merges: `main`'s CI green. |

## Acceptance criteria

1. Both pull requests merged, each with CI green on the recorded pair and Codex with no unresolved finding on the merged head.
2. No other open branch was refreshed for these merges.
3. No production verdict changed by 254.

## Out of scope

A hosted merge queue. Splitting audit modules for speed (measure the critical path first). Records for unnamed function values (step V19).

## What to report back

`doc/reports/REPORT-I6.md`, and the entry `doc/trace/I6.md`: C3's figures; what the refreshed comparison found that the first didn't; C9's table for this round.
