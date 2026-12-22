# Report: step I10 (refuse by default, one file for each contribution, the memo comparison in parallel)

22 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I10.md` · Trace `doc/trace/I10.md` · PR 295, landed as `6e77497`

## 1. Summary

- **I10.1:** both classification gaps are closed. A file under `Audit/` is policy until it is listed as data, and the memo gate's paths are the workflow's own trigger.
- **I10.2:** the log names the last gate that applied. Over the twelve landings of 21 December the script merged a median of 0.7 minutes after it, 1.1 at most, so nothing is left to gain there.
- **I10.3:** a new check and a new example are each a new file. A branch whose only conflicts are in generated files is refreshed by the script and keeps its review, when the script has checked both of Tim's conditions.
- **I10.4:** the memo comparison took a median of 53 minutes; it now takes 13 to 14 (section 5).
- **I10.5:** documentation-only landings cost nothing measurable (keep the store's key). Moving the check memos out of the audit's state would have helped one landing of 43 (drop it).
- **I10.6:** `candidate --land` refuses, and each selection logs whether a pair would have been admitted.

No check decides anything differently.

## 2. Tests

| Id | Result |
| --- | --- |
| T1 | `integrate.py --self-test`: `Audit/Library.lean`, `Audit/Inventory.lean`, an invented `Audit/New.lean` and `Cleap/Meta/AuditNew.lean` are policy; `InventoryExamples.lean`, a pin and a Markdown file are not. It prints the class of each tracked file (2 are data, 17 policy) |
| T2 | `integrate.py --self-test`: a refresh that brings in `Cleap/Meta/AuditChecks.lean` makes the comparison required; `Cleap/Meta/Inventory.lean` does not. A workflow with no such trigger raises |
| T3 | `scripts/checks.d/005-I10-runner.sh`: a file with no half, an unknown half, no library line, or a name the runner would skip fails, and so does an empty directory. Cases before and after: section 3 |
| T4 | Two scratch branches at `e9d6131`, each adding an example, merged on GitHub's terms: no conflict in the entries; the two generated lists conflict (section 3) |
| T5 | `#guard`s in `scripts/audit-full.lean`, run by `065-I10-memo-split.sh`: a root left out, a root in two parts, a missing part and a foreign name each fail the cover check; a wrong shared result in either order is found at every number of parts from 1 to 6. On the real roots, a directory with no part fails |
| T6 | The twelve landings of 21 December (section 4): the columns that section 3.7 of the merge log already had are equal |
| T7 | `integrate.py --self-test`, on a scratch repository with a stand-in for the tool: a regenerated refresh keeps the review; one hand-edited line in a generated file, one other file changed, a new file, and a file changed on one side and deleted on the other each ask for a new one |
| T8 | `integrate.py --self-test`: `candidate --land` exits 2, naming the decision, before any call to git or GitHub |

## 3. One file for each contribution (K4, K5, K6)

**Self-tests of the checks.** The one script became eighteen files, plus two new ones for this step. The lines before and after were compared with comments, blank lines and order left out: all 76 `fail` cases are the same, and only the frame differs (the selection of a half, the list of allowed files). The list of files that may set a test-only option was itself edited by each step that added one, so it is now one list for each step (`scripts/test-option-setters/`).

The runner prints each file's time. The halves turned out unequal in CI, 344 and 153 seconds, so the files of E11 and E13 moved to the second: 245 and 252 by the same figures. The three runs since took 294 and 259, 216 and 333, 233 and 323 seconds, so the machine now matters more than the division.

**The examples.** The 369 entries became `Audit/examples/<Module>.entry`, and the generated list has the same entries as before. Two executables need the list as Lean, `Audit/Main.lean` and `Audit/Coverage.lean`: they compile `mainEnvironment` in. So `Audit/InventoryExamples.lean` stays, generated.

- What this buys: an entry never conflicts, so a conflict between two changes that each add an example is only ever in generated files, which K6 repairs without a new review.
- What it does not buy: GitHub still reports such a branch as conflicting, because of the two generated lists. `AuditAllImports.lean` alone would cause that (K6 keeps it), so removing the other list from Lean would not have changed it.
- `lake exe inventory` no longer reads the compiled list, so it can't write from a stale one. The checks for that, and for doubled lines after a union, had no more purpose and are gone; a file's name can't occur twice.
- A branch from before this step that added a line to `InventoryExamples.lean` fails CI1, which names the module and the file to add.

**The refresh.** On the two branches of T4 the script merged, rewrote the two lists and classified the result as regenerated, in 52 seconds with the real tool. The check runs the tool of the merged tree itself, so it is not run for a branch of a fork. Where the tool can't run, the merge counts as a resolved conflict.

## 4. The log (K3)

`scripts/merge-log.py 279 282 281 283 285 284 286 280 287 288 291 289`. "Runner min" is now the landing head's alone.

| PR | opened | approved | selected | refresh | landed | approval to landing | last gate | last gate to landing | own CI and review | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 279 | 07:42 | 08:36 | 08:36 | - (none) | 08:37 | 1 | all green | 0.6 | 54 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 10 | 128 | 50760847868 (5 min) |
| 282 | 08:33 | 08:44 | 08:44 | 08:45 (clean) | 08:52 | 8 | all green | 1.1 | 11 | 0 | 0 | 1 | 0 | 0 | 6 | 0 | 1 | 0 | 11 | 11 | 50763008592 (6 min) |
| 281 | 08:21 | 08:51 | 08:52 | 08:53 (clean) | 09:02 | 11 | all green | 0.8 | 30 | 1 | 1 | 0 | 0 | 0 | 8 | 0 | 1 | 0 | 13 | 26 | 50764226912 (8 min) |
| 283 | 08:36 | 09:08 | 09:08 | 09:22 (clean) | 09:38 | 31 | all green | 0.9 | 32 | 0 | 0 | 14 | 0 | 0 | 16 | 0 | 1 | 0 | 21 | 71 | 50769039939 (16 min) |
| 285 | 08:55 | 09:27 | 09:38 | 09:41 (clean) | 09:48 | 21 | all green | 0.6 | 32 | 12 | 3 | 0 | 0 | 0 | 7 | 0 | 1 | 0 | 13 | 36 | 50772395035 (7 min) |
| 284 | 08:36 | 09:34 | 09:48 | 09:50 (conflict) | 10:45 | 71 | memo comparison | 0.8 | 58 | 14 | 0 | 0 | 2 | 0 | 13 | 41 | 1 | 0 | 19 | 57 | 50774068890 (13 min) |
| 286 | 08:56 | 10:17 | 10:45 | 11:00 (conflict) | 11:16 | 59 | all green | 0.5 | 81 | 28 | 0 | 0 | 16 | 0 | 15 | 0 | 1 | 0 | 21 | 59 | 50785882331 (15 min) |
| 280 | 08:07 | 11:23 | 11:23 | 11:17 (conflict) | 11:35 | 12 | all green | 0.3 | 196 | 0 | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 24 | 120 | 50788777050 (17 min) |
| 287 | 11:36 | 11:44 | 11:44 | - (none) | 11:44 | 0 | all green | 0.5 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 0 | 50792024362 (7 min) |
| 288 | 13:26 | 14:09 | 14:09 | 13:17 (conflict) | 14:10 | 1 | all green | 0.9 | 43 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 26 | 48 | 50815272053 (18 min) |
| 291 | 15:16 | 15:23 | 15:23 | - (none) | 15:23 | 1 | all green | 0.6 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 14 | 0 | 50831827027 (7 min) |
| 289 | 15:13 | 15:32 | 15:32 | 15:25 (clean) | 15:33 | 1 | all green | 0.9 | 19 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 13 | 28 | 50833815166 (6 min) |

Landings: 12. Approval to landing: median 9.5 min, slowest 71; within 45 minutes: 10 of 12 (targets N3: median 15, nine in ten within 45).
- last gate to landing: median 0.7 min, slowest 1.1; the last gate was all green 11 times, memo comparison 1 times
- runner minutes per landing (the jobs' durations): on the landing head, median 14; on superseded heads, median 42, slowest 128

The last gate was `all green` eleven times and the memo comparison once (284). This step's own landing, under the rules before it and alone, on 22 December (same columns):

| 295 | 03:38 | 04:29 | 04:29 | - (none) | 04:30 | 1 | memo comparison | 0.7 | 52 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 14 | 42 | 50970544515 (7 min) |

The table for the landings that follow goes in the merge log at the end of the round.

## 5. The memo comparison (K7)

**Profile.** Before, on one process (run 50833599418): the store and the build 0.4 minutes, both comparisons 51. The build is 10 minutes more when the change touches the audit itself. In parts:

- The shared walks over all 16,683 roots, in both orders, take about half a minute: 18 seconds for check 1 and 10 for check 2.
- The reference walks take the rest, about five sixths of it check 1's. Each root's walk is independent of the others.

So each part runs the shared walks whole, as before, and the reference walks of its own roots. The comparison of a root does not depend on the division.

**Runs on PR 295:**

| Form | Reference walks, each process | Whole gate |
| --- | --- | --- |
| Three machines, four processes on each (`e9d6131`) | 10 to 13 min | 15.5 min |
| Six machines, two processes on each (`31aaf63`; then `27ce309`, `452c9a4`) | 4 to 12 min (first run) | 14.0, 12.8, 13.3 min |

The slowest machine decides the time, and GitHub's machines differ. On the first run with six, three machines did their two parts in 4 to 6 minutes for each part and the other three took 9 to 12, for equal parts. Added up, the reference walks took about 130 minutes with four processes on a machine and 96 with two, against about 50 for one process alone. So sharing a machine costs time, and six machines gain less than half of what the count suggests. I kept six: both forms are within the target of 20 minutes, and the second leaves more room. Smaller parts, taken by whichever machine is free, would even it out; I did not build that.

## 6. Measurements (K8, K9)

**K8, documentation-only landings.** Three such landings fell in the period since step I7 (292, 293 and 294). `main`'s own run after each found no published store, as expected, and fell back to `main`'s newest cache. Each compiled no module, and its build step took 14, 19 and 24 seconds; the twelve runs of `main` that found a store took 12 to 25. That run then publishes a store for the new tree. No pull request's build missed a store in the period. **Recommendation: keep the key.** A tree that differs only in documentation costs nothing, because Lake's own hash already ignores it.

**K9, the check memos in `AuditState`.** The state holds four memos. The generators use two, check 3's axiom walk and the computational walk (`Capability`, `Lift`); checks 1 and 2 alone use the others. In a scratch copy the two moved to `Cleap.Meta.AuditChecks` in about 20 lines; everything built, and the audit's self-test passed.

| | Modules rebuilt | Local build (four processors, other work beside it) |
| --- | --- | --- |
| A change to the state in `Cleap.Meta.Audit`, as now | 402 of 618 | 29.7 min (85 min of processor time) |
| The same change in `Cleap.Meta.AuditChecks` | 131 of 618 | 14.7 min (34 min of processor time) |

What it would have changed is the landings that I9's analysis names:

- **188** added check 1's memo to the state. All its other hunks are in what is now `AuditChecks`, so it would have rebuilt the smaller set.
- **265 and 268** also changed the axiom walk that the generators run, so they would not have gained.
- **270 and 243** no longer touch the generators' part since I9, without this.

One landing of the 43 that I9 replayed. **Recommendation: drop it.** Revisit if checks 1 or 2 get a new memo.

## 7. Disagreements and choices

- K5 asks that an entry conflict with nothing. It does; the generated list compiled into two executables still conflicts, as K6 expects of generated files.
- `scripts/test-option-setters/` and the balance of the halves go beyond K4's letter and are small.
- `merge-log.py` now refuses a list that isn't in landing order: such a list failed an assertion.
- A logged pair (K10) is judged on the tree that holds both changes, built locally, since one change can add an import of what the other touches. That takes about 15 seconds for each other open change. PR 302 moved it to the queue's first wait, after four landings had each waited up to a minute for it.
