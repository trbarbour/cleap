# Report: step I11 (readiness, order, and work off the critical path)

22 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I11.md` · Trace `doc/trace/I11.md` · PR 308

## 1. Summary

- **I11.1:** when a change becomes ready is an event, written once in one comment on its pull request. `integrate.py` and `merge-log.py` read the same one. On the last round the rule gives the hand-corrected times.
- **I11.2:** `integrate.py --ready` lands the oldest ready change first. Each overtake is written in the record of the change it passed; the second one of the same change stops the queue.
- **I11.3:** `Cleap.Bridge.AuditEqual` is built by the `audit` job. It takes 76 seconds there, beside the self-tests, and no longer ends the build.
- **I11.4:** the self-tests in three groups. The review's division gained 57 seconds in the median of four runs, short of the minute asked; a division made from six runs gains 94, so that one is in.
- **I11.5:** the shadow build is written and refused by every reader. In the round that followed, each of four predictions was exact, and three builds would have saved 13 minutes in all (section 5).

No check is dropped, and none decides anything differently.

## 2. Readiness and the log (K1, K2)

**The rule.** A change is ready from the first moment when some commit that carries the reviewed change had every required check green, Codex's state was clean, and it was no draft. "Carries" means the last commit that changed something (a commit of its own, an edited merge, a conflict resolved by hand) or a clean or regenerated refresh on top of it. So a hand conversion starts a new age, and a refresh doesn't.

**T1.** With no hand table, `merge-log.py` on the round of 22 December gives (minutes from ready to landed; section 3.8 of the merge log in brackets): 297 10 (11), 296 20 (20), 298 40 (40), 299 105 (105), 300 36 (37), 304 26 (26), 302 55 (55), 303 10 (10), 295 and 301 1 (1). The differences of a minute are the rounding of clock times there. Five overtakes, four of them of 299 (by 296, 298, 300 and 304). 296 to 300 are also in the scripts' self-test, from the receipts and check times of that day.

**What GitHub can't give back.** These readings are reconstructed, and the log marks them `(r)`: Codex edits one summary comment in place, so an old review's time is lost when it is updated, and whether the queue waited for `main`'s run was not written down. From this step on both are recorded when they happen.

**Runs on replaced heads.** Of the 412 runner minutes on superseded heads in that round, 93 were on heads that no review and no check refers to; the others a review needed.

**The record is not trusted with a merge.** It gives the age. The checks and the review are read again at each selection and before each merge. Only a comment by the repository's owner counts as a record, since anyone may comment on a public repository.

## 3. The sampled comparison (K4, T3)

`scripts/ci-targets.py` gives the `build` job every default target except the late module. The `audit` job then runs the ordinary `lake build`, which must compile that module and nothing else, and `lake build --no-build`, which fails unless every default target is up to date.

| Run | Fault | `audit` | `all green` |
| --- | --- | --- | --- |
| 51020121919 | none | green: `Built Cleap.Bridge.AuditEqual` | green |
| 51019714315 | the comparison's expected text altered | red: `#guard_msgs` does not match, `AuditEqual` | red |
| 51019797174 | the step that builds it left out | red: `--no-build` exits 3, naming `AuditEqual` | red |
| 51020847909 | as the second, with the self-tests working | red | red |
| 51020884071 | as the third, with the self-tests working | red | red |

In runs 51019714315 and 51019797174 the self-tests were red too, for a fault of this step's own (the stand-in below was compiled outside the package's root); hence the last two, where the `audit` job is the only red one.

**A consequence the brief didn't foresee.** `lake exe audit` and `lake exe coverage` load every module of the inventory, `AuditEqual` included, so the self-tests, which run beside the audit job, need its compiled file. They get a stand-in: a module of that name with its imports and nothing else, compiled in about ten seconds and refused where the real one exists. What the self-tests test is on fixtures, and they store nothing. The audit job itself loads the real module.

The gain is the 65 to 116 seconds of this module at the end of a build that compiles something, less what it used to overlap: the brief's 30 to 55 seconds a landing. A change that compiles nothing gains nothing, and its audit job is a minute longer, still shorter than the self-tests.

## 4. Three groups (K5, T4)

Per-file times of six runs: the two after the last rebalancing of the halves (302 and 303) and four of PR 308. For each, the sum of the longest group's files, in seconds:

| Division | 302 | 303 | 308 (1) | 308 (2) | 308 (3) | 308 (4) | Median fall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Two halves | 206 | 367 | 288 | 240 | 243 | 298 | |
| Three, the review's | 133 | 227 | 244 | 177 | 177 | 246 | 64 |
| Three, as landed | 132 | 227 | 190 | 171 | 153 | 184 | 94 |

The review's division was made from 303 alone, where `060` and `070` were short beside `050`; in most runs those two together are the longest. The one that landed is the best of all divisions over the six runs, so its figure flatters it a little. The first run made with it (51022293447) gives 160 seconds against 244, a fall of 84; its three jobs took 210, 205 and 196 seconds in all. A file's own time varies by a factor of two between machines (`070`: 64 to 129 seconds), more than any division can even out.

What it costs: one more machine for each run, about half a minute of start and restore; the runner minutes of the tests themselves are the same.

The files listed before and after are the same 21 (`test-checks.sh --list`, names compared), and each file's text is unchanged but for its first line, and `005-I10-runner.sh`, which tests that line.

## 5. The overlap (K6, K7)

**In place.** With `--shadow`, when the front change's `build` has passed and another change is ready, `integrate.py` pushes the front head merged into `main` and the next change merged into that to `shadow/<front>-<next>-<id>`; `shadow.yml` builds it from the stores of the two changes' own runs, as a refresh would, and publishes the result as `shadowstore-...`. **T5:** no reader asks for that name (the self-test looks through the workflows and scripts), CB2's rule refuses a run of that workflow even if its head had landed, and the workflow writes no cache.

**What the past says.** The prediction itself needs no run to test. Over the last sixty landings, 35 were refreshed straight onto the previous code landing. For 26 the predicted tree equals the tree that the refresh tested. The other nine conflicted with the front change, which the script sees before it starts anything. There was no case of a prediction that merged and was wrong.

**K7's table,** from the round that this step opened (`doc/integration/merge-log.md` section 3.9):

| change | front | tree as predicted | shadow ended | refresh | jobs the refresh built | its build, min | shadow runner min | would have saved, min |
|---|---|---|---|---|---|---|---|---|
| 309 | 310 | yes | 10:31 | 10:30 | 32 | 4.8 | 5 | 3.6 |
| 311 | 309 | yes | 10:45 | 10:42 | 58 | 9.0 | 8 | 5.6 |
| 312 | 311 | yes | 10:58 | 10:57 | 51 | 5.5 | 5 | 4.1 |
| 313 | 312 | yes | - | 11:10 | 125 | 6.8 | 9 | 0.0 |

Shadow runs: 4; the tree was as predicted 4 times; 13.3 minutes in all would have been saved.

The fourth case, A7 (313) on G12 (312), has no end time in the table because the shadow build failed, at 11:17:32. The refresh's own build failed at 11:17:43 on the same test, which pinned a refusal that A7 removes. Used as proposed, that shadow would have saved nothing, since a failed build publishes no store.

**Recommendation on K8: yes, as proposed.** The brief asks for ten cases, and there are four. But the count bears on the size of the saving and not on its safety: the store is taken only if its tree is the very tree under test, which is compared each time. The checks that run apart from compiling still run in full; the kernel's check of the proofs and the compile-time tests are part of compiling, so for a restored module they are the early build's. The saving is 4 to 6 minutes of a refresh run of 10 to 14, for 5 to 9 runner minutes, which cost nothing on a public repository.

**The shadow branches are not deleted.** `drop_shadows` tries, but the integrator's access to GitHub refuses to delete a branch (HTTP 403). They are harmless; someone with full access has to remove them.

## 6. Choices made here

- **Where the record lives:** one comment on the pull request, edited in place. It is on the change itself, survives a lost machine, starts no run, and needs no commit to `main`.
- **A draft isn't ready.** The brief doesn't say; GitHub refuses to merge one.
- **The shadow starts by the push,** not by a manual dispatch: the branch's own commit then holds the workflow, and the two runs whose stores it may read are named in the commit's message.
- **`--ready` lands only the changes it is given,** but counts every open ready change when it looks for overtakes. So a change under a hold can't land by itself, and leaving one out isn't silent.
- **Superseded runs (K9):** `integrate.py cancel-superseded PR`, by hand. Nothing cancels automatically.

- **Codex's summary comment.** On PR 308 its field `has_any_findings` stayed true after two clean reviews of the last commit, with every thread resolved; on earlier changes it went back to false. The queue took it for a finding and stopped. Such a state is now no verdict at all: the review is clean only by an explicit receipt that names the commit.

## 7. For Tim

K8: may a refresh restore the store of a shadow build whose tree is the tree it tests? Recommended: yes (section 5). **Tim, 22 December: yes, with two safeguards** (CB3 of `doc/CHECKS.md`): the tree is read from GitHub's record of the commit, and `main`'s run compiles the landed modules again, apart from any early build or pull request. Tried on the four builds of section 5, the rule takes the three that passed, refuses the red one, and refuses each of them to another change. The run on `main` becomes as long as a build (5 to 13 minutes in this round), beside the queue.
