# Report: step I23 (paths for messages only, and landings measured by work)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I23.md` · Trace `doc/trace/I23.md`

All figures are on Lean 4.36.0.

## 1. Summary

- **Both parts are done.** The build's last step takes 26 to 39 seconds less: on average 64 instead of 99, on one machine.
- **No verdict, profile or message changed.** The records of all 36,324 names and types that the audit judges are the same, byte for byte.
- **One new reason to refuse,** by your decision of 24 December: a proof that reaches a constant that nobody declared. Check 3 used to say nothing about it. It is a pull request of its own, and changes no verdict of today (section 5).
- **Landings.** `scripts/merge-log.py` now shows the seconds of work and the speed of the machine beside the clock. In the last round, the machines of the five landings that can be compared differed in speed by a factor of up to 1.55.
- **For you to decide:** nothing.

## 2. Check 3 computes a path only for a violation (I23.1)

For each name, the audit computes the set of axioms that it rests on, and the verdict and the profile are functions of that set. `pathTo` is asked only about an axiom that is going to be reported. The audit of the generated types (`Audit/Types.lean`) had the same loop and got the same change.

**The time,** with only `Cleap.Bridge.AuditAll` built again, alternating, on one machine with 4 cores and nothing else running:

| | First | Second | Third | Fourth | Mean |
| --- | --- | --- | --- | --- | --- |
| Before | 104.6 s | 102.0 s | 90.9 s | 97.8 s | 98.8 s |
| After | 65.2 s | 64.0 s | 65.1 s | 61.5 s | 63.9 s |
| Saved | 39.4 s | 38.0 s | 25.8 s | 36.3 s | 34.9 s |

The brief asks for four runs. These are eight, because an earlier trial of four, of the version with the fault of section 5, had given 87 and 62 s. The machine's speed isn't steady, so the saving is a range and not a figure to the second. It is more than the estimate of 20 seconds in every pair. Why it is more, I didn't measure.

**The tests.**

| Id | Result |
| --- | --- |
| T1 | `Cleap/Tests/AuditSelfTest/Grounds.lean` keeps the text of check 3 as it was. For ten names, as proofs and as definitions, in both orders, the messages and profiles are equal, 19 messages in each order. Among the ten are two paths to one axiom, an axiom behind a sealed body, one behind a private body, and two axioms |
| T2, a missing body | A theorem whose body isn't loaded is taken for an axiom of its own name. So it is outside the profile before anybody asks for a path, and `requireBodies` refuses the whole environment |
| T2, an undeclared constant | A proof that names one fails, itself and through another proof. Beside a forbidden axiom each has its own message, and only the axiom has a path |
| T3 | The profiles of 6,992 definitions, 26,717 proofs and 2,615 constants of generated types, before and after: the same file. A separate walk over the 33,709 recorded names met no undeclared constant. CM1 and the comparison of the memos run with the pull request |
| T4 | The table above |

**A theorem instead of a test.** Check 3 first compared the profile with a ceiling and then looked for axioms outside the allowed ones. `Profile.ofAxioms_le` proves that these are one condition, so only the second is left.

## 3. Landings measured by work (I23.2)

`scripts/build_work.py` reads from a build job's log how long each module took. The speed factor of two builds is the ratio of the seconds that their common modules took. It is given with their number, and there is none for fewer than 100.

**T5, the five pairs of `REPORT-I21.md` section 5,** from GitHub's logs. As there, only modules that had ended before the comparison of the memos started are counted (`--before Cleap.Bridge.AuditEqual`):

| Pair | Common modules | Seconds, first and second | Factor | In REPORT-I21 |
| --- | --- | --- | --- | --- |
| Cold | 965 | 2517, 3665 | 1.46 | 1.46 |
| Cold, repeated | 965 | 2816, 3423 | 1.22 | 1.22 |
| An edit near the root | 498 | 2540, 3006 | 1.18 | 1.18 |
| The same, repeated | 498 | 2493, 1841 | 0.74 | 0.74 |
| An edit of a test | 9 | 33, 28 | none | 0.89 |

There are three or four more common modules than in that report, because it kept a margin of five seconds before the comparison and the script keeps none. The factor 0.89 there rested on five modules. By Y5 it wouldn't be given today, and nothing was decided by it.

**The last round,** the landings of 23 December that compiled more than 100 modules, against 391, the largest:

| Landing | Start to the last required check | `Build` step | Modules | Seconds of work | Common | Factor | Work at the speed of 391's machine |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 385 | 731 s | 405 s | 232 | 1135 | 226 | 0.83 | 1369 |
| 389 | 964 s | 618 s | 481 | 1953 | 463 | 0.84 | 2312 |
| 388 | 964 s | 659 s | 474 | 2065 | 464 | 0.90 | 2297 |
| 395 | 828 s | 520 s | 132 | 1429 | 132 | 1.29 | 1105 |
| 391 | 1109 s | 761 s | 508 | 2413 | 508 | 1.00 | 2413 |

By its raw seconds 395 did more work than 385. At one speed it did less.

**Which figure decides** is printed under the table: the clock at the last required check, for whether people wait less, and the seconds of work, for whether a change is to blame. The table also has the wait before the build job and the time from its end to the last check, which other jobs take.

**What it can't show.** A landing whose own run found every module in a store says 0 modules. For 392 the work is in the table of early builds, since its early build was used. For 394 and 397 it was done in earlier runs of their branches, or there was none. A module's seconds also grow when others compete for the cores, so a factor measures the machine as it was loaded. GitHub deletes logs after a while, and then the row has only the clock.

## 4. Where this differs from the brief

- **Y3 landed apart from the rest.** It adds a reason to refuse, so it waited for your decision.
- **Y1 names `axiomsOf`.** Since Y3 the verdict uses `groundsOf`, a walk of the same kind with a memo of its own (section 5). `axiomsOf` answers "no axioms" for an undeclared name. To make it tell them apart would mean editing `Cleap/Meta/Audit.lean`, which the generators import.
- **The number of names.** The brief says 30,142, from an earlier profile. Now 33,709 names are recorded, and 2,615 constants of types.
- **A file of its own.** The reading of logs is in `scripts/build_work.py` and not in `merge-log.py`, so that a pair of jobs can be compared by itself.

## 5. An undeclared constant (Y3)

`axiomsOf` answers "no axioms" for a name that isn't declared. So a proof that named one, itself or through another proof, got no message from check 3 and the profile `none`. In an environment made by imports it doesn't happen, because Lean's kernel refuses such a proof. It needs an environment made by hand.

You decided on 24 December that the audit refuses it. `groundsOf` gives the axioms and the undeclared names that a constant reaches. Each such name is a fault, and the profile is `beyond`. The audit of the generated types does the same. `#audit_cycles` now compares the shared memo of this walk with fresh walks, and its axioms with those of `axiomsOf`. No verdict of the tree changes.

The times in section 2 are of the version without this fault. An earlier trial of the version with it, four runs, gave 87 s before and 62 s after.

## 6. Checks

The whole build with `--wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the text checks and the scripts' self-tests pass. `mypy --strict` accepts both scripts. The time in CI is in the pull request.
