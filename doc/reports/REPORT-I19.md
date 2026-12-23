# Report: step I19 (lost subjects, the memo comparison beside the audit, slow proofs)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I19.md` · Trace `doc/trace/I19.md`

All figures are on Lean 4.36.0.

## 1. Summary

- **A module that drops out of the audit is now an error** (part 1, PR 361), with the path of imports that took it out. Four modules are meant to stand outside, each with its reason. Nothing else was lost on `main`.
- **The sampled comparison of the memos no longer waits for the audit** (part 2). It compares the same constants, name by name. After an edit of one test a full local build takes 110 seconds instead of 154.
- **`A7Tests` stays as it is** (part 3). The profile shows that its time isn't in proofs about the checker, as the brief supposed, and that a faster `A7Tests` wouldn't end the build noticeably sooner.

## 2. Lost subjects (I19.1)

The audit can't import what imports it. So its generated import list leaves out a test that imports the audit, and everything above that test. This happened to the tests of V19 to V22. `lake exe coverage` had nothing to say, since it compares generated names, and those files have none of their own that need a check.

`lake exe inventory` now takes every module of the inventory but the fixtures and the modules loaded on their own, and requires each to be in the import closure of what the audit job imports. `AuditEqual`, `E4Boundary`, `P15Inventory` and `V18Tests` are listed in `aboveAudit` with their reasons. The check reads headers only.

## 3. The comparison beside the audit (I19.2)

| | Before | After |
| --- | --- | --- |
| Roots, in order | 27,494 | the same list |
| Sampled for check 1, one in 50 | 550 | the same list |
| Sampled for check 2, one in 100 | 275 | the same list |
| All built after an edit of one test, 4 cores | 154 s | 110 s |

In CI nothing changes at the last check: the comparison is built in the audit job, which ends before the self-tests. It could go back to the build job, where it would now run beside the audit. That isn't done here; the stand-in and its tests would go with it (section 5).

## 4. `A7Tests` (I19.3)

**Where the time goes.** The file takes 56 to 60 seconds, against 85 to 92 on Lean 4.25.0. By command:

| What | Seconds |
| --- | --- |
| Two programs with four alternatives, or a match in a match | 4.0 each |
| Some twelve programs with three alternatives | 2.0 to 2.4 each |
| The other programs | 1 to 1.7 each |
| The rollback test, which lifts and proves several times | 1.8 |
| Every other command, the checker's proofs among them | below 0.7 each |

So nearly all of it is the evidence that the generator proves for each `@[logic]` program. In one such program no proof stands out: some ten inductions of 0.1 to 0.3 seconds each, for monotonicity, goodness, legality, typing, keys and the bound on alternatives. The dearest single kind of step, unfolding the lift in each case, is an eighth of the total. The trick of step I14 (a proof by cases that lets the definition compute) has nothing to act on here.

**What a faster file would bring (K5).** The build was replayed from the measured seconds of each module, with four at a time:

| Seconds of `A7Tests` | After an edit of `Lift` | After an edit of `Extract` | A cold build in CI |
| --- | --- | --- | --- |
| as measured | 467 | 470 | 645 |
| split in two files | 466 | 470 | 644 |
| 30 | 459 | 462 | 643 |
| 0 | 451 | 455 | 629 |

The model leaves out Lake's own time and the executables, so its totals are below the real ones; the differences are what counts. `A7Tests` ends half-way through, and other work fills its place. Nothing was changed, so there is nothing to compare for T4.

## 5. Proposals

- **P1.** Stop looking for single slow files. On four cores the build after an edit near the root is bound by the work in all, and by what must come at the very end: the audit, 74 to 81 seconds. The next gains are in the generator's evidence proofs, which every test pays for, or in dividing the audit.
- **P2.** Consider bringing the comparison back to the build job. It would take the place of an idle core beside the audit, and the late modules, the stand-in and their tests could go. That makes CI simpler; whether the landing gets later by it must be measured first.

## 6. Departures from the brief

- I19.3 changed no code, for the reasons in section 4. Its profile is by command and not by theorem: no theorem of the file takes long enough to show.
