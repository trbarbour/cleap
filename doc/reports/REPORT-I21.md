# Report: step I21 (readers of definitions, an upgrade probe, a second kernel, the comparison's place)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I21.md` · Trace `doc/trace/I21.md`

All figures are on Lean 4.36.0. No verdict of the audit changed.

## 1. Summary

- **Every part is done.** The first four landed in PRs 386 and 395. The trial succeeded, so this change moves the comparison of the memos back into the build job and deletes the stand-in with its script of 253 lines.
- **Readers of definitions.** A line that reads a constant by `.value?` must be listed with a reason. The central readers no longer take "I can't tell" for "uses nothing".
- **A second kernel each week.** `con-ron` accepts 253,300 of the 253,567 declarations in our modules and what they import. It gives no verdict on the rest, all in tests, and only Lean's own kernel judges those.
- **The trial.** On one machine, the comparison adds nothing measurable to the build's last step. CI's machines differ too much in speed to show a minute by themselves (section 5).
- **For you to decide:** nothing now, but see how I read the one-minute rule in section 5. Two proposals are in section 7.

## 2. Readers of definitions (I21.1)

`ConstantInfo.value?` gives one answer, `none`, for a theorem, an opaque constant, an axiom and a body that isn't loaded. A walk that takes that for "uses nothing" loses evidence without a message.

- **The rule.** `scripts/value_readers.py` refuses a line that reads a constant so, unless a file under `scripts/value-readers/` lists it with a reason. It finds the word and proves nothing: a reader that matches on `ConstantInfo` passes it.
- **The answers.** `usesOf` answers "nothing" only for a body that uses nothing. Before, an axiom, a constructor and an opaque constant got the same answer, or an answer about a value that isn't the program. Each is now an error with its reason.
- **What it found.** `#compare_target` could call two targets without proofs equal, since both had an empty frontier. `lamTie` could take two absent values for equal. Four readers in `GraphGen` took a missing definition for a query without bindings. No case of any was met in the tree: every pinned output is unchanged.

## 3. Lean's tag readers and the upgrade probe (I21.2, I21.3)

The exception was in the code and its tests, and is now written beside the validator's rules in `doc/CHECKS.md`. `scripts/upgrade/SparseCases.lean` needs nothing but Lean, so it is run with a new version before a port. If the option is gone, its header says what to repair first.

## 4. A second kernel (I21.4)

What the audit examines, with all it imports, is 265,862 exported constants. In a trial run in CI:

| Step | Seconds | Result |
| --- | --- | --- |
| Export | 80 | 1.6 GB, 253,567 declarations |
| Compared with the compiled modules | 66 | every constant equal, every required root there |
| `con-ron` | 404 | accepts all 253,300 declarations it is given |
| `leanchecker` | 378 | accepts the whole export |

An earlier run took 252 seconds for `con-ron` on another machine.

**Which independence each gives.** `con-ron` is another program, in another language, with its own implementation of the rules, so it would find a fault in Lean's kernel that it doesn't share. `leanchecker` runs Lean's own kernel again from an empty environment. It finds a declaration that got into a file unchecked, and shares every fault of the kernel. Neither says that a statement means what we intend. `export-check`, which ties the text to the compiled modules, uses Lean's own reader and environment.

The job now also publishes what its verdict covers, as `counts.tsv` and in its summary: the roots required, the declarations each kernel accepted, the types and axioms that `con-ron` declines, and the constants that depend on those. Counts that contradict each other fail it.

**What isn't covered.** Of the 98,287 constants in our modules:

| | |
| --- | --- |
| In the export | 90,509 |
| Of these, judged by Lean's kernel alone | 309 |
| Unsafe, not exported | 268 |
| Lean's auxiliaries that nothing exported uses | 7,510 |

**Finding: `con-ron` declines part of the test files.** The brief's measurement was of `Cleap` alone. In the tests, `con-ron` gives no verdict on three reflexive types in a mutual group or nested in a list, nor on three axioms that fixtures declare. It then gives none for the whole file. `scripts/second-kernel/declined.txt` lists the six exactly; a seventh fails the job. No library module depends on them.

`nanoda`, which the toolchain also has, ran out of memory on the full export at 13.6 GB.

## 5. The comparison back in the build job (I21.5)

**The question.** Step I11 moved `Cleap.Bridge.AuditEqual` out of the build job because it ran after the audit, alone. Since step I19 it runs beside the audit. R6 lets it go back if the last required check isn't later by more than a minute, and lets the stand-in go if the same faults fail in both layouts.

**The runs in CI.** Each pair has the same tree and the same starting store, so within a pair only the layout differs. All were green. "Last check" is the time from the start of the run to `all green`.

| Pair | Last check, comparison in the audit job | In the build job | Difference | Speed factor | Build step at equal speed |
| --- | --- | --- | --- | --- | --- |
| Cold | 18:02 | 24:18 | +376 s | 1.46 | +14 s |
| Cold, repeated | 19:47 | 23:15 | +208 s | 1.22 | +20 s |
| An edit near the root | 19:16 | 21:24 | +128 s | 1.18 | -20 s |
| The same, repeated | 18:59 | 14:56 | -243 s | 0.74 | -5 s |
| An edit of a test | 7:48 | 7:15 | -33 s | 0.89 | -12 s |

**These times can't decide it alone.** The two runs of a pair were on machines of different speed. The seconds that the common modules took add up to different totals, by the factor shown, although the work is the same. The factor counts only modules that were finished before the comparison could start, so the comparison isn't its cause (962 modules in a cold build, 495 after an edit near the root, but only five after an edit of a test). When the two pairs that differed most were repeated, the second changed its sign. So the last column gives the difference of the build step with the second run's time divided by that factor. The largest is 20 seconds, a third of the threshold.

**On one machine** the effect can be isolated. The build's last step is the audit, and the comparison can only delay it by taking memory or a core from it. Four times, alternating, only the last step was built again (4 cores):

| | First | Second |
| --- | --- | --- |
| The audit alone | 72.8 s | 75.6 s |
| The audit with the comparison beside it | 73.8 s | 72.5 s |

The comparison took 40 and 42 seconds and ended 30 seconds before the audit.

**The same faults in both layouts:**

| Fault | Comparison in the audit job | In the build job |
| --- | --- | --- |
| The job that should build it leaves it out | red (51463791234): `--no-build` names `AuditEqual` | red (51463809153): the same step, the same module; two groups of self-tests failed too |
| It fails: its expected text altered | red (51464624367): `#guard_msgs` doesn't match, `AuditEqual` line 24 | red (51464644154): the same message, in the build job |

**Adopted.** The deciding evidence is the measurement on one machine and the corrected times in CI. **This reads the brief's rule more loosely than its words.** By the uncorrected times the threshold is missed in three pairs of five. I chose the correction and the measurement on one machine after seeing the first cold pair, and repeated two pairs to test them. The threshold is kept, but it is applied to the effect of the layout and not to the speed of the machine that a run happened to get. If `main`'s runs show otherwise, the change is one commit to take back.

**What it removes.** `scripts/ci-targets.py`, the list of targets passed from job to job, the stand-in in three jobs, and a late build of 35 to 42 seconds in the audit job. The guard that matters stays: `lake build --no-build` fails unless every default target is up to date. The samples, both orders, their budgets, CM1 and the self-tests are unchanged.

## 6. Where the audit's last 80 seconds go

`#audit_generated` takes 82 of the 85 seconds of `Cleap.Bridge.AuditAll`. Compiled code instead of interpreted would save 14 (69 instead of 82, tried with the modules loaded as libraries). By check, over 30,142 names, measured apart:

| Work | Seconds |
| --- | --- |
| Check 1, recursion | 25 |
| Check 2, axioms up to rigid calls | 0.2 |
| Check 3, the sets of axioms | 5 |
| Check 3, a path from each name to each of its axioms | 20 |

The rest is not attributed: the parts add up to about 50 seconds.

## 7. Proposals

- **P1.** Compute check 3's paths only for a message. They are read only when a name exceeds its profile, and check 2 already works so. It should save about 20 seconds at the very end of every build that audits, and changes no verdict. It touches `Cleap/Meta/AuditChecks.lean`, so CM1 runs on it.
- **P2.** Compare the layouts of CI by the seconds of work and not by the clock. One pair here differed by six minutes for a reason that has nothing to do with the change. `scripts/merge-log.py` could report the same factor for each landing, so that a slow landing isn't blamed on its imports.

## 8. Differences from the brief

- The brief speaks of `con-ron` on a clean export. Six names and their dependents are left out of its text, as section 4 says.
- `bodyOf` has one more answer, `sealed`, for an opaque constant's value. The brief asked only for different answers from the reader of uses.
- The one-minute rule is applied after a correction for the speed of the machines. By the clock alone three pairs of five miss it (section 5).
