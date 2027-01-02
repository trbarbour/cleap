# Step CAF8: the Agda audit as two jobs and a verdict (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CAF8 and its common acceptance; `doc/REVIEW-AGDA-AFTER-653.md`. Report `doc/reports/REPORT-CAF8.md`. Base `790d90c`.

## Predictions, written after one run with a clock on each module and before the timed rounds

1. The present audit takes 740 to 800 seconds. The longer job takes 480 to 530, the shorter 440 to 490, and the verdict under 5. **Right by the medians** for the first two (756, 504). In the first series the jobs were divided by the length of the files, and that was **wrong**: 579 and 381 seconds. With recorded times I predicted about 500 for each, and measured 492 and 503.
2. Both jobs together need 20 to 30% more processor time. **A little low**: 32%. After the change of the division I had predicted 33%.
3. A job needs no more memory than the audit. **Right by the medians**, but one run of a job reached 5.3 GB where one of the audit reached 4.3.
4. The result files are the same, byte for byte. **Right.**
5. On GitHub the split alone gains about 45 seconds, and with CAF7's runner about 150. The model says 57 and about 160. Whether it is so, only a run on GitHub can show.

## Requirements

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Two isolated root jobs and a final verdict, outside CI, on clean copies | `split.py job`, which works on `git archive` of the commit; `split.py verdict` | `trial.py faults`; no file outside the step's own is changed |
| One authoritative manifest of roots and roles, from tracked sources | `split.plan_of`, a function of the commit and the base. The verdict derives it itself and compares | The plan's faults |
| Each job builds all evidence of its closure afresh | The present collector, unchanged, once for each job | Its own rule on interfaces; "interfaces lie in the checkout" |
| Exact coverage, roles, pin, base and source identity | `split.believed`, `split.judge` | `recorded/faults.txt` |
| Both audit classes and all global checks | The present gate judges: `gate.check`, unchanged | `recorded/mutants.txt`: 36 of 36 the same |
| What one run sees because all roots are together | `split.joined`; until 26 December also `split.apart`, now the rule below | `recorded/roots.txt` |
| CAF7's worker interfaces kept out | The copy has only what git has, and the collector copies no `_build` | "interfaces lie in the checkout" |
| Missing and duplicated roots, changed inventory, mismatched revisions, forbidden import, stale evidence, worker failure, absent verdict | The same | `recorded/faults.txt`, `recorded/roots.txt` |
| Diagnostics and verdicts against the present gate | `trial.equal`: exit code, findings, reasons, and the result file byte for byte | 48 changed studies, and the whole study in each timed round |
| Three paired clean trials; longest job, wall time, total, duplicated dependencies, memory | `trial.py time` | `recorded/time.tsv` |
| The joint effect with CAF7, modelled apart, with its uncertainty | `model.py` | `recorded/hosted.tsv`, `recorded/model.txt` |
| No edit of the workflow or of the gate | | `git diff` |

No Agda module, no assumption and no audited root is added, so there is no inventory entry.

**The clean check at `790d90c`:** the audit passed three times in the timed rounds. The other seven parts passed on this step's own tree, and so did the inventory's gate against the base.

## The rule on primitives and builtins (26 December, a change of its own)

Tim approved it on 26 December, from section 8 of the report: an audited module, verified core or executable support, declares no primitive and binds no builtin.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Agda's account decides, not a search of the text | `agda/caf2/src/Reader.hs` prints what a module's own interface binds (`iBuiltin`): lines `binding`, each a `primitive` or a `builtin` | It compiles for each compiler of CAF2 |
| A finding, by the module's name, in either class and wherever it lies below a root | `breaches` in `agda/caf3/src/Collect.hs`, and in `agda/caf2/src/Roots.hs` for the older tool | Eight new cases of `agda/caf3/mutants.py`, two of them twins: also two primitives in a private inner module, a pragma over three lines, and the words in comments and a string; one new case of `agda/caf2/src/SelfTest.hs` |
| Agda's own modules may bind theirs | The rule is for the project's modules only | The whole study passes |

**Rejected: a search of the sources for `primitive` and `BUILTIN`.** It would need Agda's rules for comments and layout, which the gate doesn't have. **Rejected: a list of permitted primitives.** No module needs one. A list can come when one does, with a review.

**Only a module's own interface counts.** Agda keeps a module's bindings apart from those that it imports, so a client of `Agda.Builtin.Nat` binds nothing.

**`split.apart` is gone.** It refused a verdict when a module that binds a builtin was in one job alone. With the rule each job reports such a module. When its cases were put right (the report's section 4), it did refuse both.

`agda/caf3/mutants.py` applied CAF3's candidate patch to each copy. That has been on `main` since the activation, so the patch no longer applied and the tool couldn't start. It now takes the job from the checkout.

## The split in CI (26 December, a change of its own)

Tim approved it on 26 December, without CAF7's runner.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| The same verdict as the gate in one run | `gate.check` with another source of evidence; `agda/caf3/shares.py` | `trial.py mutants`, `trial.py roots`, `trial.py faults`; the whole study in the pull request's run |
| No root left out, whatever CI does | The verdict derives the shares itself and compares | `trial.py faults` |
| `all green` waits for every share and for the verdict | `AGDA_JOBS` in `scripts/change_routes.py` | Its self-test: each of the three failed, cancelled, skipped or missing |
| The jobs can't be weakened unseen | `audit_jobs` in `scripts/change_routes.py` | Its self-test: 14 changes of the workflow or of the list of shares |
| By hand nothing changes | Part `roots` of `agda/scripts/check.sh` still is the gate in one run | `agda/caf3/mutants.py` |
| The verdict speaks even if a share fails | `!cancelled()` in its condition; without evidence it still judges the inventory | `trial.py faults`; a run on GitHub |

**The verdict names the toolchain itself.** The first form only compared the two jobs with each other. The review of #753 noted that they could agree on a wrong one. The verdict's job has Nix for this, and doesn't run Agda.

**Rejected: a job that makes the plan.** The others would wait for it, and its file would be one more thing to believe. **Rejected: shares as parts of `check.sh`.** By hand one run is cheaper than two.

**New times for the balance, 30 December (CAF23).** `agda/caf3/cost.tsv` had the times of 573 modules at `790d90c`, and the study now has 2,091. A module without a time counts by its length, so the two shares came out uneven, and the first took up to 1,675 of the 1,800 seconds that CI allows. The file now has CAF22's times of 1,959 modules, measured at `7e6261fa`. Only the balance reads it. Every root is still in exactly one share, which the verdict checks.

**A third share, 31 December (CAF23).** With the new times, two shares have about 1,500 seconds of modules each, and the study grows by some 160 files a round. A third machine takes 24% off that by calculation. In one trial on one machine the three took 942, 1,001 and 1,022 seconds, where two took 1,403 to 1,542. `SHARES` is the one place that says how many there are, and `change_routes.py` holds CI's list to it. The rules of the verdict are the same: one result for each share, each about exactly its roots, with the pinned toolchain, and all agreeing on every module that two of them describe. `trial.py` now tries its faults on each further share too.

**A share that said nothing for 30 minutes.** In this change's first landing test the third share reached CI's limit, with nothing in its log after its start (job 163759639496, 31 December, 03:46 to 04:15 UTC). The same share of the same commit took 923 seconds when GitHub repeated it, and 1,014 here. So its work wasn't too long: that machine took about twice as long as others, or something stood still, such as a download. The log can't tell which. Since then `collect` prints each minute the processes that work most, with their processor time and memory. The evidence doesn't change by it.

**A fourth share, 2 January 2027 (after CAF25).** In the 34 runs since CAF24 the longest share took 1,246 seconds in the median and 1,531 at the most, of 1,800. All modules were timed again, but for 290 that only the fourth share checks. By those times three shares have 1,148 to 1,221 seconds of modules, and four have 908 to 969, a fifth less. `cost.tsv` stays as it is: newer times would take 1% off the longest of four. The rules of the verdict are the same. `trial.py faults` gives each further share a root of its own now, since the small study had too few: 49 of 49 as expected, and `trial.py roots` 15 of 15. The times of the change's own run are still to come.
