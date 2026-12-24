# May an early build count when only documentation differs?

24 December 2026. A measurement, for Tim's decision. **Decided the same day: choice A of section 6.** The rule is now part of CB3 of [CHECKS](../CHECKS.md). Asked for by [the review through #430](../REVIEW-LEAN-THROUGH-430.md) §4 and kept open by [the review through #434](../REVIEW-LEAN-THROUGH-434.md). What follows was written before the decision, and says "today" of the rule before it.

## 1. The question

While one change is checked, the queue has the next one built early, on top of it. When its turn comes, its run takes the compiled modules of that early build, but only if the early build's tree is *the very tree* under test (CB3; Tim, 22 December). If a document lands in between, the trees differ and everything is compiled again. Should an early build also count when the two trees differ in documentation only?

This is about compiled modules, not verdicts. In either case every check runs on the actual head merged with the actual `main`.

## 2. Answer

**It would be sound and it would have saved 18 to 21 minutes in three days, all on three of the longest builds.** In the replay, 407 and 409 compiled nothing from their early builds, every output was the same as in their own full builds, and every check passed.

| Change | What differed | Its own build | Modules it compiled | Saved, by estimate |
| --- | --- | ---: | ---: | ---: |
| 411 (I22, part 1) | 1 document | 532 s | 273 | 6.4 to 7.5 min |
| 409 (A12) | 4 documents | 998 s | 694 | 7.4 to 8.5 min |
| 407 (G17, part 1) | 9 documents | 914 s | 612 | 4.3 to 5.4 min |

The estimate is the time from the early store being unpacked to the end of the run's own `Build` step, less a build on that store. For the first, 22 to 56 seconds after the early build's end; for the second, 66 to 96 seconds: the ranges seen where early builds were used (408, 417, 419, 421, 422). In the replay the second took 87 and 97.

411 is new here. The log (section 3.15) counted its early build as used. It was, by a run that review #414 then made obsolete; the run that landed compiled 273 modules again. The log is corrected.

## 3. All early builds so far

`scripts/early_docs.py compare` was applied to all 42 early builds since 22 December and to each later run of the change that they were made for.

| Outcome | Early builds |
| --- | --- |
| A run tested the very tree, and no later run differed in documentation only | 29 |
| A run tested a tree that differed in documentation only | 5: 318, 411, 409, 407, 419 |
| Only runs with other differences came after it: refused, as they must be | 4: 346, 363, 408, 430 |
| No run came after it | 4 |

- **318** compiled nothing in either case, and the rule would have cost it about a minute at most. **419** had a second early build after the documents had landed, so only four runner minutes would have been saved.
- **408** shows the price of caution. Its difference held files of an experiment under `scripts/` that no module of the library imports. The policy calls all of `scripts/` Lean, so the early build is refused. That is right for a rule that must not be clever.
- Two changes, 313 and 346, had an exact run and later one with other differences; those later runs are refused too.

## 4. The replay

[Run 51523059285](https://github.com/trbarbour/cleap/actions/runs/51523059285), from a workflow that existed on this branch only (commit 313dff5b) and is deleted. For each change: the very commit that was tested, an empty store, and in it only the early build that CB3 had turned away.

| | 409 | 407 |
| --- | ---: | ---: |
| Commit tested | 21b48141 | f10033ed |
| Early build | run 51481648359 | run 51490503358 |
| Modules compiled on the early store | 0 | 0 |
| Seconds for that build | 97 | 87 |
| Entries (inputs' hash, outputs' hashes) equal to those of its own full build | 982 of 982 | 985 of 985 |
| `lake build --no-build`, audit, coverage, inventory, import checks, the three groups of self-tests | passed | passed |
| Control: one source changed on the same store | 1 compiled | 1 compiled |

The equality says more than was asked. All 488 modules that 409's early build compiled, and all 566 of 407's, were compiled again by the change's own run on another machine, and came out with the same bytes.

## 5. Why it is sound, and what guards it

1. **Lake decides what is reused, by hash.** A module is fetched only if its source, its imports' outputs, its options and the toolchain hash the same (CB1). If a difference were wrongly called documentation, and it were an input, that module would be compiled again. No Lean file reads a document while it is compiled; the programs that read files (the audit, the inventory, the coverage) run afterwards, on the actual tree.
2. **The policy refuses anything that isn't documentation.** `refusal` reads the whole difference of the two trees, both sides of every move, deletions and modes, by the one routing policy (`scripts/change_routes.py`). Its self-test makes 21 differences in a real repository and has each refused in both directions, alone and among documents: sources edited, added, deleted, or moved into and out of `doc/`; the pin, the build file and the manifest; a workflow; the policy itself; Agda; unknown paths; programs and literate sources in `doc/`; a document that is executable, a link or another repository's commit. Seven differences in documents are accepted.
3. **A change that touches the policy or a workflow gets no use of it,** as it isn't trusted to route its own checks.
4. **CB3's other conditions stay:** a green push run of this repository's own workflow, the front change landed, the early build made for this very change. Both 407 and 409 met them.
5. **`main` compiles every landed module again** without any early build, and the queue stops if that is red.

What it gives up is that "the very tree" needs no judgement and "differs in documentation only" needs one. Points 1 and 5 hold if that judgement is wrong.

Not covered: this night's early builds had no red, late or unused one among them. Those cases were tried by hand on 22 December ([merge-log](merge-log.md) section 3.12), and a wider rule wouldn't touch how they are handled.

## 6. The choices

| | Gain | Cost |
| --- | --- | --- |
| **A. Let it count, by the rule above** (recommended) | 4 to 9 minutes when a document lands between a long build's early and own run: three landings of this night's five near the root | A small change to `store-artifact.py` and its self-test; a judgement by paths in a safeguard |
| B. Leave CB3 | Nothing to judge | Such a build is made twice. It happens most when reviews and changes land together |
| C. Hold documents while a change is tested | The same gain, with no new rule | Tim's reviews would wait up to 20 minutes or so, and they don't go through the queue |

Not proposed: landing a tested change without a new run after a document has landed. The review asks not to extend this measurement to that.

As built, the rule also refuses a change that touches the scripts that apply it, and prefers a finished early build to one still going, then the very tree to one with other documents. On GitHub's records of the three cases, `find-early` now finds the early builds of 409 and 407 that were turned away, and for 408 still the later one, of the very tree.

To repeat: `python3 scripts/early_docs.py --self-test`, and `compare EARLY TESTED --change MAIN` with the commits above. The stores expire two days after the runs.
