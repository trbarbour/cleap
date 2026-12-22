# Task brief: step I11 (integration: readiness, order, and work off the critical path)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I10-V21-A6-G11-M5-P20-E14.md` (section 1), `doc/integration/PLAN.md` (section 8), and `doc/DESIGN.md` D29

**Near the root:** nothing. Scripts, workflows and documentation, and the place where one leaf module is built. **It lands first and alone.**

## Goal and scope

In the last round changes became ready faster than one queue lands them. This step makes the clock right, orders the queue by age, takes two pieces of work off the path that a landing waits for, and measures whether the next change could be built while the front one is being checked.

Parts, in stop order:

- **I11.1** Readiness as a recorded event.
- **I11.2** The oldest ready change first.
- **I11.3** The sampled memo comparison moved out of the build.
- **I11.4** The self-tests of the checks in three groups.
- **I11.5** The overlap measured, with nothing using it.

You may edit `scripts/`, `.github/workflows/`, `lakefile.toml`, `doc/CHECKS.md`, `doc/integration/`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on 22 December, from GitHub's API and the logs of the eight refreshed landings (297, 296, 298, 300, 304, 299, 302, 303):

- **Three groups.** The division that the review gives, replayed on the per-file times of all eight runs: 1,154 seconds less in total for the longest group, the review's figure exactly; no file is left out. The longest single file took 74 to 143 seconds, so more than three groups would gain little.
- **The end of the build.** In the six runs that compiled anything, `Cleap.Bridge.AuditEqual` finished last, 30 to 55 seconds after the module before it (`E4Boundary`), with nothing beside it. The `audit` job ends two to six minutes before the self-tests do.
- **Order.** The seven changes of the burst replayed with each one's observed service time and the corrected readiness times (`doc/integration/merge-log.md` section 3.8). Counting the three other landings, as they happened:

| Queue | Longest wait | Median | Within 45 min |
| --- | ---: | ---: | ---: |
| As it was | 105 | 23 | 8 of 10 |
| Oldest ready first | 60 | 34.5 | 7 of 10 |
| Oldest first, two minutes less for the self-tests | 52 | 26.5 | 8 of 10 |
| Oldest first, the next change built while the front one is checked | 42 | 17 | 10 of 10 |
| All three | 40 | 15 | 10 of 10 |

  So order bounds the longest wait and doesn't meet the target; shorter self-tests help a little; the overlap is what clears a burst. The replay takes service times as fixed whatever the order, and assumes one minute to publish a store and one to fetch it. It is a model, not a forecast.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | Readiness | An event, written once by the integrator's script to the change's record: the head, the head that was reviewed, the review's receipt, the required runs, and why the review carries over if it does. It is carried through a clean or a regenerated refresh, and made anew after an edit or a conflict resolved by hand. `integrate.py` and `merge-log.py` read the same event. A time that had to be reconstructed is marked. |
| K2 | The log | Time before readiness and time after it are apart. "Waiting for `main`'s run" is counted only when the integrator waited for it. Beside the two figures of N3: the longest wait and the number of overtakes. Runs of superseded heads that a review needed are apart from runs that nothing used. |
| K3 | Order | The oldest ready change first, by K1. One change may be passed over once, for a change that others depend on, with the reason logged. A blocked change keeps its age, and the log names what blocks it and when that ends. The script takes the ready set and orders it; a list given by hand is still accepted, and each departure from age is logged as an overtake. |
| K4 | The sampled comparison | `Cleap.Bridge.AuditEqual` is built by the `audit` job and not by the `build` job. The same samples, both root orders, the same budgets, and `all green` still depends on it. The local default build keeps it. The inventory still lists it, and the job fails if it wasn't built. |
| K5 | Three groups | The header of each file in `scripts/checks.d/` states its group, `a`, `b` or `c`; the runner's rules stay (a file with no group, an unknown group, an empty group fail). First assignment: the review's. The names of all cases before and after are compared. Kept only if the measured time of the longest group falls by more than a minute in the median of five runs. |
| K6 | The overlap, in shadow | When the front change's `build` job has passed and another change is ready, a run is started by hand of the script on a disposable branch: the front head merged into `main`, then the next change merged into that. It runs the build only. **Its store is not read by anything, and its result decides nothing.** The selected branches aren't touched. |
| K7 | What the shadow records | Whether the front change landed exactly as predicted (the tree the next refresh tests equals the shadow's tree); when the shadow's build ended against that refresh's start; the modules that refresh built and the time it took; the shadow's runner minutes. After ten or more, the saving that would have been had. |
| K8 | If it is to be used | A decision of Tim's (`doc/integration/PLAN.md` section 8), asked with K7's figures. The proposal: a refresh may restore a store whose tree is the very tree it tests, from a run of this repository. Every check would still run on the actual base; what is reused is compiled modules under Lake's own hashes (CB1), never a verdict. |
| K9 | Superseded runs | A run on a head that has been replaced is cancelled only when no review and no required check refers to it. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | K1 on the last round: 296, 298, 299 and 300 get the corrected times of section 3.8, from the record's rules, with no hand table. |
| T2 | K3: a younger change first without a reason is an overtake; two overtakes of one change stop the queue; a clean refresh doesn't reset the age. |
| T3 | K4: with `AuditEqual` made to fail, `all green` is red; with it left out of the job, red. |
| T4 | K5: the cases before and after are the same. |
| T5 | K6: a shadow run's artifact is refused by every reader, by name and by the admission rule of CB2. |

## Acceptance criteria

1. Every check that ran before runs, with the same verdict.
2. A round's log under K1 and K2.
3. K7's table, or the number of cases there were.

## Out of scope

Using the shadow's store. Testing two changes as one candidate (parked). A verdict carried from one tree to another.

## What to report back

`doc/reports/REPORT-I11.md`, and the entry `doc/trace/I11.md`: the median and the longest wait with their causes; K5 and K4 as measured; K7's figures with a recommendation.
