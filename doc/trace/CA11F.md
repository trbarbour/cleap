# Step CA11F: a bounded search that can pause (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, CA11F (PR 475). Report `doc/reports/REPORT-CA11F.md`. New files only, under `agda/clients/CA11F/`, `agda/test/refused/CA11F/` and `agda/ca11f/`. The runtime, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A finite machine with an explicit frontier, left first | `Machine.State`, `advance` | `Controls.turned` for the other order |
| The original fuel for each path; decisions and fuel in each item | `Machine.Item` | `refuelled`, `forgotten`, `leaked`; refused `RefuelledItem`, `LeakedDecisions` |
| An independent quota for transitions | `resume`, `slices` | `beyond`, `one-by-one` |
| Resuming doesn't rerun the root | `resume` takes a state only | `restarted` |
| A denotation: emitted answers, pending suffix, accumulated cut | `Meaning.⟦_⟧`, `rest` | `start-means` |
| One step preserves it | `advance-means`, `step-means` | Accepted in the core's mode |
| Two quotas compose | `resume-+`, `slices-resume` | The same |
| A drained state agrees with `Runtime.search`, order and status | `agrees`, `Work.finish-agrees` | Refused `PausedIsNotFinished`; `resume.py check` |
| A decreasing bound, or a draining argument | `Work.work-left`, `drains`, `drains-only`, `finish` | `again-work`; refused `OpenQuota` |
| An occurrence across a pause, on duplicates | `Labelled.carry`, `carry-reads`, `Occurrences`; `Linked` | `still-held`, `held-reads`, `next-is-another`; refused `OtherOccurrence` |
| Suspension apart from a cut | `Phase`, `Session.Report` | `never-exhausted`; refused `PauseIsNotCut`, `AbsentAtPause` |
| Tests: zero quota, between siblings, no successes, repeated decisions, the failure-only residual | `Controls` | By `refl`, and compiled |
| Many short slices against one run; retained frontier size | `agda/ca11f/resume.py measure` | `recorded/`; `Work.pending≤fuel`, `pending≤height`, `four-pending` |
| Common brief: roots, modes, exclusions | `agda/ca11f/roots.txt`, `recorded/roots.tsv` | `agda/caf2/run.sh roots`, exit 0 |
| Strict in executable support only (PR 481) | `CA11F.Program`, since step CA11J under `clients/` as the audit asks; `resume.py support` | `recorded/support.txt`; refused when `Machine` imports Strict or a support module |

## Decisions, and what was rejected

**The state keeps the answers, the last one first.** Appending at the end would make a run quadratic in its answers. With this order, and `onto` to read it, emitting an answer preserves the meaning by `refl`. Returning each slice's answers apart from the state was the alternative; `collect` gives that to a client that wants it.

**The meaning is given by `Runtime.search` itself** on each pending item. A meaning written for the machine would have to be related to the search afterwards.

**`work` is exact.** The number of nodes alone would drain a state, but couldn't say that a smaller quota doesn't.

**The labelled machine is a second one**, erased to the first by a theorem. One machine generic in its labels would carry them, or a unit value, at run time. Reading labels off the finished search with `sound` would need no second machine, but then the evidence would come from the run that the pause is to avoid.

**The entries are one list of pairs.** Preservation is then an equation between lists. Stating it for a list and a reader of its positions would need a transport at each step.

**The bound on the frontier is proved once** for any number that open choices decrease, and used for the fuel and for the height.

**The measured program isn't a client module**, because it imports `Agda.Builtin.Strict`. It is executable support, and the directory `clients/CA11F/` is all core.

## Left open

A paused run with a better store. More fuel for a paused run, which would have to keep the items dropped at a cut. Other orders.
