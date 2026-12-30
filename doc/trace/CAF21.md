# Step CAF21: nine study jobs observed, and their memory (29 December)

Source: CAF21 in `doc/TASK-AGDA-CA34.md` ([PR 1439](https://github.com/trbarbour/cleap/pull/1439)); started on Tim's request of 29 December. Report `doc/reports/REPORT-CAF21.md`. Base `792233c3` (PR 1437).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Completed nine-job runs since PR 1380 | `caf17/collect.sh` for the time after CAF20's records; `margin.records` reads all five together | A run in two records is refused; the study jobs' files add up to the tree's in all runs; `recorded/runs.txt` |
| File count, critical shard, queue, verdict time | `show_runs`, `show_times`, with the landed functions of CAF16 to CAF20 | `recorded/runs.txt`, `recorded/times.txt`; the longest study jobs of the five landings are those of integration log 3.28 |
| Reconcile with CAF20 | `SAID`, `nearest`, `show_why`: its replay beside the runs, and its times of the directories beside the jobs | `rules`; `recorded/why.txt` |
| Aggregate runner minutes | `show_minutes`, by `ends.runner_seconds` | Each run is counted once; `recorded/minutes.txt` |
| Machine speed apart from the allocation | `apart`: the longest job with one cause away at a time | `rules`; `recorded/why.txt` |
| Memory evidence, and what is missing | `watch.py` beside the check's own nine parts; `watched`, `any_order`, `show_memory` | `rules`; a directory without a measurement is refused; compared with CAF12's modules; `recorded/memory.txt` |
| The gap to both triggers | `gaps`; `show_later` for the 15 runs that ended while this was written | `rules`; `recorded/runs.txt`, `recorded/later.txt` |
| A replay if a trigger is reached | Not due. `show_room` gives the present dealing on larger studies | `recorded/room.txt` |
| No dispatch or workflow change | GET requests only | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged.

Checked here: everything above, `mypy --strict` on `agda/caf21/observe.py` and `watch.py` with the folders of CAF14 and CAF16 to CAF20 on `MYPYPATH`, and the trace. The nine study parts of `agda/scripts/check.sh` ran here at the base for the memory; the other parts are left to CI, since this step changes nothing that they read.
