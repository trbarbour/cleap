# Step CAF15: a better schedule for the study jobs? (27 December)

Source: CAF15 in `doc/TASK-AGDA-CA28.md` ([PR 1037](https://github.com/trbarbour/cleap/pull/1037)), with its section "Acceptance"; started on Tim's request of 27 December. Report `doc/reports/REPORT-CAF15.md`. Base `6e98e1c3` (PR 1021).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| The landed discovery functions | CAF6's `assign.discover`, `assign.again`, `assign.in_order`, `replay.tree_at`, `replay.started` | `rules`: with two jobs `in_turn` is CAF6's model of the script |
| Round-robin against decreasing estimated duration with a penalty for large groups together | `sched.in_turn`, `sched.balanced` | `recorded/rules.txt`, `compare.txt` (four penalties) |
| Deterministic | Names decide between equals, the first of equal jobs gets a group, the draws have fixed seeds | `rules`: the listing's order doesn't matter |
| Landed measurements with provenance, synthetic fixtures labelled | CAF12's `whole.tsv`, CAF6's `cost.tsv` and `times.txt`; report, section 2 | `sched.landed` takes a figure only where the files are unchanged |
| Unseen groups have an explicit fallback, unknown memory stays unknown | `sched.whole`, `sched.guess`, `Unknown`, `Memory.unknown` | `rules` |
| One assignment per file | `sched.faults` | `rules`: 1,705 files each once, both dealings, three and five jobs; a missing job, a doubled and a foreign file are named |
| Insertions, a slow outlier, missing or cancelled runs | `sched.compare`, `sched.settle` | `recorded/compare.txt`, `rules.txt` |
| Runner seconds with setup, critical path, concurrent peaks, three and five jobs | `sched.outcome`, `sched.least` | `recorded/compare.txt` |
| No workflow, API call or live CI experiment | Nothing outside `agda/caf15/`, the report and this file | The change's list of files |

CAF14 hadn't landed at the base. Its times are no input; the report's section 3 tries the finished schedules on them.

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged.

Checked here: everything above, `MYPYPATH=agda/caf6 mypy --strict agda/caf15/sched.py`, and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
