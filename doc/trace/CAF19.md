# Step CAF19: seven study jobs, and the room that is left (28 December)

Source: CAF19 in `doc/TASK-AGDA-CA32.md` ([PR 1315](https://github.com/trbarbour/cleap/pull/1315)); started on Tim's request of 28 December. Report `doc/reports/REPORT-CAF19.md`. Base `be9e3a71` (PR 1312).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Completed runs with seven jobs since PR 1262, by CAF18's method | `caf17/collect.sh` for the time after CAF18's records; `margin.records`, `pools` | `rules`: with one number of jobs, `pools` gives CAF18's; a run in two records is refused |
| Slowest shard, machine wait, verdict and runner minutes apart | `margin.MEASURES`, with the landed `shards` and `tail` functions | `recorded/times.txt` |
| The margin against actual file counts | `shards.study_of` on the tested tree; `margin.show_room` | The study jobs' files add up to the tree's in all 45 runs; `recorded/room.txt`: CAF18's estimate against the runs since |
| Matched samples | `shards.alike`, `tail.widest` | `recorded/times.txt`: 7 against 15; `recorded/runs.txt`: 20 of 36 |
| Retries, censoring and tail uncertainty | `margin.show_runs`; `shards.limits`; draws of whole runs in `show_room` | `rules`; `recorded/runs.txt`: none started again or stopped |
| One group of log section 3.26 without double counting | `tail.bill`, `recorded/members.tsv` | `tail.py rules`; `recorded/group.txt` |
| The next observation | Report, section 1: 3,000 files, corrected there the same day (`doc/trace/CAF6.md`, eight study jobs) | `recorded/room.txt` |
| No dispatch, timeout or workflow change | GET requests only | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged.

Checked here: everything above, `mypy --strict agda/caf19/margin.py` with the folders of CAF16 to CAF18 on `MYPYPATH`, and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
