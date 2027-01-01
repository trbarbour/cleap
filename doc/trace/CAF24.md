# Step CAF24: the Agda check in CI with 14 study jobs and three shares (1 January)

Source: CAF24 in `doc/TASK-AGDA-CA37.md` ([PR 1637](https://github.com/trbarbour/cleap/pull/1637)); started on Tim's request of 31 December. Report `doc/reports/REPORT-CAF24.md`. Base `d9903a84` (PR 1632).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Actual runs with three shares and fourteen study jobs from PR 1632 on | `caf17/collect.sh`; `watch.py read` and `records` | The study jobs' files add up to the tree's in all runs; `recorded/runs.txt` |
| Queue delay, setup, slowest job, machine time and reruns apart | `line`, with the landed functions of CAF16 and CAF17 | `rules`; `recorded/runs.txt` |
| Against CAF23's replay | `show_replay`, on the machines that each run had; `show_ahead` with these runs' errors | `recorded/replay.txt`, `recorded/ahead.txt`: calculated and observed trees side by side |
| Overlapping runs apart | `beside`, `most_at_once`, `running`, with the jobs of all workflows in `others.tsv` | `rules`; `recorded/runs.txt` |
| 3,600 files or a job of 1,600 s | `reached` | `rules`; seven runs are over the mark, no job is |
| The sample and its uncertainty | Limits of the median and of the share over 1,600 s; report, sections 2 and 7 | `recorded/runs.txt` |
| Missing, duplicate and stale evidence of the shares | `caf8/trial.py faults` on the small study, `trial.py evidence` on the real one | `recorded/small.txt`, `recorded/evidence.txt` |
| I48's oversized diagnostic | `trial.py message`, with and without I48's line, and in the audit | `recorded/message.txt` |
| One measured response, if needed | None for time: keep the numbers, look again at 3,900 files. A line each minute in the quiet jobs is proposed | Report, sections 1, 4 and 6 |
| No live CI edits | Only `agda/caf24/`, the report and this file | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the gate, the pin and CI are unchanged. The trials write only into temporary copies.
