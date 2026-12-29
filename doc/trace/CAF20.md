# Step CAF20: eight study jobs, and why the longest got no shorter (29 December)

Source: CAF20 in `doc/TASK-AGDA-CA33.md` ([PR 1378](https://github.com/trbarbour/cleap/pull/1378)); started on Tim's request of 29 December. Report `doc/reports/REPORT-CAF20.md`. Base `5a3df3da` (PR 1375).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Completed runs with eight jobs after PR 1350, against CAF19 | `caf17/collect.sh` for the time after CAF19's records; `margin.records` reads all four together | A run in two records is refused; `recorded/runs.txt` |
| File counts, longest job, queue, downloads, retries, runner minutes, verdict | `share.MEASURES`, with the landed `shards` and `tail` functions | The study jobs' files add up to the tree's in all runs; `recorded/times.txt` |
| Why eight jobs show no more room (the coordinator's first question) | `caf20/lines.sh`, `share.works`, `show_why`: each directory's time, brought to one machine, and the script's dealing by CAF14's `split.deal` and `split.schedule` | Each run predicted from the others; runs with seven jobs predicted from those with eight; `recorded/why.txt` |
| The 1,700-second case apart from the new cohort | `share.CLOSE`, `show_runs` | `recorded/runs.txt` |
| Sample sizes and uncertainty | `shards.limits`, `shards.difference`, `tail.none_of`; the four extreme readings of the logs | `recorded/times.txt`, `recorded/why.txt` |
| A dealing that needs no kept file, and the coordinator's rule for eight or nine jobs (29 December) | `shifted`, `there_and_back`, `hashed`, `lightest` by files, bytes and `reached` bytes; `show_sturdy`, with rounds of 10 to 20 | `rules`; `recorded/sturdy.txt` |
| A next threshold | `share.Luck`, `show_deals`; report, section 1 | `rules`; `recorded/deals.txt` |
| One group: wall time against I44's active time | `share.active`, with the idle span of `doc/trace/I44.md`; `tail.bill` | `rules`; `recorded/group.txt` |
| No dispatch or workflow change | GET requests only | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged.

Checked here: everything above, `mypy --strict agda/caf20/share.py` with the folders of CAF14 and CAF16 to CAF19 on `MYPYPATH`, and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
