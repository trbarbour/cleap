# Step CAF18: the slow tail of six study jobs (28 December)

Source: CAF18 in `doc/TASK-AGDA-CA31.md` ([PR 1259](https://github.com/trbarbour/cleap/pull/1259)); started on Tim's request of 28 December. Report `doc/reports/REPORT-CAF18.md`. Base `c0e7d49f` (PR 1257).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Refresh CAF17 from completed runs only | `caf17/collect.sh` for the time after its records; `tail.both` | `both` refuses a run in both records; `recorded/runs.tsv`: all completed |
| Study files by CAF17's method | `shards.study_of`, in `shards.read` | The study jobs' files add up to the tested tree's in all 34 new runs |
| 36 comparable runs, or the count and the gap | `tail.widest`, `narrowest` | `rules`; `recorded/runs.txt`: 19, so 17 are missing |
| Tail uncertainty and headroom | `shards.limits` for the 36 nearest runs; `tail.bounds`, `pool`, `in_time` | `rules`; `recorded/tail.txt`, with a check of the estimate against the runs |
| Queue, critical job, verdict and machine time apart | `shards.waited`, `held`, `ended`, `machine`; `tail.critical` | `rules`; `recorded/tail.txt` |
| One group of log section 3.25, member runs and group run once | `tail.bill`, `recorded/members.tsv` | `rules`: a run in two places is refused; `recorded/group.txt` |
| Retries, cancellations and timeouts | `tail.show_runs` | `recorded/runs.txt`: none |
| No dispatch and no workflow edit | GET requests only | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged.

Checked here: everything above, `mypy --strict agda/caf18/tail.py` with the folders of CAF16 and CAF17 on `MYPYPATH`, and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
