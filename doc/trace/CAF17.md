# Step CAF17: six study jobs, observed on GitHub (27 December)

Source: CAF17 in `doc/TASK-AGDA-CA30.md` ([PR 1202](https://github.com/trbarbour/cleap/pull/1202), landed by PR 1203); started on Tim's request of 27 December. Report `doc/reports/REPORT-CAF17.md`. Base `087b1f36` (PR 1199).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| PR 1152 on naturally completed jobs, from CAF16 and integration log 3.24 | `collect.sh`, `recorded/{runs,jobs,shards}.tsv`; `ends.py` imported unchanged | `runs`; report, section 5 for 3.24 |
| Matched by changed studies, cache and runner where visible | `shards.alike` (size), `Seen.changed`, `shards.even` (machine); no cache exists | `rules`; `recorded/compare.txt` |
| Queue, longest shard, whole verdict and machine time apart | `shards.compare` | `recorded/compare.txt`; `ends.path` refuses parts that don't add up |
| Retries and censored timeouts | `Job.copied`, `shards.first`, `cut`, `Time.high`, `kept` | `rules`; `recorded/runs.txt`: none occurred |
| Sample sizes, median and tail uncertainty | `shards.quantile`, `limits`, `difference` | `rules`: known limits for ten values, none for too few |
| A recombined group against its individual jobs | `shards.parted`, the file count in `read`, `shards.account` | `rules`; `recorded/groups.txt` |
| The data gap and a repeatable command | Report, sections 2 and 6 | `collect.sh` made the records |
| No dispatch and no workflow edit | GET requests only | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged.

Checked here: everything above, `mypy --strict agda/caf17/shards.py` with CAF16's folder on `MYPYPATH`, and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
