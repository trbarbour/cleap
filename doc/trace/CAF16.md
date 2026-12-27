# Step CAF16: five study jobs, measured on GitHub (27 December)

Source: CAF16 in `doc/TASK-AGDA-CA29.md` ([PR 1148](https://github.com/trbarbour/cleap/pull/1148)), with its section "Acceptance"; started on Tim's request of 27 December. Report `doc/reports/REPORT-CAF16.md`. Base `b19ded70` (PR 1143).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Landed workflow definitions and completed run metadata | `ends.NEEDS`, `recorded/{runs,jobs,sizes}.tsv` | `rules`: the needs are those of `ci.yml`; `wait`: GitHub lists each job within 2 s of the end of its needs |
| Revisions of like size | `ends.alike`, `ends.line`, `ends.twins`; sizes from the jobs' own last log line | `rules`; `recorded/compare.txt` |
| Gated jobs, queue delay, durations and the slowest required path apart | `ends.before`, `ends.wait`, `Job.seconds`, `ends.path` | `path` refuses parts that don't add up to the run |
| Sum of runner seconds, cancellations, setup | `ends.runner_seconds`, `ends.unfit`, `Share.setup` | `rules`; `recorded/runs.txt` |
| Missing times or allocation data stated | `Job.started`, `Job.ended` can be `None`; report, section 5 | `rules`: no time is made up |
| Fixtures with jobs out of order, a retry, an incomplete run | `ends.rules` | `recorded/rules.txt`, `mutants.txt` |
| CAF15's predicted gains against the observed variation | `ends.compare` | `recorded/compare.txt`; report, section 4 |
| Read-only collection; no workflow edit, dispatch or rerun | `gh api` GET requests, listed in the report | The change's list of files |

The replay of the queue (`ends.play`, `ends.dealt`) isn't asked for by the brief. It answers what CAF15's report left open: three or five jobs with the waiting included.

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged.

Checked here: everything above, `mypy --strict agda/caf16/ends.py`, and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
