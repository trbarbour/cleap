# Step CAF14: three or five study jobs, compared offline (27 December)

Source: CAF14 in `doc/TASK-AGDA-CA27.md` ([PR 1016](https://github.com/trbarbour/cleap/pull/1016)), with its section "Acceptance"; started on Tim's request of 27 December. Report `doc/reports/REPORT-CAF14.md`. Base `d4b040b4` (PR 1005).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| The landed assignment, reproduced from the checked-in routing logic | `split.routing` takes the script's own lines at the base, `split.script_deals` runs them | `recorded/landed.txt`: against the model, and against the groups of GitHub's 24 jobs |
| Three and five groups, with directories added, removed and one heavy one | `split.compare` | `recorded/compare.txt`: each place and each directory |
| Every eligible file exactly once; duplicates and omissions rejected | `split.coverage` | `recorded/landed.txt`; five faults in `recorded/rules.txt` |
| One process at a time apart from several at once | `split.Memory`: `alone`, `together`, `any_order` | `recorded/rules.txt` |
| Identified historical measurements, synthetic cases labelled | `recorded/jobs.tsv`, `groups.tsv`, `checked.tsv` with run and commit; `agda/caf12/recorded/whole.tsv` | `split.samples` and `split.peaks` take a figure only where the files are those of the base |
| Missing and cancelled samples are unknown | `split.Unknown`, and the result of each job | `recorded/rules.txt`: a cancelled job, a group without a figure |
| Slowest job, aggregate work, reassigned files, sensitivity to memory | `split.compare` | `recorded/compare.txt` |
| Deterministic fixtures | `split.rules` | `recorded/mutants.txt`: eleven faults, all noticed |
| No CI dispatch, retry or workflow edit | Nothing outside `agda/caf14/`, the report and this file | The change's list of files |

The figures of CAF13 and the run of PR 1006 are no input, since neither had landed. The report compares the model with that run afterwards.

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged.

Checked here: everything above, mypy strict and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
