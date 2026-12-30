# Step CAF22: eleven study jobs, whole processes and repeated imports (30 December)

Source: CAF22 in `doc/TASK-AGDA-CA35.md` ([PR 1507](https://github.com/trbarbour/cleap/pull/1507)); started on Tim's request of 30 December. Report `doc/reports/REPORT-CAF22.md`. Base `7e6261fa` (PR 1505).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Completed eleven-job runs since PR 1496 | `caf17/collect.sh`; `observed` reads them with the records of CAF17 to CAF21 | A run in two records is refused; the study jobs' files add up to the tree's in all runs; `recorded/runs.txt` |
| Longest shard, retries, runner minutes | `show_runs`, with the landed functions of CAF16 to CAF21 | `recorded/runs.txt` |
| CAF21's corrected replay at matched sizes | `Model`, `model`: true local times of all directories, on each run's own machines; `show_replay` | `rules`; `recorded/replay.txt` |
| Peak memory where observable | `lives.py` for 30 directories, all of the last round among them; CAF21's measurements for the others | A directory without a measurement is refused; nine directories were measured twice; `recorded/lives.txt` |
| Whole Agda processes around the named modules | `lives.py` beside the check of a private copy; `agda --profile=definitions` | `recorded/lives.txt`, `recorded/definitions.tsv` |
| A silent proof apart from time under the last printed import | The profile gives each definition's own time, `imports.txt` the lines with their times | `recorded/imports.txt` |
| Repeated imports of `CA30E.Controls` | `modules_of`: each module's own time and the directories that check it; `show_repeats` | `rules`; `recorded/repeats.txt` |
| An observation threshold | `show_replay` on larger studies | `recorded/replay.txt` |
| One measured proposal | `cut.py` on a private copy, then the whole job `studies6` before and after, twice and in both orders; `Pair` takes the machine out by the directories that import no moved proof | Every directory of the job was accepted all four times; `rules`; `recorded/proposal.txt` |
| No live dispatch or workflow change | Only `agda/caf22/`, the report and this file | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged. `agda/caf22/cut.py` writes Agda text only into the copy that it is given.

Checked here: everything above, 22 planted faults (`recorded/mutants.txt`), `mypy --strict` on the three scripts with the folders of CAF14 and CAF16 to CAF21 on `MYPYPATH`, and the trace.
