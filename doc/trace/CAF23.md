# Step CAF23: the next limit of the Agda check in CI (30 December)

Source: CAF23 in `doc/TASK-AGDA-CA36.md` ([PR 1571](https://github.com/trbarbour/cleap/pull/1571)); started on Tim's request of 30 December. Report `doc/reports/REPORT-CAF23.md`. Base `001d8780` (PR 1569).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Recent successful and failed durations of study and roots jobs, file counts | `show_runs`, with the landed functions of CAF16 to CAF22 | A run in two records is refused; the study jobs' files add up to the tree's; `recorded/runs.txt` |
| CA19F's added imports since PR 1563 | `show_growth`, from the imports in git before and after | `recorded/growth.txt` |
| Flag a job of 1,600 s or 3,400 files | `reached` | `rules`; `recorded/runs.txt` |
| Three variants in disposable trees | `patch.py` on copies of the base: unchanged, two proofs moved, seven moved | Every place is there exactly once, or nothing is written: `rules` |
| Pairs in both orders on the affected job and the roots, with the noise | `recorded/roots.tsv`, `recorded/study.tsv`; `show_measured` | `rules`: a failed run or a copy that ran once is refused; `recorded/measured.txt` |
| Replay apart from observation | `show_divide` and `show_jobs` calculate, `show_measured` only reads clocks | Each output says which it is |
| Inventories, root lists, traces, refused programs | The landed gate and check on the copies | `recorded/checks.txt` |
| A deliberately false moved proof | One number changed in `CA31D.All` of a copy | `recorded/checks.txt`: both the study's check and the audit refuse it |
| A minimal patch plan with ownership and the way back | Report, section 6; `show_room` simulates runs that meet on GitHub's 40 machines | `rules`; the coordinator agreed to its three steps, each a PR of its own: 1599, 1623 and the 14 study jobs |
| No live workflow or historical source edits | Only `agda/caf23/`, the report and this file | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the gate, the pin and CI are unchanged. `patch.py` writes only into the copy that it is given.
