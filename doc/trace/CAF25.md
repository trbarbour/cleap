# Step CAF25: a line each minute from the quiet parts of the Agda check (1 January 2027)

Source: CAF25 in `doc/TASK-AGDA-CA38.md` ([PR 1701](https://github.com/trbarbour/cleap/pull/1701)); started on Tim's request of 1 January. Report `doc/reports/REPORT-CAF25.md`. Base `ee6f58ca` (PR 1699).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Actual jobs against CAF24's forecast, 3,900 files or 1,600 s | `actual.py runs`, `actual.py against`, with CAF24's own functions | `recorded/runs.txt`, `recorded/against.txt`; the study jobs' files add up to the tree's |
| Waiting for a machine apart from running | `waited`, apart from each job's time | the same |
| Progress of `routes`, `clients` and `generator` each minute, in copies | `tell.sh`; `trial.py patch` | `trial.py real`: `recorded/real.txt` |
| The last completed work and the active stage | Modules finished, the last one and its age; each program with its copy, its file and its processor time | `faults`: counted on, asleep and busy told apart |
| Success, refusal, a silent long child, a child's failure, oversized diagnostics: the same output and exit status | `alike`, for the landed script and the changed one side by side | `recorded/faults.txt`, first 20 lines |
| Cancellation | `run` with `stop`: four signals, to the script alone and to all of it | `recorded/faults.txt` |
| No timer survives | `left`, `later` and `late` of each run; the parent check and the closed pipe in `tell` | `recorded/faults.txt`; a control that doesn't miss its script |
| No timer masks a failed check | Five ways in which the reporter itself fails, each with a good and a bad study | `recorded/faults.txt`; a control that masks a failure is seen |
| The cost | `cost.sh` | `recorded/cost.txt` |
| One minimal recommendation, and the way back | Report, section 1 | `git apply --check` of `trial.py patch` |
| No live workflow edits or automatic retries | Only `agda/caf25/`, the report and this file | The change's list of files |

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the gate, the pin and CI are unchanged. The trials write only into temporary copies.
