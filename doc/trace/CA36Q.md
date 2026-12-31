# Step CA36Q: a selected guard and its solver in one caller (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36Q and its acceptance (PR 1571). Report `doc/reports/REPORT-CA36Q.md`. Starting commit `36afec83`. New files only, under `agda/clients/CA36Q/`, `agda/test/refused/CA36Q/` and `agda/ca36q/`, and the step's own lines in `agda/caf3/inventory/CA36Q.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The selected guard with the private solver | `carried-out`, `ask` | `same-outcome`; `RestForgotten` |
| CA35Q's supported replies kept | `as-before` | its type; `by-names-only`, `first-guard`; `run.py check` |
| Newly supported requests | `select` of CA36A | `another-guard`, `copies`, `guarded-away`, `still-refused`; `RefusedIsEmpty` |
| Finite fuel compared with the selected ordinary route | `same-reply` | its type; `little-fuel`; `CutIsComplete`; `run.py check` |
| Do selection costs erase pruning savings? | report, section 4 | `ca36q/raw.csv`, `ca36q/times.txt` |
| An independent model | `ca36q/run.py` | `ca36q/recorded.txt` |
