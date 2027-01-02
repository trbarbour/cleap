# Step CA38Q: picking the search behind two guards (1 January 2027)

Source: `doc/TASK-AGDA-CA38.md`, CA38Q and its acceptance (PR 1701). Report `doc/reports/REPORT-CA38Q.md`. Starting commit `423ed4cc`, with CA38A and CA38B. New files only, under `agda/clients/CA38Q/`, `agda/test/refused/CA38Q/` and `agda/ca38q/`, and the step's own lines in `agda/caf3/inventory/CA38Q.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Does the helper rule extend to two guards? | `ask` in `Picked`, with both frozen rules | `any-pick`; `ca38q/times.txt` |
| Earlier routes preserved | CA38B's caller | `earlier-kept`; `ca38q/recorded.txt` |
| A fresh workload | `ca38q/cases.py`, `PLAN.md` | pushed before the timing |
| Unsupported searches | two groups of requests | `always-refused`, `never`; `SupportedIsRefused` |
| Selection cost apart from saved work | the ways `w` and `g` | report, section 3 |
| Fuel, order and status | CA38B's promises | `picked-kept`, `complete-and-cut`; `CutIsComplete` |
