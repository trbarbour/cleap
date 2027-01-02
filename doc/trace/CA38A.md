# Step CA38A: does the helper rule travel? (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38A and its acceptance (PR 1701). Report `doc/reports/REPORT-CA38A.md`. Starting commit `ee6f58ca`. New files only, under `agda/clients/CA38A/`, `agda/test/refused/CA38A/` and `agda/ca38a/`, and the step's own lines in `agda/caf3/inventory/CA38A.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA37Q's rule frozen | `chosen` of CA37Q, used as landed | `at-the-edge` |
| Generators and seeds before the timing | `ca38a/cases.py`, `ca38a/PLAN.md` | commit `57a3ccbb`; report, section 3 |
| z = 15, 16, 17, dense, forced, large, contradictions, unsupported, little fuel, budgets | the groups of `cases.py` | `ca38a/recorded.txt`; report, section 4 |
| Ordinary, target only, full and the rule with one demand | `run.py measure` | report, sections 1 and 5 |
| At most one cheap rule that sees the target, on separate data | `open-pairs`, `aimed` | `counted`, `by-target`; `run.py fit`; `TargetIgnored` |
| Total, tail, worst loss, timeouts, selection alone | `run.py table` | `ca38a/times.txt` |
| The selected route's reply | `ask-aimed` | `same-as-before`, `aimed-kept`; `replies`; `run.py check`; `CutIsComplete` |
| Budgets of the solver | `any-budget` | its type; `replies`; `run.py check` |
| The strategy explicit | `aimed`, `ask-by` of CA37Q | `by-target` |
