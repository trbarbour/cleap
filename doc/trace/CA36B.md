# Step CA36B: a private solver for the guard (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36B and its acceptance (PR 1571). Report `doc/reports/REPORT-CA36B.md`. Starting commit `001d8780`. New files only, under `agda/clients/CA36B/`, `agda/test/refused/CA36B/` and `agda/ca36b/`, and the step's own lines in `agda/caf3/inventory/CA36B.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Evidence for skipping exactly when the exclusion is forced | `forced` | `forced-right`, `forced-wrong`; `NotYetForced`, `OnlyX` |
| The result is that of the guarded ordinary search, with order and cut | `ask-guard`, `finished` | `guard-right`, `rows-right`; `little-fuel`, `unsettled`; `WalkedIsAll` |
| Fallback when undecided | `walkD`, `walkE` | their types; `not-at-the-root` |
| Target 4, and a branch where x is unknown | `budget-0`, `budget-1`, `budget-20`, `x-open`, `at-the-root` | Agda computes them |
| Touched nodes, fallback rate and time at several budgets | `Counts`, `CA36B.Program` | `guard-work`; `agda/ca36b/run.py`, `recorded.txt`, `raw.csv`, `times.txt` |
| `CA19F.Program` is left alone | `the-point` | `same-tree` |
