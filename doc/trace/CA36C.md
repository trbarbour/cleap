# Step CA36C: value questions on the chain (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36C and its acceptance (PR 1571). Report `doc/reports/REPORT-CA36C.md`. Starting commit `001d8780`. New files only, under `agda/clients/CA36C/`, `agda/test/refused/CA36C/` and `agda/ca36c/`, and the step's own lines in `agda/caf3/inventory/CA36C.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Decide whether one depth preset says an exclusion in all reachable branches | `decide`, `Expresses` | its type; `Count` |
| A draw that ends before the depth | `offered`, `too-deep` | `ends-before` |
| A proof for each success | `says-it`, `ask-right` | their types; `NoOutcome` |
| A separating branch for each failure | `Separates`, `not-both` | their types; `OneDepthForAll` |
| y isn't 1 with x at most 1, and a varying bound of z | `Controls` | `y-isn't-1`, `x-free`; `y≤1`, `ends-before`, `y-2-or-1` |
| A vacuous branch apart from a contradictory request | `verdict` | `no-3`, `empty-branch`, `in-the-way`; `EmptyIsNeedless` |
| Compared with the fixed-bound restriction | `one-bound` | its type; `not-before` |
