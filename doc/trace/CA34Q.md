# Step CA34Q: derived places for a draw that depends on another (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34Q and its acceptance (PR 1439). Report `doc/reports/REPORT-CA34Q.md`. Starting commit `d6949955`, which has CA34A and CA34B. New files only, under `agda/clients/CA34Q/`, `agda/test/refused/CA34Q/` and `agda/ca34q/`, and the step's own lines in `agda/caf3/inventory/CA34Q.tsv`. The modules import `Kics`, `Link`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Compare the derived description with the dependent caller's mapping | `three-draws`, `as-by-hand`, `same-names` | their types; `bounds`, `no-numeral`; `NumeralBound` |
| An end-to-end result for the common domain | `derived`; `one-branch`, `x-settled`, `at-most-1` | their types; `SecondBranch` |
| A minimal pair of branches where the independent interface fails | `one-name`, `two-branches-fail` | `meant`, `either-bound`; `OtherBranch` |
