# Step CA35C: a chain of three dependent draws (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35C and its acceptance (PR 1507). Report `doc/reports/REPORT-CA35C.md`. Starting commit `7e6261fa`. New files only, under `agda/clients/CA35C/`, `agda/test/refused/CA35C/` and `agda/ca35c/`, and the step's own lines in `agda/caf3/inventory/CA35C.tsv`. The modules import `Kics`, `Link`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA34B's site description on a chain of three draws, the third bound depending on the second | `chain`, `chainᵗ`, `three-draws` | `bounds`, `regions`, `separated`; `Numeral` |
| Names derived from it | `names` | `one-question`, `found` |
| The depth interpretation at every supply, on a supported fragment | `expected`, `derived` | their types |
| A zero intermediate bound | `no-question` | `zero-stays`, `below-zero` |
| Two branches that share a depth | `z-isn't-y` | `shared`, `beside`; `OneBranch` |
| Refuse a question with a bound from the wrong branch | `answered`, `all-fit?` | `answered-right`, `meaning`; `wrong-bound`, `if-taken`; `WrongBranch` |
| Record form-specific proof still written by hand | report, section 2 | `Search.searched` in `Chain.agda` |
