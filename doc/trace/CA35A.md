# Step CA35A: first answers for a dependent draw, through a client that settles (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35A and its acceptance (PR 1507). Report `doc/reports/REPORT-CA35A.md`. Starting commit `7e6261fa`. New files only, under `agda/clients/CA35A/`, `agda/test/refused/CA35A/` and `agda/ca35a/`, and the step's own lines in `agda/caf3/inventory/CA35A.tsv`. The modules import `Kics`, `Link`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA34Q's derived decisions in a settled client that accepts prior decisions | `settled`: CA31B's `settle-tried` with `derived-names` | its type |
| Agreement with CA34A's residual loops at every supply: order, repetitions, status | `settled-right`, `same-reply`; `through` for any faithful client, `hunting-right` | their types; `OtherSupply` |
| Quick unknown, final cut and exhaustion | `quick-rows`, `quick-right`, `told-is-settled` | `unknown-ended`, `unknown-cut`, `told-cut`, `told-ended`; `UnknownIsCut` |
| Which generated route was used | `the-route`, `its-draws`, `route-taken` | their types; `taken` |
| Depth zero at x = 1 and 2, target 4 against 7, z bounded by zero | `both-gone`, `neighbour` | computed by Agda; `OneValue` |
| Settling visits a skipped subtree | `all-skipped`, `some-skipped` | computed by Agda |
| No preset operation on the installed Client | none is defined; the report says which landed clients take decisions | the imports |
