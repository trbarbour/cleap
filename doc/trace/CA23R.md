# Step CA23R: going on from a product, whatever is known of its trees (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23R, and its acceptance (PR 813). Report `doc/reports/REPORT-CA23R.md`. Starting commit `1a3e0bd6`, the first `main` with CA22J, K and N. New files only, under `agda/clients/CA23R/`, `agda/test/refused/CA23R/` and `agda/ca23r/`, and the step's own lines in `agda/caf3/inventory/CA23R.tsv`. The modules import `Kics`, `Link`, `Meaning`, `Search` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA22N's account.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Compose source separation, optional dynamic checks and a dependent continuation | `Routes.Joined.routed`, `Routes.Check`, `Serve.serving` | `routed-right`, `joined-right`; `agda/caf2/run.sh roots` |
| The trace theorem at the true remaining budgets | `states-right`, `unknown-states` | `Controls.at-each-pair`; demand `t` in `run.py`; `OriginalBudget` |
| Stable decisions and spare fuel on both fallback paths | `unknown-right` for `one-check` and `each-time`; `trimmed`, `settled-sound`, `clear-sound` of CA22K | `shared-right`, `shared-known`; `PermissionUnasked`, `PairForgotten` |
| First and full demand, cheap and expensive continuations | `then-draw`; demands `1`, `h`, `s` | `recorded/measured.txt`, `count.txt` |
| The environment premises explicit | `Tr`, `Own`, `Holds`, `Foreign-to` in `states-right` and `joined-right` | `open-apart-joined`, `open-same-joined`; `SameArgument` |
| The smallest separating case | `Controls.late-key` | `permission-needed`, `first-two-right` |
| Actual output against an independent oracle | `account` in `run.py` | 17,546 requests, 17 with results written by hand; `recorded/fault.txt` |
| A passing neighbour for each wrong variant | `accepted` in each refused file | four refused files |
