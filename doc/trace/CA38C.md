# Step CA38C: how many earlier answers are needed (1 January 2027)

Source: `doc/TASK-AGDA-CA38.md`, CA38C and its acceptance (PR 1701). Report `doc/reports/REPORT-CA38C.md`. Starting commit `ee6f58ca`. New files only, under `agda/clients/CA38C/`, `agda/test/refused/CA38C/` and `agda/ca38c/`, and the step's own lines in `agda/caf3/inventory/CA38C.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One value removed on x, y, z, any set of answers by depth | `Does` of CA37C, for every list | `one-each-is-enough` |
| Do two answers suffice? | `place`: one for x, two for y, three for z | `one-each-is-enough`; `all-needed` refutes two for z |
| A finite decision, and a separating case | `decide-any` | `all-needed`, `of-z`; `TwoForThree`, `StillRefused` |
| A general bound | `Shapes`, `OneDraw`, `Stage`, `Needed` | every bound, every old answer; `ca38c/recorded.txt` up to 3 |
| Empty branches | `empties` in `Shapes` | `empties-right`; `all-needed` |
| Earlier exclusions | the old answers `l` are any list | `after-others`; `of-z` |
| Full rows or every fuel | `Fuel` | `one-outcome`: every fuel; `cut-off` |
| No guard behind a positive result | `ask-without` runs the plain search with more names | `ask-right` |
| CA37C's answers kept | `decide-any` asks it first | `as-before` |
