# Step CA37Q: one caller, with a rule that picks the search (1 January)

Source: `doc/TASK-AGDA-CA37.md`, CA37Q and its acceptance (PR 1637). Report `doc/reports/REPORT-CA37Q.md`. Starting commit `46408170`. New files only, under `agda/clients/CA37Q/`, `agda/test/refused/CA37Q/` and `agda/ca37q/`, and the step's own lines in `agda/caf3/inventory/CA37Q.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA37A's affordable selection for CA37B's wider caller | `Wide.wide` | `wide-is`; `routes`; `WantedPair` |
| An explicit strategy before each search | `Strategy`, `chosen`, `ask-by` | `rule`; `SolverAlways` |
| Ordinary, target-only and full pruning compared | `carry` | `no-difference`; `cut-alike`; `run.py check`, `measure` |
| Unseen workloads | `batch` in `run.py`, drawn after the rule was fixed | `ca37q/recorded.txt`; report, section 4 |
| Earlier successes kept | `carry` | `as-before`, `same-reply` |
| Rows, order, repetitions and status | `carry` | `kept`, `settles`; `CutIsComplete`; `replies` |
| Selection and total costs | `run.py measure` | report, section 3; `ca37q/times.txt` |
