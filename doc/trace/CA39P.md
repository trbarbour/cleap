# Step CA39P — Route and reply

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39P.md)
· Base `ab819a023895d5cc5451345a831ba019b23b910b`

| Question | Evidence |
| --- | --- |
| Independent finite comparison | `agda/ca39p/model.py`, grouping all guards by meaning and splitting on names |
| Same complete rows but different cuts | CA39P.Controls, computed by CA37B.Rows.beside-search |
| What survives a change of guard? | CA39P.Enough.same-if-done and same-if-enough |
| Which public facts does the consumer require? | Report and `agda/ca39p/renames.py` on a disposable copy |
| Negative control with a passing neighbour | `agda/test/refused/CA39P/Same.agda` |

Both modules under `agda/clients/CA39P/` are verified core, listed in
`agda/ca39p/roots.txt` and classified in `agda/caf3/inventory/CA39P.tsv`.
No driver, support module or shared export.
