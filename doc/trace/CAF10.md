# Step CAF10: how much the audit depends on the order of imports (26 December)

Source: CAF10 in `doc/TASK-AGDA-CA23.md` ([PR 813](https://github.com/trbarbour/cleap/pull/813)), with its section "Acceptance"; started on Tim's request of 26 December. Report `doc/reports/REPORT-CAF10.md`. Base `ebae456`.

## Predictions, written after the small cases and before the runs on the study

1. Each module by itself gives the interface of the run together. **Right**, 694 of 694.
2. No borrower, by names or by tokens, and the reading takes under a minute. **Right**, 19 seconds.
3. Each module by itself takes 1.5 to 2.5 times the audit's machine time, and under 10 minutes on four cores. **Right**: 2.3 times, 442 seconds.
4. All roots one by one take 20 to 60 times the audit. **Right by the estimate**: 39 times.

## Requirements

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| The landed single audit and the pin, from a clean checkout | `trial.collected` runs CAF3's collector unchanged; `trial.unpack` takes the sources from git | `recorded/kinds.txt`, `recorded/orders.txt` |
| Fresh individual imports, a combined import, permutations of small sets | `trial.orders`: all orders of five sets, and each module by itself | `recorded/orders.txt` |
| A literal supplied by an unrelated earlier import, a retained definition, an unused private one, an explicit import, a twin without a literal | The first set has all five; `trial.kinds` for the other ways to borrow | Both |
| Inspect the retained interfaces | `src/Kept.hs` | `recorded/kinds.txt`, the columns on what sees the borrower |
| Is the discrepancy in elaboration or in the evidence? | Report, sections 1 and 2 | The evidence is in each line of `recorded/kinds.txt` |
| A representative sample of the present roots in isolation, time and duplicated checks | `trial.sample`; beyond the brief, every module by itself, `trial.by_itself` | `recorded/sample.txt`, `recorded/whole.txt` |
| A cheap independent regression test and its coverage | `trial.by_tokens`; report, section 6 | `recorded/kinds.txt`; `recorded/whole.txt` |
| No copy of the pending verdict and no change to CI | Only `agda/caf10/`, this file and the report are new | `git diff` |
| A smallest separating case, a faulty variant that is detected, a passing neighbour | A number in a public definition; the same in a private one, which the check of names misses; the twin with the import | `recorded/kinds.txt` |

**Rejected: random orders of the roots as a regression test.** An order can hide a borrower.

**Rejected: a search of the sources.** It would need Agda's lexical rules. The interface has Agda's own classification of each token.

No code of an open PR is used. `trial.by_names` is a separate implementation of the comparison that PR 807 proposes for the gate.

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The gate, the collector and CI are unchanged.

Checked here: everything above, the inventory's gate against the base, mypy strict and the trace. `trial.py whole` checks all audited roots as the audit does. The other parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
