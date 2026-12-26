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

## The check of tokens in the audit (26 December, a change of its own)

Tim approved it on 26 December, from the report's proposal P1: if an audited module writes a number, a text, a character, `quote`, `quoteTerm` or `with … in`, its imports reach a module that binds the builtin.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Agda's own account of the tokens decides, also for definitions that it drops | `tokensOf` in `agda/caf2/src/Reader.hs`, `uses` in `agda/caf2/src/Tokens.hs` | 40 cases of `agda/caf10/trial.py kinds`, through the real collector: 20 borrowers refused with the right line, 20 twins accepted |
| A `let` without `in`, in a `do` within a `with … in`, hides nothing (the gap of the report's section 7; `doc/TASK-AGDA-CA24.md`, CAF11) | `uses` matches the brackets. Agda's parser refuses a `do`, `λ` or `let` in a `with` outside brackets | A control of `trial.py kinds` with its twin; three unit tests |
| Nested forms, overloaded numbers, comments and names aren't mistaken for a use | The same | Five more controls of `trial.py kinds`, all accepted |
| A literal that needs no builtin is no finding | The number of a fixity and the text of a warning are left out | A twin in `agda/caf3/mutants.py`, which Agda accepts with nothing imported; two unit tests |
| A finding in either class, wherever the module lies below a root | `borrowed` in `agda/caf2/src/Interfaces.hs`, now for both signs, used by the collector of CAF3 and by CAF2's tool | Four new cases of `mutants.py`, two of them twins; the older ones expect both findings |
| No silent pass if the tokens are missing or aren't those of the source | The reader stops if a source with text has no token, if a number or a text can't be one, or if a bracket has no partner. Then there is no evidence, and so no verdict | Seven unit tests of `uses` in `agda/caf2/src/SelfTest.hs`. The first condition has no test: Agda always keeps the tokens |
| The same in CI's two jobs | Each job applies the rule | One new case of `agda/caf8/trial.py` |
| Nothing in the study is refused | | The audit of the whole study. 384 of its 694 modules write such a token |
| The audit's time | The reader opens each interface already | Reading the 694 modules and Agda's own took 19.1 to 20.7 s before and 19.4 to 21.8 s after, three runs each |

**Both findings for one number.** A borrower in a kept definition breaks both rules, and the audit says both: one names the module, the other the line.

**What neither sees:** a way to borrow that isn't on the list, in a definition that Agda drops. After a change of the pin, `trial.py whole` would show it if the study does it.

**Rejected: the audit's own copy of the study's rules.** `src/Kept.hs` takes them from `Tokens.hs`, so there is one list.
