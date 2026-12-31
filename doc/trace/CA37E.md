# Step CA37E: what five named blocks imply (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37E (PR 1637). Starting commit `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. Report `doc/reports/REPORT-CA37E.md`. New files only, under `agda/clients/CA37E/`, `agda/test/refused/CA37E/` and `agda/ca37e/`, with their lines in `agda/caf3/inventory/CA37E.tsv`. All older files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Both chains against CA36E's actual verdict | `Chain.the-same-verdict`, on `CA36E.Controls.in-full` | Closed proof; `NamedIsShared` is refused |
| All proper counts and the union | `Chain.the-same-counts`, `other-unions`, `five-together` | Closed proofs; `SumIsUnion` is refused |
| Family 311 | `Family311.named` | Closed proof; `recorded.txt` |
| The held-out generator with row witnesses | `ca37e/run.py`, on `ca36r/run.py`'s `held_out` | `recorded.txt`: a row for each four, and one in five others |
| Reported group, true overlap and failure of the formula apart | `run.py`, `ending` and `Seen` | The tables, with and without the client |
| The 906 and the 1,224 | The same | `recorded.txt` |
| Erratum for CA36R and its trace | Section 5 of the report | |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37E/{Rows,Blocks,Chain,Family311}` | Verified core | None |
| `test/refused/CA37E/*` | Refused | None |

## Decisions, and what was rejected

**The exact excess, not only "too small".** The brief asks for the cases. The equation with C(m − 1, 4) explains them all, and both directions follow from it.

**CA36R's own program, no new one.** The question is what that program names. A copy could differ from it.

**Rows, not CA36R's account.** `run.py` takes only the rows of each block from CA36R. Which rows are in five blocks is counted anew, from bits.

**The erratum is here, and the old report stays.** The brief asks for that.

## Left open

Whether the step after the client should go on past five named blocks is CA37R's question.
