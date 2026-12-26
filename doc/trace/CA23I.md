# Step CA23I: counting with several clauses that share a private bit (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23I (PR 813). Report `doc/reports/REPORT-CA23I.md`. Starting commit `ebae456899639f7dd39a180768dd92b1036548c9`. New files only, under `agda/clients/CA23I/`, `agda/test/refused/CA23I/` and `agda/ca23i/`, and `agda/caf3/inventory/CA23I.tsv`. It imports landed modules only: CA13H, CA15B, CA15C, CA15D, CA18C, CA18H, CA19C, CA19D, CA20E, CA21I and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A conjunction of clauses, each with one common and one local literal, private to this step | `Cases.Mixed`, `holds-all` | The type of `clauses`; `shared-table` |
| R2. Partition on the common literals | `cases`, by CA21I's `by-common` and `by-own` | `of-cases` |
| R3. Compatible private extensions are counted jointly | In a case all private literals are conditions of one alternative, for CA20E | `each-alone`, `not-separate`; `ClausesApart` and `NumbersMultiplied` refused |
| R4. Equal to the explicit tagged enumeration, for the noted runtime | `Exact.expanded*`, `counted-now` | `exact`, `shared-listed` |
| R5. The old one-clause result comes back | `one-clause`, `no-clause` | By definition, and up to a last `+ 0` |
| R6. A fixed y, a repeated literal, opposite common literals, two tags and a cut | `Controls` | `fixed-tables`, `same-literal`, `clause-twice`, `opposite`, `two-tags`, `by-fuel`, `by-status`; `CutAsFinal` refused |
| R7. The growth in cases is stated | Report, section 5 | `case-number`, `three-clauses`; `TwoCasesEach` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA23I/{Cases,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA23I/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A list of clauses, not a pair (R1).** The brief asks for two. The induction has one step for each clause and is shorter than the four cases written out, and the growth can then be a theorem instead of a remark.

**The later clauses are part of the test in CA21I's theorem (R2).** The other way was to prove again that the cases are disjoint and complete. `of-two` holds for any test, so it can be used once for each clause.

**All 2^c cases are kept (R7).** Dropping empty ones early would need a decision by the solver inside `cases`, and a proof that it is allowed. The worst case would be the same.
