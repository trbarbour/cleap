# Step CA26A: the shorter key list with both kinds of evidence (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26A (PR 975). Starting commit `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. Report `doc/reports/REPORT-CA26A.md`. New files only, under `agda/clients/CA26A/`, `agda/test/refused/CA26A/` and `agda/ca26a/`, with their lines in `agda/caf3/inventory/CA26A.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private offer for the late example, from the source syntax | `Queries.behind-offer`, generated | Agda |
| CA19F, CA20F and CA23Q, both evidence policies, budgets 2 and 3, fuel 1 | `Controls.budget-two`, `budget-three` | Agda, by `refl`; `run.py` |
| Both indexes enabled and disabled | `indexed`, all four choices | The same |
| Permuting a distinct evidence list preserves the verdict on any fixed report | `Right.order-is-free`, `keys-are-enough` | Agda; refused `RepeatedKey` |
| The known cut | `the-truth`, `budget-two` | `run.py`, by a search without hints |
| The settled result | `settled` | The same |
| The change of skipped regions | `walks-two`, `walks-three` | `run.py`, by CA18B's account |
| A smallest negative control and a passing neighbour | `counted-twice`; `budget-one`, `evidence-matters` | Agda; refused `OrderForSolver` |
| No CA25A or B imports | | The imports |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA26A/{Right,Queries,Controls}` | Verified core | None |
| `clients/CA26A/Program` | Executable support | `Char`, `String` for requests |
| `ca26a/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA26A/*` | Refused | None |

## Decisions, and what was rejected

**A rearrangement is data** (`_~_`), so for closed lists a user can write it down, and it needs no condition on repeated keys. The second form is for lists that are only known to have the same keys.

**`cheaper` proves again what CA25B proves,** because that step isn't in main and may not be used. When both are, one of the two can go.

**The query has other function names than the review's.** Its shape and its numbers are the same.

## Left open

Whether the third list is safe in general belongs to CA26O, after CA25A lands.
