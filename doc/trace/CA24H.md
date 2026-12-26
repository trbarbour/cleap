# Step CA24H: the case of equal coefficients (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24H (PR 866), and Tim's request of 26 December, 14:48 UTC. Starting commit `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24H.md`. New files only, under `agda/clients/CA24H/`, `agda/test/refused/CA24H/` and `agda/ca24h/`, with their lines in `agda/caf3/inventory/CA24H.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The exact affordable sequence, from the ends and the inside of the bounded line | `Even.paid`, `zeros`, `pairs`; `Right.at-one-fuel`, `above-it`, `below-it` | Agda, for all inputs |
| The ordered list at every fuel, against the generated query | `Right.answers-right`, on `CA23N.Query.result` | The same |
| The status apart from it | `Right.status-right` | The same |
| An arithmetic reader of the two ends that omits the inside | `Even.outer-pairs`; `Right.outer-right`; `Controls.far-ends` | Agda; 0 pairs entered in `recorded.txt` |
| Target zero, one pair, unequal bounds, exchanged requests, an odd target | `Controls.target-zero`, `singleton`, `unequal`, `swapped`, `odd-and-even` | `refl`, compiled comparison |
| First and full demand compared with search | `Client`, `Joined.reply-right`; `COUNTED`, `TIMED` in `run.py` | Agda; `recorded.txt`, `raw.csv`, `memory.txt` |
| An independent model | `solved` in `run.py` | 25,085 requests |
| A negative control with a passing neighbour | `Controls.zeros-wrong`, `no-middle-wrong`, `whole-is-end`; refused `InteriorFirst`, `WholeButCut` | Agda; Agda's error |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA24H/{Even,Right,Client,Joined,Controls}` | Verified core | None |
| `clients/CA24H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca24h/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA24H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The reader gives the first and the last answer at every fuel,** and not the two pairs with a 0. Those are the ends of the list only at the one partial fuel, or if both bounds reach the target.

**Three cases as a type,** `none`, `ends`, `whole`, chosen by two comparisons. The list and the reader both follow it, so they can't disagree about the fuel.

**The proof starts from CA23N's order theorem.** It gives the answers as the kept pairs along the line. What is new is which of them are kept.

## Left open

Weights other than 1 on both numbers. There the price changes along the line.
