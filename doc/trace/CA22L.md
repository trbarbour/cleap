# Step CA22L: one test for all skipped work (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22L (PR 753). Starting commit `cf83846ae29528ce7e2e739ab03a8aba67974fe8`, which has CA20F and CA20H. Report `doc/reports/REPORT-CA22L.md`. New files only, under `agda/clients/CA22L/`, `agda/test/refused/CA22L/` and `agda/ca22l/`, with their lines in `agda/caf3/inventory/CA22L.tsv`. CA15E, CA19F, CA20F, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The open support cost, incrementally under decisions | `Cost.price-listed`, `price-other`; `carried-price` as a program | `Cost.carried-right`; `Controls.along-is` |
| Agreement with the actual test of a skipped subtree | One test before the search | `Level.all-say`; `Right.all-alike`, for every kind of evidence |
| Equality of the entire quick observation, with unknown reasons | `Use.quick-once` | `Right.same-quick`, `same-ask`; settled `same-whole` |
| Solver support and the cost behind a successful guard kept distinct | The list that is counted is a parameter of its own in `Level`; the walked part's status comes first in `Judge.says-once` | `Controls.sum-alone-wrong` |
| Independent of CA21L's gathering | CA20F's list, unchanged | No import of CA21L |
| Unused and carried draws, repeated keys, a refuted root, partial fuel, fallback | | `Controls`: `wider-says`, `sum-alone-wrong`, `weighed-says`, `refuted-at-once`, `ordinary-says`; `run.py` |
| Count decision comparisons, retained state and forced reports against CA20F | `run.py` | `recorded.txt`; live memory in `measured.txt` |
| Reject charging every path by the sum alone | `Controls.sum-alone`; way `z` | Refused `SumAlone`; the runner demands that it fails for `carried` |
| Beyond the brief: the verdict without a report | `Use.verdict-early` | `Right.same-early`; the runner counts no report |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA22L/{Cost,Level,Judge,Use,Right,Controls}` | Verified core | None |
| `clients/CA22L/Program` | Executable support | `Char`, `String` for requests |
| `ca22l/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA22L/*` | Refused | None |

## Decisions, and what was rejected

**One test, and no price carried along the search.** The brief asks for an incremental price. The rule for one decision is proved and is a program. But the price and the fuel fall together, so the comparison of the two never changes before the guard ends. Carrying the price would keep state in every node to find what was known at the root.

**Lists with each key once.** The rule is wrong for a list with repeats, where one decision takes off several places. `distinct-once` shows that CA19F's and CA20F's lists are of the right kind. The refused file `RepeatedKeys` has the smallest case.

**The walk of CA20F.Behind is written again.** Its theorem gives a front and a refutation for each skipped subtree, and not the fuel that was spent on the way. Its steps are private. A change there would touch an old study.

**`judge-once` keeps CA20F's order of questions.** First the walked part, then the test, then whether anything was skipped. So nothing is forced that CA20F didn't force.

**The early verdict is for all draws only.** Counting the sum's keys can't replace the walk, because the query may open other bits behind the guard.

## Left open

Adoption in CA20F or CA19F. The step CA22O combines this with one report and an index.
