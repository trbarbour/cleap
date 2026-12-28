# Step CA30I: one index of names for prices, conditions and splits (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30I (PR 1202). Report `doc/reports/REPORT-CA30I.md`. Starting commit `087b1f369ed54d39dcb70968ec6951830119a4de`. New files only, under `agda/clients/CA30I/`, `agda/test/refused/CA30I/` and `agda/ca30i/`, and `agda/caf3/inventory/CA30I.tsv`. One line of an older record is corrected: the header of `agda/ca29j/raw.csv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA29C's name index in the price, by CA27D's exact writes | `Known.pass⁺`, `told-and-priced` | `price-right` (uses `writes-exact`), `told-right` |
| R2. Prices and replies unchanged through successive blocks | `Reader.read`, `ends` | `same-replies`, `same-status`, `reads-on`; `three-replies`, `middle-unpaid` |
| R3. Shadowed and repeated names | `Known.known`, `extend` | `known-right`; `repeated-names`, `newest-counts`, `prices`; `OldestCounts`, `RepeatsPaid` refused |
| R4. Rebuilding, extending and the list, on short and long histories | `Cost.rebuilding`, `extending`; engines `a`, `k`, `i`, `l` | `handed-down-≤`; `no-split` to `after-eight`; `recorded.txt`, `times.txt` |
| R5. A stale index after a fork is rejected | `Known.Kept`, indexed by the decisions | `false-side`, `true-side`, `stale`; `StaleIndex`, `StaleRows` refused; engine `x` |
| R6. The header of CA29J's samples (review in PR 1202) | `agda/ca29j/raw.csv`, line 1 | Read with a CSV reader: five fields in every line |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA30I/{Known,Reader,Exact,Cost,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA30I/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca30i/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA30I/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The decisions are in the index's type (R5).** The brief asks to reject a stale index. A comparison at run time would cost as much as making it anew, and an equal price doesn't show that it is up to date (`stale`). The evidence is an equation between tries, which the program never looks at.

**The history has Booleans as values and is retyped lazily (R1, R4).** CA27D's values depend on a block's width, so an index of that kind can't be shared by blocks. An index with values for all widths would make CA27D's lemmas useless here. `retyped` maps to exactly CA27D's `decisions`.

**Conditions and price from one pass (R1).** Two passes would write the names twice. The sum over the pass is proved to be CA27D's count.

**A block's own names aren't handed on (R2).** They are drawn for that block only. The next block may draw them again.

**A split asks the index and not the list (R4).** Otherwise the comparisons with the history stay, as the engine `a` shows.

**No change of the landed reader.** That is Tim's decision.
