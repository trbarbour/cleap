# Step CA23E: where an assignment goes with more fuel (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23E (PR 813). Report `doc/reports/REPORT-CA23E.md`. Starting commit `ebae456899639f7dd39a180768dd92b1036548c9`. New files only, under `agda/clients/CA23E/`, `agda/test/refused/CA23E/` and `agda/ca23e/`, and `agda/caf3/inventory/CA23E.tsv`. It imports landed modules only: CA14C, CA18D, CA19B, CA20C, CA21G and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. From the row selected at f to its position at f + g, without the whole table | `Carry.carry` | `carry-rank`, `forward`; `not-unmoved`, `PositionKept` refused |
| R2. The other direction | `Carry.carry-back` | `backward`, `there-and-back`, `back-and-there`; `ForwardTwice` refused |
| R3. Composition of two increases | | `carry-twice`, `carry-none`; `in-two-steps` |
| R4. A changed position stays in its old halted block | `Carry.start`, `Block.width` | `own-block`, `whole-block`, `stays-inside`, `finished-stays`, `mover-halted` |
| R5. Why positions among the successes have another law | `Wins.gained` | `success-moves`, `win-index-is`; `not-numbers-stay`, `WinnerNumberKept` refused |
| R6. The three-bit order change, repeated keys, a preset, an unchanged failure, two equal returns | `Controls` | `three-new`, `repeated`, `preset`, `failure`, `equal` |
| R7. The old and new nodes that are looked at | `Carry.looks-select`, `looks-rank`, `looks-carry` | `carry-looks`, `saved`; `one-more` |
| R8. No position past the end | `carried`, `carried-back` | `carry-below`, `back-below`; `PastTheEnd` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA23E/{Numbers,Carry,Moved,Block,Wins,Looks,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA23E/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**One way down, not selection and then ranking (R1, R7).** The two calls together are correct by CA21G alone. They look at the old path twice, and the bound of R4 can't be read off them.

**CA21H's refined ends aren't imported (R4).** They keep a list of all ends, and the brief asks for no table. Their law, that new ends replace a halted end in place, is what `carry` does at one position.

**The block is given by its start and width (R4).** Saying only that the old end is the same would hold also for two blocks with equal ends if ends had no routes. The numbers say what a caller can check.

**The successes are counted position by position in the specification (R5).** The recursive counts are proved equal to it, so the law speaks about selected rows and not about a second definition.
