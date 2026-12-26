# Step CA22D: which halted assignments one waiting item stands for (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22D (PR 753). Report `doc/reports/REPORT-CA22D.md`. Starting commit `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. New files only, under `agda/clients/CA22D/`, `agda/test/refused/CA22D/` and `agda/ca22d/`, and `agda/caf3/inventory/CA22D.tsv`. It imports landed modules only: CA14C, CA15B, CA15C, CA18D, CA18H, CA19B, CA20C, CA20D and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA20D's account is related to CA20C's ends on CA19B's plans | `Stands.stands-for` | `grouped`, `how-many-ends` |
| R2. Each waiting item has its actual set of halted completions | `Sets.In-set` | `its-ends` |
| R3. The sets partition the halted assignments under coverage | `in-one-from` | `partition`, `apart` |
| R4. The total weight is that of the flat table, without listing what is unpaid | `Stands.weight`, `halting` | `weights`; `other-words` |
| R5. Preset steps are dropped when routes are translated | `drop-preset` | `whole`, `again-dropped`; `PresetKept` refused |
| R6. Paid keys inside blocks are accounted for | `paid-in`, `prefixes` | `how-many-ends`; `PaidTaken` refused |
| R7. An executable fold over `waiting`, with its visits on a depth family | `weigh` | `each-once-looked`, `visits-nested`, `depth` |
| R8. A repeated preset, two paid bits inside a larger block, an unsatisfiable guard | `Controls` | `again-dropped`, `before-run`, `inside-ends`, `hopeless-weighs`; `HaltedAsHopeful` refused |
| R9. One waiting item for several halted ends | `inside`, `smallest` | `not-one-each`; `ItemAsEnd` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA22D/{Stands,Priced,Grouped,Sets,Weight,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA22D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The set is given by the item's decisions (R2).** It could have been defined as the union of the sets of the 2^p halted ends. That is the statement to prove, and `its-ends` proves it. As a definition it would make the caller list the prefixes.

**The halted ends are compared as a list (R1).** Equal sets would leave the order open. The list equation also says which item comes first.

**The table is followed row by row with CA20C's `fate` (R4).** So the right side of `weights` knows nothing of items, prices or blocks.

**`Price` is defined here again.** CA21H has the same definition, but its pull request is open. When both have landed they can be joined.
