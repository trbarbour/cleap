# Step CA20D: resuming stopped prefixes in order (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20D (PR 691). Report `doc/reports/REPORT-CA20D.md`. Starting commit `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. New files only, under `agda/clients/CA20D/`, `agda/test/refused/CA20D/` and `agda/ca20d/`, and `agda/caf3/inventory/CA20D.tsv`. It imports landed modules only: CA14C, CA18D, CA19B and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Start from CA19B's actual plans | `Account.account` on `Plan` | `runtime`, `flat` |
| R2. An ordered account with one residual for each stopped prefix | `Item`, `Account` | `never-longer`, `counts`; `PerBranch` refused |
| R3. A residual has decisions, position and unpaid work | `Held`, `Work` | `placed`; `not-forgetful` |
| R4. Cut detection is equivalent | `waiting`, `told-by` | `same-cut`, `runtime-cut`, `some-under` |
| R5. Fuel added in place gives the ordered outcome of a fresh run with the sum | `resume`, `resume-all` | `in-place`, `resumed-twice`, `as-if-fresh` |
| R6. A partly paid block keeps its progress, or replay is charged | `part`, with its debt | `in-two-parts`, `one-item`; `not-free-replay`, `Replayed` refused |
| R7. Two leaves of width zero below one open split | `Controls.pair` | `pair-stops`, `pair-counts` |
| R8. An unaffordable failing subtree before a right success | `hopeless` | `hopeless-seen`, `not-only-fruitful`; `Dropped` refused |
| R9. Aliased keys | `twins`, `again` | `twins-owe`, `again-goes-on`; `OwesWidth` refused |
| R10. A stop inside a block | `inside` | `inside-stops`, `inside-goes-on` |
| R11. New successes at the end are refuted | The mutant `behind-all` | `two-orders`, `not-at-the-end`; `AtTheEnd` refused |
| R12. Saved entries counted on a depth family | `Depth.nested`, `in-one-block` | `counts`, `one-item`, `same-tree` |
| R13. No reliance on CA20B | The imports | `agda/caf2/run.sh roots` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA20D/{Account,InPlace,Flat,Placed,Depth,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA20D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The equation is between accounts, not outcomes (R5).** Equal outcomes would do for one resumption. Equal accounts can be resumed again, so the theorem can be used any number of times.

**A block keeps its debt (R6).** The rest of a block could be kept as one residual for each row prefix, as the runtime's search has them. These would be 2^f items that all owe the same. To forget the paid units and charge them again was the other way of the brief. It would spoil the sum of the fuels.

**The debt is written as one less than it is (R6).** A block that owes nothing but waits can't be written down.

**An item keeps the rest of the plan and its position (R3).** The position alone would do, with the root plan (`placed`). With the rest, resuming needs no walk from the root. The position is what tells a client where the item is.

**The flat list is related by an equation, not by its emptiness (R4).** That both are empty in the same cases would be enough for the status. The equation also shows that no branch is lost, doubled or moved.
