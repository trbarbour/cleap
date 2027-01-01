# Step CA38D: an upper limit from the number of visible rows (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38D (PR 1701), and Tim's request of 1 January, 19:07 UTC. Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. Report `doc/reports/REPORT-CA38D.md`. New files only, under `agda/clients/CA38D/`, `agda/test/refused/CA38D/` and `agda/ca38d/`, with their lines in `agda/caf3/inventory/CA38D.tsv`. All shared files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Distinct listed rows and the finite space of *j* bits | `Universe.all-rows`, `each-row`, `how-many` | `Universe.no-more-rows` |
| The cap for projected blocks with hidden names, width zero too | `Universe.union-fits` for CA27F's blocks | `Controls.at-most-one` |
| The smaller one of the upper limit and 2^*j*, no large power | `Cap.below` | `Universe.is-smaller`, `none-is-large`; `Controls.huge`; `run.py`, `alone` |
| Before direct handoff and at later turns, in a private caller | `Client.Capped.turn` | `Right.safe`, `once-is-enough`, `taken-over`; `Controls.at-a-later-turn` |
| Family 311 at 32 to 47 | `Family311` | `without-direct`, `taken-over` |
| Both chains | `Controls.not-settled`, `all-needed` | `NotSettled` is refused |
| Duplicates | `Controls.twice-full` | `nothing-is-paid` |
| A huge width with a tiny upper limit | `Controls.huge` | `recorded.txt`, 10^18 bits |
| Why repeated search results can't use it | `Controls.repeated` | `results-are-more`; `Above` and `ForResults` are refused |
| Closures and solves saved by stage, all 3,000 families | `run.py`, `compared` | `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA38D/{Cap,Universe,Client,Right,Fewer,Controls,Family311}` | Verified core | None |
| `clients/CA38D/Program` | Executable support | `Char`, `String` for requests |
| `ca38d/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA38D/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**CA37R's turn is used as it is, and the cap goes around it.** So its theorems hold for the capped limits, and `once-is-enough` is an equation between the two callers. Rejected: a copy of its turn with the cap at the change to direct counting. The limits never get wider, so the change begins with the cap anyway.

**The cap is found by doubling up to the limit.** Rejected: the smaller one of the limit and CA27F's `power-of`. It makes the whole power first.

**The list of all rows is made again here.** CA23S has one for a search's selected names, and CA13H one that its proofs tie to an enumerator. This needs only its members and its length.

**The regions' own limits aren't cut at a later turn.** CA37R's proof says that each region is at some point of a count from its first limits. Changing them in the middle would need that proof again, and a caller that begins with the cap has no use for it.

## Left open

Whether a caller that is offered by name has the cap. It is CA38R's comparison, and then Tim's choice.
