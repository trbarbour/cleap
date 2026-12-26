# Report: step CA23E (where an assignment goes with more fuel)

26 December 2026 · Claude for Timothy Barbour · Brief: CA23E in `doc/TASK-AGDA-CA23.md` · Trace [`doc/trace/CA23E.md`](../trace/CA23E.md) · Base `ebae4568` · Sources [`agda/clients/CA23E/`](../../agda/clients/CA23E), [`agda/test/refused/CA23E/`](../../agda/test/refused/CA23E), [`agda/ca23e/`](../../agda/ca23e)

## 1. Answer

**The position of an assignment can be carried from fuel f to fuel f + g and back, without a table.** `Carry.carry` takes the position in CA20C's path order at fuel f to the position of the same assignment at f + g. `carry-back` is its inverse.

**An assignment never leaves the block of its old end.** All rows of one end stand together. If the end was finished, its rows keep their positions. If it was halted, they can change places among themselves only.

**Positions among the successes alone don't have this property.** A row that has won keeps its position among all rows. Its number among the winners grows by exactly the winners that the earlier halted ends get.

**Following a row costs no more nodes than ranking it once at the larger fuel.** Selecting at f and ranking at f + g goes down the old path twice.

This holds for every tree, both fuels and all earlier decisions, if the request names each key that is drawn while open. The functions, theorems and controls are in the verified core. No earlier module changes.

## 2. How it works

At a paid split, all rows of the false side come first, and their number doesn't depend on the tree or the fuel (CA21G). So the same comparison picks the side at both fuels, and the block that is added is the same.

At a result or a failure, more fuel changes nothing, and `carry` returns the number that it has. At a halted draw it takes the row at the remaining number, and ranks it below that draw with g units.

**So the bound is visible in the program:** below a halted end, only the part of the number that counts inside the block is replaced.

## 3. What is proved

Here `k` is a position of the table, and the request covers the tree.

| Statement | Name |
| --- | --- |
| The row that CA21G selects at k with f is the one it selects at `carry k` with f + g, now with its new route and fate | `forward` |
| The row at k with f + g is at `carry-back k` with f | `backward` |
| Each undoes the other, and both stay in the table | `there-and-back`, `back-and-there`, `carry-below`, `back-below` |
| g and then g′ is g + g′, and 0 moves nothing | `carry-twice`, `carry-none` |
| The rows of the end at k are the positions from `start` on, `width` of them; each of them has that end | `own-block`, `whole-block`, `laid` |
| **The new position is in that block** | `stays-inside`, `same-end` |
| The rows of a finished end don't move, so a row that moves was halted | `finished-stays`, `mover-halted` |
| The number of winners before a finished row grows by `gained` | `success-moves` |
| `winning` and `win-index` are the counts over the positions | `winning-is`, `win-index-is` |
| `carry` looks at as many nodes as one ranking at f + g | `carry-looks`, `saved` |

`width` is 2 to the number of requested keys that are open after the end's route. `gained` adds, over the halted ends before the row, the winners that g units find in each.

## 4. Why the successes differ

The rows of a halted end are in the full table from the start. More fuel only sorts them again. **Among the successes they are missing, and appear later in front of others.**

The smallest case has two draws. The true side of x has won, and the false side is halted at y. The first winner is number 0. With one more unit the false side wins two rows, and that winner is number 2 (`winner`). Its position among all rows is 4 both times.

The old winners keep their order, because none of them moves in the full table. A winner keeps its number too, if nothing halted before it wins (`number-stays`).

**So a caller who stores a position for later should store the one among all rows.**

## 5. Controls

| Case | Result | Name |
| --- | --- | --- |
| **The three-bit example, 1 and then 2 units** | Position 5 goes to 6 and 6 to 5. The other six stay | `three-new`, `three-old`, `moved-inside` |
| A tree that draws z first and then x | The moves are cycles of three, so forward and back differ | `turned-both` |
| Two increases of one unit, and one of two | Equal at all eight positions | `in-two-steps` |
| **x requested twice** | Four rows, and the middle two change places | `repeated` |
| **x decided before** | Four rows, and the middle two change places | `preset` |
| **A failure** | Its four rows stay, and stay failed | `failure` |
| **Two returns of the same value** | Two blocks, each with its own rows | `equal` |
| Ten units and then one more, on a line of twelve draws | 11 nodes for the old path. `carry` looks at 12, and selecting and ranking at 23 | `one-more` |
| 64 keys | The two rows at the middle of the table, forward and back, and one past the end, inside Agda | `wide-moves` |

| Wrong way | What goes wrong |
| --- | --- |
| The position never changes | Wrong at 5, right at 4 (`not-unmoved`, `PositionKept` refused) |
| **A winner keeps its number among the winners** | 2 against 0 (`not-numbers-stay`, `WinnerNumberKept` refused) |
| Going forward again to come back | 2 against 1 (`ForwardTwice` refused). On the three-bit example it would pass, because two rows only change places |
| A position past the end | No answer (`PastTheEnd` refused) |

Four refused files, each with an accepted twin.

**Tested by hand, not in CI.** Five faults were put into copies of `Carry`, and Agda refused the proofs each time: the first side not added; a halted row left where it was; the way back without the new route; the block's start without the first side; and one node more below a halt.

## 6. Limits

- **Coverage has to be supplied.** Without it a row can stand twice in the list, and `carry` knows of one place (`uncovered`).
- `looks-carry` and its companions are counting functions beside the real ones, clause for clause. That they count what the programs do is seen by comparing the clauses, and isn't proved. They count tree nodes. The work on the row's bits (`row-at`, `index` and the block sizes) isn't counted. `carry` reads one row and computes one index, as the two calls together do.
- `carry` needs the tree and the old decisions again. It isn't a table that can be stored.
- The runtime's answers are another list: one entry for each path that won, not for each row.
- Nothing was compiled or timed.

**Recommendation:** offer positions among all assignments where a position has to survive more fuel. Nothing is proposed for the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh` | Passed, all eight parts, in 85 minutes beside two other whole checks. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca23e/roots.txt)` | Passed. The seven modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 5, by reduction inside Agda. **Measured:** nothing.
