# Step M162: does a corner that the search reaches satisfy the guards?

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M162 (PR 1314). Base: be9e3a71. Trace: `doc/trace/M162.md`. No command, limit or default changes.

The search behind `#logic_neg_find` works in rounds. A round makes a table from its facts and goes from corner to corner. Where a corner's numbers are whole, it tries them on the guards. Step M155 left open whether such a point can fail, because longer sums bring facts that push others out.

## 1. Result

**In the command's search it can't.** Every whole corner that either half reaches is a solution, and the search ends there with it. This is proved for all requests and all limits (`find_tried` in `Cleap/Bridge/M162Found.lean`), with one premise: **no fact is evicted**. The command's limits have no eviction (`NegFind.limits.evict` is `false`).

**With eviction it can fail, already for two guards**: `1 ≤ 3b` and `2b ≤ 4a + 5`, with room for three facts. The search tries three points, and two of them break a guard. `a = 0, b = 1` is a solution. The kernel checks this (`passed_by` in `Cleap/Tests/M162Tests.lean`).

So the two losses of step M155 have another reason:

| Lost request | What the longer sums changed |
| --- | --- |
| `crowd`, 58 guards, a contradiction | its reason is a division, and that fact finds no place. The guards alone have solutions in fractions, so rounds without the division can reach corners |
| two guards, a solution | the other facts lead to other corners, and none of them is whole |

## 2. Why the corners are right

Each step is a theorem in `Cleap/Bridge/M162Corner.lean`.

1. **A pivot loses nothing** (`At.back`). Numbers that satisfy the table after a pivot satisfy the table before it. The pivot divides by the old denominator, and step M87 proved that this division is exact. With rounding this step would be false.
2. **No constant becomes negative** (`Low.pivot`, `leaves_least`). The first corner has none, and the row that leaves has the smallest ratio.
3. So **all facts of the round hold at every corner**, in fractions (`Fit.facts`), also after the bounds of single unknowns (`Fit.bound`) and of sums, once the row of the sum is left out (`Fit.sum`).
4. If the corner's numbers are whole, then they satisfy every fact as they are (`Fit.point`).
5. **The facts still imply the guards.** In the first half no fact leaves. In the second half a guard leaves only for one fact that implies it, and that fact only for another such one (`first_safe`, `later_safe`; step M80 had the main lemma). An eviction breaks this chain: the fact that replaced a guard goes, and nothing stands for the guard any more.

`rounds_tried` puts this together for the loops as they are, with the checks of table sizes. `find_tried` says it of the finder without notes, and `search_tried` of `NegFind.search`, the program of the command: the list of points tried is the returned point, or empty.

## 3. What this says about contradictions, and what not

- **Proved** (`Cleap/Bridge/M162Clash.lean`): where a round ends in a contradiction, no fractions satisfy its facts (`clash_against`). Every round whose facts imply those facts, whatever else it has, **never reaches a corner** (`clash_kept`). It ends in a contradiction or at a limit.
- So a contradiction among the facts can't be hidden by more facts. This gives the reason for the 15 contradictions of step M155's section 4, where each fact that was used follows from one fact of the long search. There it was only observed.
- **Not implied:** that the finder then answers. The steps can run out, a table or the last sum can be too long.
- **Not implied:** that a fact gets a place. With 60 places it may not, and `crowd_lost` is such a case. **No unbounded room is assumed anywhere.**

## 4. What it says about finding solutions

- A search without an answer has reached no whole corner (`find_tried`). So a solution is never overlooked at a corner. It is missed because no corner was whole.
- More facts don't help for certain. They cut off corners, and the next one may be a fraction. In the two-guard request today's rounds reach `a = 5`, and with longer sums no whole corner comes. That run is by the compiled program, since the kernel would need too much memory.
- Step M118's `lost` is a proved case where no limits help at all.

## 5. The count

`scripts/m162/Count.lean` runs small random guards with little room, 6,000 requests for each of 18 settings. `recorded.txt` has every line.

| 108,000 requests | whole corners in the first half | in the second half | of them break a guard |
| --- | --: | --: | --: |
| without eviction | 42,994 | 10,346 | 0 |
| with eviction | 42,994 | 12,064 | 2,311, in 14 of the 18 settings |

The runs without eviction only check the program, since the theorem covers them.

## 6. What was checked

- The three modules and the tests use at most `propext` and `Quot.sound`. The tests pin this.
- Positive clients: `search_tried` for the command's program, `crowd_none` for `crowd`, `stays` for a contradiction among any further facts.
- Adverse controls: `passed_by` and `premise_needed` for eviction, `heart_reached` for a contradiction whose division is missing.

**First unmet obligation:** a condition under which a needed division gets a place among the 60. `clash_kept` starts only once the fact is there.

**If eviction is ever wanted**, the guard would have to come back when the fact that replaced it goes. Without that, eviction and dominance shouldn't be on together. Nothing in the library does this today: step M51's own finder has both on by default, and is a study.
