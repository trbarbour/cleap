# Report M204: the search for a bound ends

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M204 (PR 1570). Base: main 001d8780 (#1569). Proofs: `Cleap/Bridge/M204Bound.lean`, checked examples: `Cleap/Tests/M204Tests.lean`.

## Result

`Tab.bound` (step M30) goes from corner to corner until an unknown is as large as it can be. Step M196 named as its first missing lemma that this ends. **Now it is proved:**

> `Walk.new`: from a corner where no constant is negative, the search never has the same columns twice.
>
> `bound_ends`: so with a limit of `C(names, columns) - 1` steps it is never stopped by its limit. `C(m, k)` is the number of ways to choose `k` of `m`.

In a round with `n` unknowns and `f` facts that is `C(n + f, n) - 1` steps for the bound of an unknown (`Stand.bound_ends`), and `C(n + f + 1, n) - 1` for the bound of a sum of unknowns (`Stand.sum_ends`), which the command asks for too.

- The premise is what `Tab.settle` leaves (`Stand.settle`), and each search leaves it for the next (`Stand.bound`).
- It holds for the command's own search with its limit on the size of numbers: that one says "limit of steps" only where `Tab.bound` does (`gauge_ends`).
- The proof uses `propext` and `Quot.sound` only. There is no choice in it, and it gives the number.

## 1. The rule

| | taken | of equal ones |
| --- | --- | --- |
| column that enters | one that lets the unknown grow | the first name (`grows`, `Climb.first`) |
| row that leaves | the smallest ratio of constant and entry | the first name (`stops`, `Climb.least`, `Climb.tie`) |

`climb` proves that each step of the program is such a step (`Climb`), and nothing here is about a model of it.

## 2. The measure

1. **The unknown never gets smaller**, and it stays the same only if the step's constant is 0 (`Climb.up`, `Walk.up`).
2. If the columns came back, the corner would be the same one, and so the unknown too. **Then every step in between has the constant 0** (`Walk.flat`).
3. Among such steps, take the last name in the order that moves. Where it enters, no direction of the table that lets the unknown grow can lower it, unless a name before it is lowered too (`Climb.bars`). Where it leaves, the direction of that very step is one that does (`Climb.free`). A step changes nothing about this
   (`Climb.bars_iff`). So **it moves only once, and the columns aren't the same at the end** (`Flat.moved`).
4. The columns are a choice of `n` names, and no choice comes twice. So the steps are fewer than the choices (`Walk.short`): the measure that falls with each step is the number of choices not seen yet.

This is step M187's argument with the ratio rule in place of the broken equation. There the last name moves once in the whole run, and here only while nothing is gained, so the counting in 4 is needed.

**The step counter**: `bound_walk` ties each result to a walk of as many steps as the counter has lost, and one more where the limit stopped it. `bound_uses`: with any limit fewer than `C(names, columns)` steps are used.

## 3. The cases of the brief

| case | what happens | where |
| --- | --- | --- |
| equal ratios | the first name leaves | `M204Tests` |
| no progress | the step counts, and the search goes on to the bound | `M204Tests` |
| no row that can leave | the reply "unbounded" | `M204Tests` |
| a bound of 0 | all steps have the constant 0, and it ends | `M204Tests` |
| **a negative constant at the start** | **the rule goes round in a circle of 6 tables, and no limit is enough** | `broken_never` |
| the last row of equal ratios, not the first | a circle of 6 tables, all constants 0 | `last_row` |
| the last column, not the first | a circle of 12 steps, all constants 0 | `last_column` |

- So a repeated state exists, but not one that the finder can reach: `Tab.settle` comes first, and for the rows of `broken_never` it finds a contradiction.
- **Neither half of the order can be changed alone.** That is worth knowing before anyone makes the search faster by another choice of columns.

## 4. Steps taken

`scripts/m204/Steps.lean` asked for each unknown's bound in 72,000 random lists of rows, half of them with all constants 0 (`steps.txt`). For 6 unknowns and 10 rows the most was 20 steps, where 8,007 are allowed. That is an observation about these lists.

## 5. What isn't shown

- **Nothing about the command's budget.** It has 2,000 steps for all searches of a request together. `C(n + f, n)` is 715 for 4 unknowns and 9 facts, and 8,008 for 6 and 10, and this is for one search.
- **First unmet obligation** towards contradictions in whole numbers such as M196's `parity`: that the bounds of the first round, divided, give the fact that the second round needs. That every search of a round ends is now known (`M187Enough.settle_ends`, `Stand.bound_ends`, `Stand.sum_ends`).
- A number of steps that is close to what is taken. For rules of this kind lists of rows are known that take very many steps, so no small limit is to be expected.

No command, default or trusted rule changes, and none needs to.
