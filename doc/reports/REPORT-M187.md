# Report M187: what one sum of rows can prove

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M187. Base: main 792233c3 (#1437). Proofs: `Cleap/Bridge/M187Enough.lean`, checked examples: `Cleap/Tests/M187Tests.lean`.

## Result

`M173Refute.oneSum` asks for one sum of the rows that can't hold. In step M173 it found all 55,450 contradictions in fractions that were tried. **Now it is proved that it always does, if it may take enough steps**:

> `oneSum_iff`: let every row have a coefficient for each of the `n` unknowns, and let the limit be `2 ^ (n + rows) - 1` steps or more. Then `oneSum` answers **if and only if** no fractions of 0 or more satisfy the rows.

The proof uses `propext` and `Quot.sound` only. It gives the number of steps, and with it a program that decides the question (`againstDec`).

## 1. The premises

| premise | why it is there |
| --- | --- |
| every row has `n` coefficients (`Wide`) | the check refuses a row that hasn't: `narrow` has a contradiction, and no answer |
| the limit on steps is `2 ^ (n + rows) - 1` or more | with 0 steps `full` has no answer although it is contradictory (`full_stopped`) |
| fractions, not whole numbers | §3 |

- Nothing is assumed about the search. What it needs is proved here, or in steps M87, M97 and M162: its divisions are exact, its tables say the same as the rows, and the sum that it reads off passes step M23's check.
- **Under a smaller limit an answer can only be missing because the search was stopped** (`oneSum_missed`). It never ends at a corner by mistake.
- With the experiments' 1,000 steps, nothing is missed for up to nine unknowns and rows together (`M187Tests.usual`).
- `oneSum` has no limit on the size of numbers. The command's finder has one, so this theorem doesn't speak about the command.

## 2. The proof

Steps M97 and M162 had shown that no corner is reached where there is a contradiction. What was missing is that the search ends. It always takes the first broken equation and the first column that helps, which is Bland's rule. The
usual proof assumes a circle and counts the tables. Here it is an induction, which is shorter and gives a number:

1. Give the names, which are the unknowns and the rows, their places in the order. Take a run of steps that only move the first `k + 1` names, and the last of these, `x`.
2. Where `x` enters, no numbers that satisfy the table can break `x` alone (`Turn.bars`): every other part of that equation has the wrong sign.
3. Where `x` leaves, the corner is such numbers (`Turn.free`).
4. A step changes nothing about this (`Turn.bars_iff`), because all tables say the same. So in one run `x` can't both enter and leave, and **it moves at most once**.
5. Before that and after it only the first `k` names move. So there are fewer than `2 ^ k + 2 ^ k` steps (`Run.short`).

`settle_ends` and `settle_decides` say the same for every round of step M30's finder, whose facts may include derived lines.

**The number suffices and isn't needed.** `scripts/m187/Steps.lean` took 72,000 random lists of rows, up to 6 unknowns and 10 rows: at most 23 steps, where the theorem allows 65,535 (`steps.txt`). That is an observation about these lists.

## 3. What one sum can't do

- **A contradiction in whole numbers only.** `2x ≤ 1` and `1 ≤ 2x` hold for a half. `half_never`: `oneSum` has no answer under any limit. `half_none`: no whole number satisfies them, by a derivation with one division, checked by the kernel.
  These are step M173's 148 lost cases, and no larger limit can bring them back.
- **A solution.** For `3 ≤ 2x` the search ends at three halves, although 2 is a solution (`corner_missed`). So no answer means that fractions satisfy the rows. It gives no whole numbers and says nothing about them.

## 4. What isn't shown

- **First unmet obligation**: the same for the command's finder, which also divides, has rounds, and stops at a size of numbers and at a number of facts. `settle_ends` covers the steps inside one round.
- Whether far fewer steps always suffice. For rules of this kind lists of rows are known that take very many steps, so no small limit is to be expected.

No command, default or trusted rule changes, and none needs to.
