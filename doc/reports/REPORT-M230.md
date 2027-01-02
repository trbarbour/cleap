# Report M230: a request that needs four rounds is proved at the command's own limits

Brief: `doc/TASK-LEAN-AFTER-1702.md`, M230 (PR 1763). Base: main ab819a023 (#1761). Proofs: `Cleap/Bridge/M230First.lean`, `M230Deep.lean` and `M230Rounds.lean`. Checked examples: `Cleap/Tests/M230Tests.lean`.

## Result

Step M223 proved what any number of rounds of `#logic_neg_find`'s search guarantees. But its estimate of the numbers was multiplied by `n + 1` in each round, so with two or more unknowns it ended after the third round. **Now the estimate is the same for every round from the second on**, and `fourth` is proved at the
command's own limits (`fourth_no`): `2y = 3x + 6`, `4 ≤ 2x + y ≤ 9`.

Two things were in the way, and both were needed (`fourth_both`):

| | step M223 | now | the command has |
| --- | ---: | ---: | ---: |
| bits for a round's sums, `fourth`, third round | 265 | 79 | 128 |
| steps for `fourth` | 2,873 | 1,109 | 2,000 |

- **The sizes.** An unknown gets its first bound in the first round or never, and after that its bound only falls.
- **The steps.** A cut that was made before is not added again, so the facts are fewer than step M223 counted, and the way through the tables is shorter.

`Steady.of_levels` proves that the new theorem applies wherever step M223's does (with one unknown or more). So `third` is recovered with the same levels.

The proofs use `propext` and `Quot.sound` only. No command, limit or trusted rule changes, and there is nothing to decide.

## 1. A first bound is never late

The brief asked for an example in which an unknown gets its first bound in a later round. **There is none, and this is a theorem.**

- If the guards have a solution in fractions, each unknown has a *ray* or a bound (`ray_or_under`). A ray is a direction in which all guards hold for ever and the unknown grows. The bound is at most `2 ^ (b·(n+1)) - 1`, what the first round's tables have room for.
- Every new fact is a sum of old ones with factors of 0 or more, divided and rounded. Rounding changes the constant by a finite amount, and rounds each coefficient down. So a ray of the guards is a ray of every fact (`made_ray`).
- So no fact ever bounds an unknown that has a ray (`no_late`), and no level of bounds does (`ray_level`). The exception is facts without any solution in fractions. Then the search has its contradiction and ends.

`loose_later` is an example: `third` with `x ≤ z`. After `x` and `y` got their bounds, `z` still has none.

## 2. Four kinds of numbers

| what | bound | where |
| --- | --- | --- |
| stored rows | the numbers of a fact have a sum of at most `2 ^ (b·(n+1))`, in every round | `Calm.low` |
| products and intermediate sums | `2 · sizeTwo i · (n+1) + 1` bits, with `sizeTwo 0 = b` and `sizeTwo (i+1) = b·(n+1) + 1` | `longTwo`, by step M213's `need_parts` |
| after the division, a bound | exactly the row `j ≤ q`, and `q` is at most any bound that the facts had already | `bound_exact` |
| after the division, a cut | no number is larger than in the fact that was cut | `divide_total` |

The products need their own line, since **they can cancel**. `hidden` is `20x ≤ 9y + 21`, `19y + 44 ≤ 42x`, `4 ≤ 2x + y`. Its first sum is `19 · (20, -9, -21) + 9 · (-42, 19, 44)`. The largest product is 399, the sum is `(2, 0, -3)`, and the fact is `x ≤ 1` (`hidden_sums`). All facts fit in 6 bits. But if a round's sums may have
only 6 bits, the first half of the search has no answer (`hidden_refused`). So a limit taken from the stored rows would be wrong.

For `fourth` the run itself is far below the estimate: the largest product is 27, the largest sum 39, and the largest number of a new bound 5.

**A bound that falls.** In `fourth` the bounds are `x ≤ 1`, `y ≤ 5`, then `y ≤ 4`, then `x ≤ 0`. `falls` lists the facts after each round.

## 3. Each cut once

Each round tries every divisor of every fact. Step M223 counted each try as a new fact, so that `fourth` had up to 42 cuts after three rounds. In the run two are added.

`owed` says how many facts can still come from the facts that there are: for each cut that isn't implied yet, one fact and all that can come from it. A cut halves the coefficients, rounded up, so this is finite (`deep`). `owed_cut` proves that a cut which is added lowers `owed` by one at least. So facts and debt together
don't grow by cuts, in any number of rounds. A bound has the coefficient 1, so it owes nothing. For `fourth` that gives 10 cuts at most, for ever.

`factsTwo` takes the smaller of this number and step M223's, since `deep` is large for large coefficients (`deep 9` is 168).

## 4. How far it reaches

Computed from the formulas, for the command's limits. `b` is for guards whose numbers have a sum below `2 ^ b`. The guards are those with coefficients 1, 0 or -1, and `b` = 2. The command has 8 rounds.

| unknowns | | 2 rounds | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `b` up to | 31 | 15 | 15 | 15 | 15 | 15 | 15 |
| | guards up to | 59 | 58 | 57 | 56 | 55 | 54 | 53 |
| 2 | `b` up to | 21 | 6 | 6 | 6 | 6 | 6 | 6 |
| | guards up to | 29 | 20 | 16 | 12 | 9 | 7 | 5 |
| 3 | `b` up to | 15 | 3 | 3 | 3 | 3 | 3 | 3 |
| | guards up to | 10 | 6 | 3 | none | none | none | none |
| 4 | `b` up to | 12 | 2 | 2 | 2 | 2 | 2 | 2 |
| | guards up to | 5 | 1 | none | none | none | none | none |

Step M223 had none of the columns from 4 rounds on for two or more unknowns. A request outside the table isn't one without an answer.

## 5. What isn't shown

- **The next obstruction is the steps.** `fifth` is `3y = 4x + 5`, `17 ≤ x + 5y`, `x ≤ 3`, and needs five rounds (`fifth_rounds`). Its numbers have room, but the theorem asks for 6,947 steps (`fifth_no`). In `way`, each search for a bound may visit every choice of columns. A better bound for the steps of a search
  that starts at a corner would be needed. `fourth` has the same slack: 1,109 steps by the theorem, 14 in the run.
- Nothing is said of how many rounds a run takes, and nothing of the second half of the search, which has bounds of sums.

`fifth` was found by a search over 250,000 random requests with an equation and two inequalities in two unknowns. 13 of them need five rounds, and for none of these does the theorem have room at the command's limits. A search over 60,000 requests with smaller coefficients found none that needs five. This says nothing about real requests.

## 6. How to repeat it

`lake build Cleap.Bridge.M230Rounds Cleap.Tests.M230Tests` takes about 15 seconds after its imports. The kernel checks every example, and the tests pin the axioms.
