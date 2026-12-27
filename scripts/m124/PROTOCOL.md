# Step M124: what is measured, fixed before the run on the held-out requests

Brief: `doc/TASK-LEAN-AFTER-976.md`, M124. Tree: main 6e7d9d4f, which has step M106, with `Cleap/Bridge/M124Retry.lean`. Before this was written everything had run on step M106's requests of seed 1. That
trial gave the expectations below. No request of seed 1240 had been made, and no plan had run on the requests of seed 1060.

**The question:** dividing the guards first gives more answers, and loses a few points. Is a second search on the guards as they are worth its price, and who should pay for it?

## The ways

All have step M106's order `scan`, 8 rounds and 60 facts for each search. The budget is the number of simplex steps and of divisors. The divisions of the guards are paid for.

| Way | What |
| --- | --- |
| `scan` | the guards as they are |
| `divided` | the guards divided. **The baseline** |
| `shared` | `divided`, and after a stop `scan` with what is left of the budget |
| `quarter`, `half` | the same, but the first search has to leave this part of the budget |
| `extra` | `divided`, and after a stop `scan` with the whole budget again |
| `scan2`, `divided2` | one search with the double budget: what else `extra`'s second budget could buy |

A request without a common divisor is searched once, with the whole budget.

**Budgets**, as steps and divisors: 1,000 and 10; 1,000 and 100; 1,000 and 1,000; and 12 and 1,000, where steps are short.

## The requests

`held.py DIR`. **Old:** the 19,000 of step M106, among them its 24 lost points. **New:** 19,000 of the same five kinds from another seed, and `plain`: 3,000 with coefficients up to 5 where no
guard has a common divisor. `large` has no common divisors either.

## The measures

1. Every derivation is worked out again without Lean from the original rows, and every point is put into them. No two ways may contradict each other. The program also checks what is proved: budgets, that
   `shared` and `extra` keep `divided`'s answers, that `extra` keeps `scan`'s, and that a request without a common divisor gives the same as `scan`.
2. Against `divided`, for each budget: answers recovered and gained, and answers **displaced**, exclusions and points apart. The points that dividing loses, one by one. The same against `scan`.
3. Steps and divisors of both searches, apart and together.
4. For the budget 1,000 and 1,000, the time of the compiled search: the median of three runs of each request, on a machine that does nothing else.

## The rules

- **A plan is better than `divided`** at a budget if it gains at least five times as many answers on the new requests as it displaces, and gains one at least.
- **Recommended** is a plan with one budget that never displaces more than it gains, at any budget here. Of several it is the one with the most answers at 1,000 and 1,000. Where the difference is under 0.1%
  of the answers it is the one with fewer divisors.
- **`extra` is worth its second budget** where it has more answers than `divided2`.

**Expected from the trial:** with 100 and 1,000 divisors `shared`, `quarter` and `half` recover most of the lost points and differ by less than 0.3%. With 10 divisors, or 12 steps, `shared` gains nothing, and `quarter`
and `half` displace far more than they recover. There `divided2` has more answers than `extra`.
