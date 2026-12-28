# Report: step M157 (amounts from the search's own derivations)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1201.md`, M157 (PR 1258) · base: main c0e7d49f, Lean 4.36.0 · theory: `Cleap/Bridge/M157Reached.lean` · tests: `M157Tests.lean` · measurement: `scripts/m157` · trace: `doc/trace/M157.md`

**The derivation that the search finds is good enough as it is.** For both budget cases of step LU3 it gives step M148's amounts, 7 and 1, with nothing edited. Of 120 new desks and weeks without a plan, all 120 got an amount.

- **"Exactly" where there is a plan.** The same search looks for a plan at the bound. If it finds one, the kernel accepts "this is the smallest change of this input". Otherwise the word is "at least".
- **No amount was wrong.** Each one was compared with a count of plans that doesn't use Lean.
- **Where the search divides, some amounts are missing**: an input whose guard is divided gets none.
- No command, message, rule or default changes.

## 1. The two budget cases

All sums may have 1,024 bits here, as decided for `#logic_neg_find`. The search adds seven rows in both cases. Behind both is step M148's inequality, `3 · (needMon + needTue + needWed + needThu) ≤ ben + cyn + budget`.

| Changed input | Wednesday needs 10 | Budget 49 |
| --- | --- | --- |
| budget | **exactly 7 more** (59) | **exactly 1 more** (50) |
| Wednesday's need | exactly 3 less (7) | exactly 1 less (6) |
| another day's need | exactly 3 less | exactly 1 less |
| Ben's or Cyn's hours in all | at least 7 more (15) | exactly 1 more (9) |
| Ada's hours in all | none, not in the derivation | none |

**A need counts three times.** So 7 is divided by 3 and tightened to 3 whole hours, and two hours less are proved not to be enough (`not_two`).

## 2. What an answer means

`amount?` takes the derivation, one input and perhaps a plan. `amount_ok` proves what it says:

| Answer | It means |
| --- | --- |
| `exactly` | With all other inputs as they are, there is a result at this distance and none nearer |
| `atLeast` | Wherever the listed bounds on other inputs hold and there is a result, this input has moved by at least so much |
| `never` | While the listed bounds hold, no number of this input is small enough. With a budget of 10 no need for Wednesday helps, and "14 hours less" would be wrong advice |
| a reason | There is no amount |

If the inequality has no input at all, like `1 ≤ 0`, there is no result for any inputs (`always_ok`), and no amount is given either.

A wrong plan only turns "exactly" into "at least". A wrong derivation is refused.

## 3. How often it works

The requests, the rate and the threshold of 95% were committed before the held-out requests were asked. Counted are the requests for any result where the search says no and the kernel agrees.

| Requests | "No" | with an amount | with an "exactly" |
| --- | --- | --- | --- |
| Step LU3's desks, at scale 1 and 4 | 6 | 6 | 6 |
| Step LU1's weeks, at scale 1, 4 and 60 | 24 | 24 | 24 |
| **New desks** (held out) | 60 | **60** | 43 |
| **New weeks** (held out) | 60 | **60** | 50 |
| Random systems (held out) | 59 | 47 | 16 |
| Random systems that need a division (held out) | 33 | 30 | 25 |
| Requests in the checked-in tests | 66 | 33 | 33 |

- **Tests:** the other 33 have no input in the inequality, so there is nothing to give an amount for.
- **Random systems:** 11 of the 12 others have an inequality like `4 · k + 5 · m ≤ 0`, where no single input is enough. That is said as `never`. One is withheld because of a division.
- **Divisions:** three are withheld for all inputs. In the other 30 it depends on the input: 34 amounts were given and 56 withheld in this group.
- **60 requests were asked for the last group**, and 27 have a result after all, beyond the numbers up to 40 that were tried in drawing them.
- **Requests for one value** aren't supported: 67 of the tests have a "no" of this kind. Another 133 places aren't closed terms or aren't for this search. `summary.txt` lists the reasons.

**No contradiction.** For desks and weeks, plans were counted at each number between today's and the bound, for at most the last 200 of them, and at the bound itself. For the random systems, only points up to 40 were tried, so there the comparison could refute but not confirm.

I had expected that most amounts would be missing where the search divides. That was too pessimistic.

## 4. Where the search's derivation is worse than one by hand

Shifts have two hours and cost 5. The need is 7 hours and the budget 18.

- **The search divides the budget's guard**: 18 pays for 3 shifts, so for 6 hours. That gives "exactly 1 hour less" for the need. For the budget it gives nothing, since `5 · s ≤ budget` can't be divided by 5 for every budget (`withheld`).
- **By hand one can divide the need's guard** instead, and then the budget is exactly 2 short (`other_cut`).
- **A plain sum can be too weak**: for 9 hours and a budget of 20 it says at least 23, and only 25 is enough (`weaker`).

So "at least" can be followed by another question at the bound, which may give more. This step asks only once.

## 5. What isn't shown

- **First unmet obligation:** an amount for the input whose guard the search divides. It would take a derivation that is looked for with this input left open.
- Requests for one value have no amounts.
- The inputs are given by position. The names are known to the command.
- No time is claimed. All 32 inputs of a desk, with a search and a kernel check for each amount, took 3 s for the middle one of the new desks and 14 s for the slowest, four processes at once. A command would show few of them.

## 6. How to check it

`lake build Cleap.Bridge.M157Tests` runs the search again for five requests and stops if it finds another derivation. For the count: `lake build`, then in `scripts/m157` `lake build` and `python3 run.py ask DIR`, about 5 minutes. `python3 run.py tables runs.jsonl` judges the recorded answers again and prints `summary.txt`, in seconds.
