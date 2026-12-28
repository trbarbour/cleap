# Report: step M148 (by how much an input falls short)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1147.md`, M148 (PR 1201) · base: main 087b1f36, Lean 4.36.0 · theory: `Cleap/Bridge/M148Short.lean` · tests: `M148Client.lean`, `M148Tests.lean` · trace: `doc/trace/M148.md`

**Both budget cases of step LU3 now have a proved amount: 7 short where Wednesday needs 10, and 1 short where the budget is 49.** Behind both is one inequality that holds for every desk with a plan:

> 3 · (needMon + needTue + needWed + needThu) ≤ ben + cyn + budget

- **The amount is about one named input, in that input's own unit.** The budget has to be at least 59, and today it is 52.
- **What it assumes is listed**: Ben and Cyn have at most 8 hours each in all, and no day needs less than today.
- **It is a lower bound.** That it is enough is a separate claim with a separate proof, a plan at 59. For Ben's hours the bound is right and yet no plan exists.
- No command, message, rule or default changes.

## 1. Why the last constant isn't the answer

A contradiction ends in a row like `7 ≤ 0`. With all multipliers doubled it says `14 ≤ 0`, and it doesn't say 7 of what. So the 7 alone may not be shown.

Here the inputs stay unknown in the guards' rows. The same sum of guards then ends in the inequality above, in which no number of today occurs. For one input `x` the other inputs are replaced by bounds that hold today. The
row that is left is `k ≤ c · x`. Divided by `c` it is a bound on `x` alone, so a multiple of the proof gives the same bound.

## 2. The desk

| Asked for | Bound | Today | Amount | Enough? |
| --- | --- | --- | --- | --- |
| budget, Wednesday needs 10 | at least 59 | 52 | **7** | yes, a plan at 59 is checked |
| budget, budget 49 | at least 50 | 49 | **1** | yes, a plan at 50 is checked |
| Ben's hours in all, Wednesday needs 10 | at least 15 | 8 | 7 hours | **no**: he is free for 10 only |
| Wednesday's need, Wednesday needs 10 | at most 7 | 10 | 3 hours | not examined |
| Ada's hours in all | none | | | the evidence doesn't use them |

- **Wednesday's need counts three times**, so 7 becomes 7/3, and 3 in whole hours. The constant 7 would have been wrong here.
- **Another proof can give less.** With Ben's hours by day in the place of his 8 in all, the budget is only 5 short of 57. That is right too. Nothing here says that an amount is the largest one.

## 3. What is proved

| Theorem | It says |
| --- | --- |
| `law_holds`, `weighted_holds` | The inequality holds at every input with a result, whatever its numbers |
| `claim_iff` | The bound on one input says the same as the row it comes from |
| `explain_ok` | Today there is no result and the assumed bounds hold. Wherever they hold and there is a result, the named input has moved by at least the amount |

`explain?` checks the evidence about today's numbers first. The evidence over the open rows is made from it and checked again, so nothing has to be proved about how it is made.

## 4. Where no amount is given

| Case | Answer |
| --- | --- |
| Several inputs are left | their coefficients, and no amount: it could be hours or money |
| A division by 2, and an input in the row that isn't divisible for every number | refused, with the line |
| A private unknown is left | which one |
| An assumed bound doesn't hold today | which one |
| Today's number keeps to the bound | the bound |

**Exact integer bound tightening.** Shifts have two hours and cost 5. For 7 hours and a budget of 18, fractions say yes: 3½ shifts cost 17½. With the need fixed at 7 or more before the division, the budget has to be 20, so it is 2
short, and 20 is enough. For all needs at once this step has no weighted inequality, since `need ≤ 2 · s` can't be halved for every need. It gives no amount for the need either.

**An input that cancels isn't assumed.** In the second client the delay is in two guards and disappears in the sum.

## 5. What isn't shown

- **First unmet obligation:** requests for one value. The value's equation isn't among the open rows, so only "no result at all" gets an amount.
- `carry` isn't proved to succeed. Where it doesn't, there is no amount. It succeeded wherever the tests expect one.
- The evidence in the tests is written by hand. I haven't tried what the finder of `#logic_neg_find` returns for the desk.
- Inputs are given by position here. The names are known to the command.
- **Units come from the reader.** The bound is about one input, so it is in this input's unit. Lean doesn't know that this is hours or money.

If this went into a message, it could say: "budget must be at least 59, and is 52, if ben ≤ 8, cyn ≤ 8, needMon ≥ 6, needTue ≥ 4, needWed ≥ 10 and needThu ≥ 5." Whether it should is Tim's to decide.

## 6. How to check it

`lake build Cleap.Bridge.M148Tests`. The kernel or the type checker computes every answer in the tests. Nothing was measured.
