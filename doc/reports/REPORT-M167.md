# Report: step M167 (how one chosen input has to change)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1258.md`, M167 (PR 1314) · base: main be9e3a71, Lean 4.36.0 · theory: `Cleap/Bridge/M167Repair.lean` · search: `M167Seek.lean` · tests: `M167Tests.lean` · measurement: `scripts/m167` · trace: `doc/trace/M167.md`

**If the input is chosen before the search, the answer is exact.** In the replay every input of every request with a "no" was asked in both directions, 8,002 questions. Each ended with the nearest number that has a plan (965) or with "no number in this direction helps" (7,037). None ended with only a bound.

- **The budget of 18 is recovered**: 7 hours in shifts of two hours that cost 5 need a budget of exactly 20. Step M157 had to withhold this.
- **Step M157's "at least" was weak advice.** It gave 238 such bounds for these requests. For 177 of them no number of that input helps, and for the other 61 the nearest number is further away than the bound.
- **No answer was wrong**, compared with a count of plans that doesn't use Lean.
- It costs one more search for each question, about 0.1 s for a desk's budget and 0.7 s at most.
- No command, message, rule or default changes.

## 1. How it works

Step M157 takes the derivation for today's numbers and opens an input afterwards. If the search has divided that input's guard by 5, the step isn't valid for other numbers, and the amount is missing.

Here the chosen input is one more unknown from the start, and the others are today's numbers. `oneOpen_put` proves that today's number of the chosen input isn't in the rows. Then:

1. The search looks for a contradiction for **all** numbers in one direction. If it finds one, the answer is `never`.
2. Otherwise it has a plan somewhere. It excludes a range from today's number on, and widens the range until it ends right before a plan.

The kernel checks two separate things: evidence that the whole range has no result, and a plan at the number itself.

| Answer | It means, with all other inputs as today |
| --- | --- |
| `exactly n` | There is a result at `n`, and at no number between today's and `n` |
| `atLeast n` | There is none before `n`. Nothing is said about `n` |
| `never` | There is none at any number in this direction |

`answer_ok` proves this for every answer. **Without a plan, or with a wrong one, `exactly` becomes `atLeast`** (`no_plan`). Two exact answers for one question are always the same number (`exactly_unique`), so the answer doesn't depend on how the search went.

## 2. The cases of the brief

| Request | Chosen input | Step M157 | Now |
| --- | --- | --- | --- |
| Need 7, budget 18 | budget | withheld | **exactly 20** |
| | need | exactly 6 | exactly 6 |
| Need 9, budget 20 | budget | at least 23 | **exactly 25** |
| Wednesday needs 10 | budget | exactly 59 | exactly 59 |
| | Wednesday's need | exactly 7 | exactly 7 |
| | Ben's hours in all | at least 15 | **no number helps** |
| Budget 49 | budget | exactly 50 | exactly 50 |
| | Wednesday's need | exactly 6 | exactly 6 |
| `2a = 2b + 1` | its input | no input to blame | no number helps, up or down |

**The evidence that the brief describes** leaves the budget's guard undivided and tightens the need's guard to "at least 4 shifts". It is written by hand in the tests (`byHand`) and accepted. The search finds another one: it divides the budget's guard as before, but for the largest budget of the range, 19. Both give 20.

## 3. Coverage by input

The requests and the judging were committed before the generated requests were asked. The command's limits are used, 1,024, 128 and 256 bits. "Inputs" counts each input of each request with a "no".

| Requests | "No" | Inputs | with an amount in M157 | with an exact number now | Requests with an exact number, M157 and now |
| --- | --- | --- | --- | --- | --- |
| Step LU3's desks, two scales | 6 | 192 | 36 | 32 | 6, 6 |
| Step LU1's weeks, three scales | 24 | 312 | 81 | 75 | 24, 24 |
| **New desks** | 60 | 1,920 | 252 | 183 | 43, **54** |
| **New weeks** | 60 | 780 | 195 | 133 | 50, **60** |
| Random systems | 59 | 247 | 68 | 36 | 16, 23 |
| Random systems that need a division | 33 | 130 | 34 | 86 | 25, **33** |
| **Impossible shifts**, all needs from 1 to 12 with all budgets up to 30 | 210 | 420 | not asked | 420 | 210 |

- **Fewer inputs have an amount now, and that is the improvement.** An amount for an input that can't help isn't advice. All inputs without an exact number are proved to be of no help alone.
- **56 inputs were withheld in the group with divisions.** 52 of them have an exact number now, and 4 can't help. In the other random systems 4 were withheld, and all 4 have an exact number.
- **For 6 of the new desks no single input helps.** Then two have to change.
- **All of step M157's exact numbers are the same here.**
- The threshold was 95% of the questions for the new desks and weeks. It was 100%.

How sure the comparison is: for `exactly`, plans were counted at the number and at the last 200 before it. For `never` they were counted at the next 60 numbers, and the kernel's proof covers the rest. For random systems only points up to 40 are known, so there the count can refute and not confirm.

## 4. The command's limits against step M157's

**No difference.** Step M157 used 1,024 bits for every sum. With the command's limits the search finds the same derivation in all 452 requests with a "no". The other 86 have a result with both.

## 5. Time

One process with nothing beside it, five rounds in turn, the median of each request. For the 60 new desks the chosen input is the budget, for the 60 new weeks Ada's hours in all. The plain reply is today's fast way of `#logic_neg_find`, and a repair comes on top of it.

| ms | middle request | 95% | slowest | slower than 100 ms |
| --- | --- | --- | --- | --- |
| New desks, plain reply | 371 | 463 | 492 | |
| repair upwards | 106 | 652 | 736 | 35 of 60 |
| repair downwards | 105 | 208 | 239 | 34 of 60 |
| New weeks, plain reply | 149 | 166 | 171 | |
| repair upwards | 55 | 240 | 246 | 14 of 60 |
| repair downwards | 54 | 101 | 110 | 3 of 60 |

- **Nothing is slower unless a repair is asked for.** The slowest is a desk where Wednesday needs 10 hours and Cyn can work at most 7 on Monday (`needWed=10 mcMon=7`). `summary.txt` names every request above 100 ms.
- `never` is the quick answer, since it takes one search. An exact number takes several.
- **All 32 inputs of a desk in both directions take 13 s** for the middle desk and 25 s for the slowest, in the replay with four processes and a build beside them. That is why one input is chosen.

## 6. What isn't shown

- **First unmet obligation:** two inputs at once. For the 6 desks above there is no single repair, and "how much more budget if Thursday needs one hour less" isn't asked here.
- Requests for one value aren't supported.
- The time grows with the number of ranges, not with the distance: `narrow` doubles the range. The most here was 15 searches for one question.
- How the user names the input, and whether a command offers this, is Tim's to decide.

## 7. How to check it

`lake build Cleap.Bridge.M167Tests` runs the search again for eleven inputs in both directions and stops if an answer changes. For the count: `lake build`, then in `scripts/m167` `lake build` and `python3 run.py ask DIR`, about 15 minutes. `python3 run.py tables runs.jsonl times.jsonl` judges the recorded answers again in under a minute and prints `summary.txt`.
