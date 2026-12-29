# Report: step M172 (a second input, once a first one is changed)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1314.md`, M172 (PR 1379) · base: main 5a3df3da, Lean 4.36.0 · theory: `Cleap/Bridge/M172Fixed.lean` · search: `M172Seek.lean` · desks: `M172Client.lean` · tests: `Cleap/Tests/M172Tests.lean` · measurement: `scripts/m172` · trace: `doc/trace/M172.md`

**Where no single input can repair a request, the user can fix one change and ask for the nearest change of another.** Step M167 found six desks without a single repair. All six have pairs that work. 510 questions were asked with a first change fixed. **Every answer was right**, compared with trying every case without Lean: 292 have a nearest number in one
direction or in both, in 28 the first change is enough, and in 190 no number of the second input helps.

- **It is step M167's question about another request.** So the answer is the same as when the user writes the request again with the first change in it. It was the same in all 510 cases, and that is proved too (`reentered`).
- **The condition comes first in every line**: "with ben = 11: lbWed: exactly 5 less is enough (3)". The proved statement has the same condition.
- **It isn't the best pair.** Another first change can need less of the second, and no unit of one input is compared with a unit of another.
- Nothing is offered to users. **What it saves is typing**, and about 0.4 s for a desk.

## 1. The two halves of an answer

| Statement | What it says |
| --- | --- |
| `Given.Means` | Step M167's answer about input `i`, for the inputs with input `j` at `b` and all others as today. The two inputs are different |
| `Given.Means.pair` | An exact answer is a pair: the request with both changes has a result |
| `Given.Means.none_nearer` | Nearer numbers of input `i` have none, **while input `j` is `b`** |
| `both_put` | The order of the two changes doesn't matter |
| `reentered` | Asking the request with `b` written in it gives this answer |
| `nearest_ok` | Which direction is nearer, or that both are as far. It is about numbers of input `i` only |

The search is step M167's and unchanged. If there is a result at today's number of the second input, the kernel checks that plan and the line says that no change is needed.

## 2. The cases of the brief

| Case | Request | Line |
| --- | --- | --- |
| A desk without a single repair | 472: Ben has 5 hours in all and must work 8 on Wednesday | with ben = 11: lbWed: exactly 5 less is enough (3) |
| Both directions, equally far | boxes of `6x + lid`, size 9 | with lid = 0: size: exactly 3 more is enough (12); exactly 3 less is enough (6). Both are equally far |
| Both directions, one nearer | the same, size 8 | with lid = 0: size: exactly 4 more is enough (12); exactly 2 less is enough (6) |
| No pair | a lid of 7, which is never allowed | with lid = 7: no number helps |
| The first change is enough | a lid of 3 | with lid = 3: no change of size is needed |
| A stopped second search | one bit for each number | undecided, with the reason and no number |
| The same input twice | | refused |

**Why the pair isn't "the best"**: with a lid of 0 the size has to change by 3, with a lid of 4 by 1 (`M172Tests.other_first`). An answer about the first says nothing about the second.

## 3. The count

The questions and the way to judge them were fixed before the run. For the desks every pair was taken for which some number helps, among six changes of each of 32 inputs, and 20 others for each desk.

| Requests | Asked | The first change is enough | One direction | Both | Both, equally far | No number helps |
| --- | --- | --- | --- | --- | --- | --- |
| Desk 424 | 34 | 0 | 14 | 0 | 0 | 20 |
| Desk 427 | 36 | 0 | 16 | 0 | 0 | 20 |
| Desk 428 | 41 | 0 | 21 | 0 | 0 | 20 |
| Desk 439 | 46 | 0 | 26 | 0 | 0 | 20 |
| Desk 452 | 24 | 0 | 4 | 0 | 0 | 20 |
| Desk 472 | 49 | 0 | 29 | 0 | 0 | 20 |
| Boxes, second input the size | 126 | 13 | 43 | 39 | 10 | 21 |
| Boxes, second input the lid | 154 | 15 | 90 | 0 | 0 | 49 |

- **How it was judged**: a program without Lean counts plans at each number, and 60 numbers further for "no number helps". No answer was only a bound, and none was undecided.
- The rows of the desks aren't a sample of all questions: most of the other pairs help nobody, and 20 of them were drawn for each desk.

## 4. Time

33 questions (three for each desk and 15 about boxes), five rounds, one process alone. Milliseconds, from the medians of the five rounds:

| | The second change, from today's request | The whole reply for the request written again | Difference |
| --- | --- | --- | --- |
| 18 about desks, middle | 646 | 1,030 | 401 |
| 18 about desks, slowest | 864 | 1,363 | 565 |
| 15 about boxes, middle | 52 | 80 | 28 |
| 15 about boxes, slowest | 81 | 117 | 39 |

- The right column is longer because the written request is searched for a plan first, and the second change starts from a request that is known to have none. It isn't a faster search.
- The slowest single round took 1,177 ms, and 1,704 ms for the request written again.
- Nothing that exists today gets slower, so there is no loss to name. Each question is in `scripts/m172/summary.txt`.

## 5. What isn't shown

- **First unmet obligation: choosing the first change.** The user has to name it. For the six desks between 4 and 29 of the pairs that were tried work, so a guess often fails.
- A request for one value, a query with a choice, and a named sum aren't read, as in the command today. Step M171 reads named sums. The two aren't combined.
- More than two changes.

## 6. How to check it

`lake build Cleap.Tests.M172Tests` computes the replies again and stops if one changes. For the count: `lake build Cleap.Bridge.M172Client`, then `lake build` in `scripts/m172`, and `python3 scripts/m172/run.py ask DIR`, about eight minutes with four processes. `python3 scripts/m172/run.py tables scripts/m172/runs.jsonl scripts/m172/times.jsonl` judges the recorded answers again and prints `summary.txt`.
