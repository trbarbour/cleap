# Report: step M12 (the cases that are left take turns, and shares within the bounds)

24 December 2026 · brief: `doc/TASK-M12.md` (PR 418) · new module: `Cleap/Bridge/M12Trial.lean`; the search is in `M9Cases.lean` · client: `M12Client.lean` · tests: `M12Tests.lean` · trace: `doc/trace/M12.md`

**Status: M12.1 to M12.3 complete. T1 to T6 pass.** Of 50,000 generated systems, 1,304 were open after step M11 and 1,030 are now. No answer and no "no" changed.
- **Near the root:** nothing. `NegTableGen.lean` has one changed constant (F4).
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M12Tests`.
- **What to read first:** finding F1. Of the 1,030 that are open, 918 have no solution, and for 913 of those the guards added up show it. The rule `freeN` checks such sums already.

## 1. What the replies say now

`100 ≤ a + b + c` with each at most 40, open before:

```
has a result: 80, with a = 40, b = 40 and c = 20
```

`1 ≤ a + b`, `30 ≤ c + d`, `30 ≤ e + f`, `e + f + a ≤ 30`, open before. The search begins with `a = 1`, where about 900 cases fail one after the other:

```
has a result: 1, with a = 0, b = 1, c = 30, d = 0, e = 30 and f = 0
```

With caps of 33 the first has no answer. It stays undecided, for the reason that it had.

## 2. The measurement

The three sets of `REPORT-M11`, from the same seeds. "Changed" compares the whole outcome with that of step M11: the numbers of a witness, and every node and place of a certificate. The solver Z3 was run outside this repository.

| | A | B | C | All |
| --- | --- | --- | --- | --- |
| Systems | 20,000 | 20,000 | 10,000 | 50,000 |
| Open after M11 | 542 | 336 | 426 | 1,304 |
| M12.1, each point that is left takes its turn: an answer | 85 | 128 | 37 | 250 |
| M12.2, shares within the bounds: an answer beyond those | 16 | 0 | 8 | 24 |
| Open now | 441 | 208 | 381 | 1,030 |
| Outcomes of M11 that changed | 0 | 0 | 0 | 0 |

Every witness was checked against all its guards. Z3 finds no solution for any of the 17,157 systems that are refuted.

**What is still open (M12.3):**

| Reason | Open after M11 | Open now | With a solution | Without |
| --- | --- | --- | --- | --- |
| Points used up | 484 | 268 | 53 | 215 |
| Too many ways | 339 | 299 | 41 | 258 |
| Still climbing | 294 | 294 | 0 | 294 |
| Three unknowns or more | 187 | 169 | 18 | 151 |
| All | 1,304 | 1,030 | 112 | 918 |

So 274 of the 386 that had an answer have been given one.

**Work (O6).** The budgets, 200 turns for each pass, were fixed before the comparison.

| | Systems | Turns | Points looked at | Empty lists passed | Longest queue |
| --- | --- | --- | --- | --- | --- |
| M12.1 | 694 | 93,098 | 88,701 | 4,397 | 397 |
| M12.2 | 493 | 71,136 | 68,977 | 2,159 | 198 |

- **At most 200 of the points that are left get a list**, since a list takes a turn. One system had 6,300. The results are the same.
- **Leaving out empty lists** changes nothing in M12.1 but the turns, and twice the turns find 259 instead of 250.
- **The earlier lists put in front** give 239 instead of 250, as the brief expected.
- **An append cost a step for each list that was waiting.** The queue is now a front and the lists added since, so it costs one. This serves the older trials too and leaves their results as they were. On the system that I tried, the kernel's time for M12.1 fell from 3.1 to 2.2 s.

**Time in the kernel for a system that stays open.** Six systems of each reason, drawn at random; the median in seconds. One system was timed at a time, on a machine that varies by about a third.

| Reason | Before | Now |
| --- | --- | --- |
| Points used up | 0.8 | 1.8 |
| Too many ways | 1.9 | 4.9 |
| Three unknowns or more | 1.4 | 4.7 |
| Still climbing | 0.4 | 0.4 |

The longest was 11.4 s, before it was 4.4 s. For the first and the third reason the median is of five, because one of each six didn't finish in 25 s, before this step as well as now (F3).

## 3. How the shares are chosen (M12.2)

O4 fixes where the first share begins. It leaves open which of the shares are tried, and in what order. The systems are the 641 that M12.1 leaves open and that have a guard for this pass. All candidates have 200 turns from zero.

| Shares tried for one unknown | Answers |
| --- | --- |
| The first 64 in order | 15 |
| The first 200 in order | 16 |
| At most 3: both ends, one between | 23 |
| **At most 5: both ends, three between (built)** | **24** |
| At most 8, 16 or 64 | 23 |

- **Spreading the shares is what counts**, and the number hardly does. In order, the first share stays at its least.
- **About 64 shares in all** for one guard. 200 give no more.
- **Behind M11's lists** the shares found as many on these systems. On systems of one guard with caps the brief saw them starved, so the pass is its own, as O4 says.
- **Weighted guards:** all 600 systems of `REPORT-M11` section 3 are answered, against 490 with the trial of step M11 alone.

## 4. Findings

**F1. Nearly everything that is refutable and open falls to a sum of guards.** For example, `a + b + 9 ≤ c` and `c + d + 9 ≤ a + b` stay open, and added up they say `d + 18 ≤ 0`. I looked for the fewest guards whose sum, each multiplied by a number, can't hold:

| Reason | Without a solution | Two guards | Three or four | None |
| --- | --- | --- | --- | --- |
| Points used up | 215 | 171 | 44 | 0 |
| Too many ways | 258 | 203 | 54 | 1 |
| Still climbing | 294 | 240 | 53 | 1 |
| Three unknowns or more | 151 | 105 | 43 | 3 |
| All | 918 | 719 | 194 | 5 |

- **This is the common reason that M12.3 asks for**, and it isn't special to the systems that climb.
- **The library has the certificate.** The rule `freeN` of step A3 checks a list of multipliers. I ran its two proposers on the guards of these systems: the one for pairs, which the search uses, proposes a valid sum for 719, and Fourier–Motzkin elimination for 913.
- **So "open" here means open for the rule `guardsClash` alone.** A table that enables `freeN` too can say "no result" for the 719. Without it, the reply names `freeN` as a rule that would answer (M9.4). `gap` and `gapSum` of `M12Client` are one system with the two tables.
- **For P3 of `REPORT-M11`:** of the 151 systems that would need a certificate for three unknowns, 148 need only a sum.

**F2. M12.1 finds more than the brief expected.** It gives 250 answers to the 694 systems with points left over. The brief had 55 for 205, about a quarter, and this is over a third. 340 of them have an answer.

**F3. A point where the climb doesn't end costs about half a second in the kernel**, against 10 ms for another point. The climb takes its 200 steps, and only then is a cycle looked for, which takes a fifth as long. 25 of the 1,304 systems have 50 such points or more in the search. I estimate a minute or more for a reply about one of those, before this step too.

**F4. A reply about many open cases ended in an error of Lean's.** `#logic_neg_show` reads a reply with a recursion depth of 4,096, and for `a + b + 9 ≤ c` with `c + d + 9 ≤ a + b`, which leaves 1,801 cases open, 7,000 isn't enough. I found the same on `main` before this step. The depth is 16,384 now. The reply is:

```
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (1801 cases left open)
beside the table: the rule freeN, which is not in the table, finds no result at this input
```

## 5. Choices made, and disagreements

- **When M12.2 runs:** where the search met a guard whose lack can be shared within the bounds. O2 can also be read as "where the system has such a guard". Those are 641 systems instead of 493, and the 148 more give no answer.
- **O6, the queue:** I changed how it is kept, for all trials, as said above.
- **What a trial proposes** is now worked out from the guard that stopped a case, by the trial, instead of beside each case. `Look.stuck` carries the guard and the numbers. No outcome depends on it.
- **T2 and the turns.** For the system of T2, step M11 runs no trial, since no guard has too many ways or pushes up three. The test says in addition that as one list the points that are left use up 200 turns.
- **The brief's two sample figures** (55 of 205, and 300 of 300) are from other seeds, so they aren't compared here.

## 6. Replies that changed

| Where | Before | Now |
| --- | --- | --- |
| `M11Client.three` at 100 and 40 | undecided | a result, with `a = 40`, `b = 40` and `c = 20` |
| `M10Client.part` at 1000, 505 and 505 | undecided | a result, with `a = 505` and `b = 495` |

`M10Tests` now uses 1000 with bounds of 499, which has no answer, for its test of a reply that stays open.

## 7. Proposals

| # | Proposal |
| --- | --- |
| P1 | **Let the search look for a sum of two guards** where it would leave a case open, as a leaf of the tree with its multipliers. The check is one line of arithmetic, and `freeN` has the proof for a whole system. It would refute at least 719 of the 1,030. The bounds reached in a case could be guards too, so it may do more inside a split. |
| P2 | Until then, tell users to enable `freeN` beside `guardsClash`. It needs no code. |
| P3 | Look for a cycle before the climb (F3). Where there is one, that saves the 200 steps. It changes which certificate is given where both a clash and a cycle exist, so it would have to be measured. |
| P4 | No certificate for three unknowns (F1). |
