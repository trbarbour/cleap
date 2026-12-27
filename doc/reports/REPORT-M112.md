# Report: step M112 (a cheaper check of a long derivation)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M112 (PR 976) · base: main aa683e36, Lean 4.36.0 · theory: `Cleap/Bridge/M112Store.lean` · tests: `M112Tests.lean` · measurement: `scripts/m112` · trace: `doc/trace/M112.md`

**With the lines in a balanced tree, the kernel checks a derivation of 200 lines two and a half to five times faster, and one of 700 lines six to thirteen times, where lines name lines far from the start. The answer is the same in every case, and that is proved. The derivations that we have today are too short to gain.**

- **Short derivations lose about 5%.** In the ordinary sets a derivation has 1 to 9 lines, mostly one or two, and a check mostly takes 3 to 5 ms.
- **The tree is best built by the kernel.** Putting it into the evidence saves nothing: its numbers have to be checked.
- **A list with the latest line first is the simplest.** It costs short derivations nothing and is the fastest where each line names its neighbour. Where lines name lines anywhere, it is no better than today's check.

I would keep today's check, and take `checkTree` when derivations of 50 lines or more come up. No rule, table, command or default is changed.

## 1. The ways, and what is proved

Step M23's check finds line i by walking through i lines, so a derivation of n lines takes up to n² steps.

| | How a line is found | Proved |
| --- | --- | --- |
| `check` | walk through the list of all lines | step M23 |
| `checkTree` | the kernel makes a balanced tree from the list | `checkTree_eq`: equal to `check` |
| `checkGiven` | the evidence is a tree. The numbers in it are checked first | `checkGiven_eq`: any answer is that of `check` for the tree's list. `given_of`: there is an answer for every tree made from a list |
| `checkNear` | the earlier lines, the latest first | `checkNear_eq`: equal to `check` |

**Equal means the same first refusal, for the same reason,** for every system and derivation, also where a line, a row or an unknown is out of range. So soundness and step M48's messages carry over.

`M112Tests` has the kernel run all four on 15 derivations: a shared diamond, malformed lines that nothing uses, lines named too early, numbers out of range, two wrong lines, and wrong ends.

**A tree with wrong numbers gets no answer.** Without the test of the numbers such a tree would refuse a right derivation with a false reason (`numbers`).

## 2. Short derivations

`scripts/m112/PROTOCOL.md` was fixed before the counted run. The requests are step M88's: two small sets, and every fifth request of the four large ones. The time is the kernel's, for all that the check builds, median of three runs. The ratio is to today's check.

| Set, whose derivation | Derivations | Lines | Today, ms | `checkTree` | `checkGiven` | `checkNear` |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| `fresh`, the finder's | 242 | 1 to 7 | 872 | 1.05 | 1.07 | 1.00 |
| `fresh`, carried back | 135 | 1 to 6 | 631 | 1.05 | 1.08 | 0.99 |
| `wide`, the finder's | 219 | 1 to 3 | 823 | 1.04 | 1.06 | 1.00 |
| `wide`, carried back | 58 | 1 to 5 | 279 | 1.05 | 1.07 | 0.98 |
| `m45`, the finder's | 520 | 1 to 9 | 1,916 | 1.05 | 1.07 | 1.00 |
| `m45`, carried back | 271 | 1 to 5 | 1,226 | 1.05 | 1.08 | 0.99 |
| `thousands`, the finder's | 109 | 1 to 5 | 454 | 1.03 | 1.04 | 0.98 |
| `doubled`, carried back | 10 | 5 to 8 | 525 | 0.98 | 0.98 | 0.95 |

The largest single ratios are 1.16 for `checkTree`, 1.41 for `checkGiven` and 1.27 for `checkNear`. Three groups of 1 to 10 derivations are left out here and are in the output of `run.sh`: `known` with 2 and 1, `thousands` carried back with 4. So is `doubled` from the finder, where all are within 1%.

## 3. Long derivations

Made for this step, over two rows and three unknowns, with small numbers. In ms:

| Lines | What a line names | Today | `checkTree` | `checkGiven` | `checkNear` |
| ---: | --- | ---: | ---: | ---: | ---: |
| 24 | the line before | 22 | 16 | 17 | 12 |
| 48 | the line before | 55 | 33 | 37 | 22 |
| 200 | the line before | 845 | 169 | 190 | 97 |
| 200 | that and the first line | 866 | 198 | 220 | 166 |
| 200 | two lines anywhere | 516 | 200 | 200 | 552 |
| 200 | the first two lines | 79 | 76 | 75 | 157 |
| 200 | no line | 50 | 52 | 48 | 39 |
| 700 | the line before | 10,564 | 789 | 894 | 400 |
| 700 | that and the first line | 10,464 | 883 | 1,040 | 1,017 |
| 700 | two lines anywhere | 4,896 | 780 | 904 | 6,670 |
| 700 | the first two lines | 321 | 340 | 308 | 1,297 |
| 700 | no line | 244 | 234 | 190 | 150 |

By the protocol's rule a check is worth proposing if the short sets cost at most a tenth more, and the time halves for the first three shapes from 200 lines on. `checkTree` and `checkGiven` meet it. `checkNear` doesn't, because of lines named anywhere.

Writing the evidence down, as a list or with its tree, took less than a millisecond at every size.

## 4. Status

| Claim | Status |
| --- | --- |
| The same answer as `check`, for all four ways | proved, axioms `propext` and `Quot.sound` |
| The times | measured on one machine, with made derivations for all lengths above 9 |
| That the tree's depth is the number of binary digits of the length | checked up to 40 lines |

**First unmet obligation:** a real derivation of 50 lines or more. None of the sets has one. Whether real ones name near or far lines decides between `checkTree` and `checkNear`.

**What isn't faster:** the rows of the request are still found by walking, and a derivation written as a long list has to be elaborated first. Neither was measured.

## 5. How to run it

```
lake build && scripts/m112/run.sh /tmp/m112
```

It takes about five minutes on an idle machine.
