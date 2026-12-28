# Report on step M166: rows made from the guards without their zeros

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M166 (PR 1314). Base: be9e3a710e05983cd126d2d6187236abf04083e6. Theory and commands: `Cleap/Bridge/M166Guards.lean`. Tests: `M166Tests.lean`. Trace: `doc/trace/M166.md`. Measurement and plan: `scripts/m166`. **No public command, limit, default or form of evidence changes.**

**Adopted** by Tim on 28 December 2026 without the rule: `#logic_neg_confirm` has this check since [step M166A](REPORT-M166A.md). The theory is in `Cleap/Bridge/M166Rows.lean` now. Below, "today" is the time before.

## 1. Result

**The kernel can make a guard's row without zeros from the guard itself, and it is proved to be today's row with the zeros left out.** This takes 29 to 69% less time than making today's row and packing it. The packed check of steps M150 and M159 becomes 12 to 28% faster on bakeries and exams, and 13 to 52% faster on dense evidence.

- **With step M159's rule**, a whole confirmation takes 3 to 15% less time than with today's rows packed, on five requests from 45 lines on, and 22 to 28% less than today's command. Short evidence takes 4% less than today.
- **Without the rule**, always packing now pays on dense evidence too: 62 dense requests together take 22% less time than today, and none is 100 ms slower at the median. Step M159 needed the rule because always packing was up to 31% slower there. The price is that 8 of 685 requests, all but one small and dense, need up to 3.7% more heartbeats than today (section 4).

| Condition of the plan | Result |
| --- | --- |
| 1. The same message, theorem and axioms | everywhere; the run would have ended at a difference |
| 2. At most 0.95 of `picked` on each bakery and exam from 45 lines on | 4 of 5: 0.85 to 0.92. **`bakery-45` misses it with 0.97** |
| 2. At most 1.02 on 623 short ones together | 0.968 of `picked`, 0.962 of today |
| 3. On dense evidence `made` at most 100 ms over `packed` | `made` is faster on all five, 0.48 to 0.87 |
| 4. No more memory than `picked` | less or equal on all three |
| 5. Losses over 100 ms are named | section 3 |

**Recommendation.** If `#logic_neg_confirm` changes, use these rows and **no rule** (`#m166_always`). Then there is one check for derivations, no look at the evidence, and none of the special cases that step M165 found in the look. Its one loss is at a limit that is within 3.7% of what a small dense request needs, which is a few thousand of Lean's 200,000. If no such loss is acceptable, use the rule with step M165's uncounted look and these rows. Either changes a public command, so it is Tim's decision.

## 2. What was built

- `gather` puts the terms of a guard at their places, adds up the terms of one place, and leaves out what becomes zero. Public positions, from the width on, are passed over. **`gather_eq`: this is today's row, packed**, for any list of terms: a variable twice, terms that cancel, any order, any width.
- `atomThin` gives one row for an inequality and two for an equation, the second with every sign changed (`atomThin_eq`). `thinRows` does it for all guards of a body (`thinRows_eq`).
- `rowCheck` is step M150's packed check on such rows. **It is equal to today's `check`**, with the same first wrong line and reason (`checkGuardRows_eq`, `checkValueRows_eq`). The equation of a requested value gives two rows, which are still made as today.
- `confirmRows` and `confirmRowsAny` are equal to step M19's checks, by `propext` and `Quot.sound`. So the user's theorem has the same type.
- `#m166_confirm` packs by step M159's rule. `#m166_always` has no rule.

`M166Tests` shows by the kernel: a position twice and out of order, terms that cancel, a zero coefficient, widths 0 to 4, public positions, both signs. It runs through all 22,621 lists of up to four terms over three positions with coefficients from -1 to 2. Then it compares the rows of five whole requests, and three commands on right and wrong evidence, for one value and for every value, with rows of the wrong width and with checks that stop.

## 3. Times

Medians of five rounds in ms, under Lean's ordinary limits, on a machine that did nothing else. `picked` is `#m159_picked`, `rows` is `#m166_confirm`. The parts `packed` and `made` are the two checks without the rule. All rounds are in the `.tsv` files, and more tables in `recorded.txt`.

| Whole command | Lines | today | `picked` | `rows` | to today | to `picked` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `bakery-28` | 29 | 539 | 425 | 336 | 0.62 | 0.79 |
| `bakery-45` | 46 | 1,751 | 1,365 | 1,324 | 0.76 | 0.97 |
| `bakery-70` | 71 | 4,055 | 3,421 | 3,111 | 0.77 | 0.91 |
| `bakery-91` | 92 | 6,934 | 5,822 | 5,282 | 0.76 | 0.91 |
| `exams-5` | 25 | 474 | 424 | 379 | 0.80 | 0.89 |
| `exams-7` | 61 | 2,809 | 2,355 | 2,010 | 0.72 | 0.85 |
| `exams-9` | 113 | 9,451 | 8,013 | 7,388 | 0.78 | 0.92 |
| `dense-24-10` | 20 | 336 | 359 | 380 | 1.13 | 1.06 |
| `dense-48-100` | 20 | 1,956 | 2,029 | 2,026 | 1.04 | 1.00 |
| `dense-64-50` | 20 | 2,279 | 2,034 | 2,202 | 0.97 | 1.08 |
| `dense-72-90` | 20 | 3,844 | 3,696 | 3,769 | 0.98 | 1.02 |
| `dense-80-35` | 20 | 2,699 | 2,765 | 2,593 | 0.96 | 0.94 |

| The kernel's check | today | `packed` | `made` | `made` to `packed` | `made` to today | Making all rows, today's packed | new | ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `bakery-28` | 347 | 248 | 202 | 0.81 | 0.58 | 164 | 117 | 0.71 |
| `bakery-45` | 885 | 598 | 430 | 0.72 | 0.49 | 310 | 212 | 0.68 |
| `bakery-70` | 1,856 | 1,121 | 904 | 0.81 | 0.49 | 801 | 490 | 0.61 |
| `bakery-91` | 3,111 | 1,914 | 1,413 | 0.74 | 0.45 | 1,316 | 761 | 0.58 |
| `exams-5` | 322 | 278 | 212 | 0.76 | 0.66 | 150 | 104 | 0.70 |
| `exams-7` | 1,777 | 1,312 | 1,110 | 0.85 | 0.62 | 685 | 383 | 0.56 |
| `exams-9` | 5,872 | 4,480 | 3,937 | 0.88 | 0.67 | 1,943 | 979 | 0.50 |
| `dense-24-10` | 216 | 223 | 194 | 0.87 | 0.90 | 113 | 78 | 0.69 |
| `dense-48-100` | 1,798 | 1,980 | 1,087 | 0.55 | 0.60 | 1,499 | 561 | 0.37 |
| `dense-64-50` | 1,786 | 1,991 | 1,122 | 0.56 | 0.63 | 1,312 | 530 | 0.40 |
| `dense-72-90` | 3,212 | 3,468 | 1,650 | 0.48 | 0.51 | 2,742 | 854 | 0.31 |
| `dense-80-35` | 2,149 | 2,293 | 1,334 | 0.58 | 0.62 | 1,839 | 703 | 0.38 |

- On `bakery-45` the check becomes faster as on the others, 0.72 to 0.80. The whole command gains 3%, since most of it elaborates the evidence, and medians scatter by several hundredths (step M165).
- **Losses over 100 ms at the median:** `dense-64-50`, +168 ms on 2,034 against `picked`. The rule runs today's check in both, so that is scatter.
- Wrong lines ran once each. More than 100 ms slower were, with line 0 wrong, `bakery-45` +100 and `bakery-91` +356 against today (+117 against `picked`), and with the last line wrong, `bakery-70` +205 against `picked` and `dense-48-100` +187 against today. A small part of the first is real: every line is packed before the first is checked, which step M165 timed as 20 to 73 ms. The dense one runs today's check.

**A guard that is named again.** More lines that repeat a row of the request were added to three requests. The time for each of 128 more lines, in µs:

| Request | which row | today | `packed` | `made` |
| --- | --- | ---: | ---: | ---: |
| `bakery-45` | always row 0 | 300 | 1,004 | 631 |
| `bakery-45` | the rows in turn | 2,839 | 1,685 | 665 |
| `exams-6` | always row 0 | 120 | 471 | 458 |
| `exams-6` | the rows in turn | 1,304 | 1,425 | 585 |
| `dense-24-35` | always row 0 | 487 | 305 | 531 |
| `dense-24-35` | the rows in turn | 713 | 728 | 845 |

These hold the packing of the added line too, and scatter by some hundred µs. **Naming the same guard again costs little in every way**: the kernel remembers the row that it has computed for a guard. So no table of rows is needed, and each row is in effect made once.

**Peak memory**, median of three processes, above a process that only declares the request: `bakery-91` 660 MiB today, 419 `picked`, 340 `rows`; `exams-9` 1,228, 938, 828; `dense-80-35` 406, 405, 404.

## 4. Without the rule

**This part was added while the counted run was going on**, after its dense controls had shown `made` at 0.5 to 0.9 of today's check. Its conditions were written before its own run (`PROTOCOL.md`, "Without the rule"). `#m166_always` packs every derivation and is compared with `#logic_neg_confirm`: 62 dense requests and ones that fill up with five rounds, 623 short ones with three. On bakeries and exams it does what `rows` does.

| Whole command | today, sum of medians | `always` | ratio | medians, from and to |
| --- | ---: | ---: | ---: | ---: |
| 62 dense and filling | 61,365 | 47,698 | **0.777** | 0.56 to 1.08 |
| 623 short | 26,165 | 25,179 | **0.962** | 0.61 to 1.50, at most 32 ms slower |

- The gain grows with the width: 0.56 to 0.65 on the widest full ones, about 1 below 12 unknowns. The largest loss at the median is 80 ms, on `fill-80-19` (1,322 ms).
- **One condition fails: no request should need more heartbeats than today.** Eight do. Seven dense ones over 6 to 12 unknowns need 9 to 83 units more (up to 3.7% of 2,260), and one short one 2 units more of 276. All wide ones need less, down to 0.63. So under a `maxHeartbeats` that a user has set within that margin, evidence of this kind would stop that is accepted today. At Lean's 200,000 none is near.
- With the last line wrong, one run each, four are over 100 ms slower: `dense-20-45` +319, `fill-72-17` +279, `dense-40-45` +255, `dense-40-15` +146; with line 0 wrong `dense-64-25` +102. All 62 together take 0.85 and 0.98 of today's time there. I didn't repeat these single runs.
- The smallest `maxRecDepth` is the same for all four commands, on nine requests of every kind (`depth.tsv`).
- The words, theorem and axioms are the same in all.

## 5. Commands and checks

    LAKE_ARTIFACT_CACHE=false scripts/m166/run.sh DIR      # about two hours, on an idle machine
    python3 -B scripts/m166/summary.py                     # the tables, from the .tsv files

Done here on the base above: the whole build (3,492 jobs, no warning), `lake test`, `coverage`, `inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py` and `mypy --strict` on `summary.py`. Left to CI: the self-tests of the checks (`scripts/test-checks.sh`), the second kernel and the combined build with current `main`. The module imports nothing of step M165.

## 6. First unmet obligation

**Elaborating the evidence is now the largest part of a long confirmation**, up to three quarters of it on the bakeries. Only another form of evidence makes that shorter. In the check itself, every line is packed before the first one is looked at, which costs time only where an early line is wrong.
