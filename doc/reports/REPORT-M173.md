# Report: step M173 (go on past a condition on remainders, only to refute)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1314.md`, M173 (PR 1379) · base: main 5a3df3da925f27308e7ec899c02aec2e32423e3e, Lean 4.36.0 · theory: `Cleap/Bridge/M173Refute.lean` · tests: `Cleap/Tests/M173Tests.lean` · measurement: `scripts/m173` · trace: `doc/trace/M173.md`

**Going on works, and it isn't the best way to get there. Past the condition on remainders the search finds 21,006 of the 21,008 missed answers, each with a derivation that the kernel takes. But step M30's first question alone, "is there one sum of rows
that can't hold?", finds all 21,008, in a quarter of the time and with one line for each. After a quick look for a solution it takes less than half of today's time where there is a solution. That is the one to try further, not the longer chain.**

- **The target (half, 10,504) is met** by every way that was tried. All these answers were known to step M30's finder and to the search of `#logic_neg_find` already. **None is new to the library**; they are new for step M53's search.
- **The ceiling of 10% where there is a solution** isn't met by going on alone, which doubles the time (1.98). With the quick look first it is met in step M169's sets (0.70), **but not on the held-out set** (1.66).
- **The one sum after the quick look (`look, sum`) meets both everywhere**: 0.46 and, held out, 0.84. On everything together it takes 0.96 of today's time in the old sets and 1.71 in the held-out one, where it finds nearly three times as many contradictions.
- **It loses something:** 148 contradictions in whole numbers only that step M53 shows. Asking step M53 first (`look, both`) keeps them, by a theorem, and takes 0.64; on the held-out set 1.11, so just over the ceiling.
- **No request loses 100 ms.** The largest loss of all is 28 ms, by the command's finder on the held-out set. The largest of `look, sum` is 0.10 ms.

No rule, table, command or default is changed.

## 1. What was built

What has no solution without the condition on remainders has none with it. So from the rows where step M53 stopped, with the unknown still in them, all unknowns are taken out by plain sums of an upper and a lower bound, the first unknown too.

| Theorem or type | What it says |
| --- | --- |
| **`refute`** | its answer is a checked derivation or a reason to stop. There is no reply with a solution and none that says "there may be one", so nothing exact can be read from this path |
| `Made` | a row can't be written without the sum that gives it |
| `lift`, `Good.back` | a derivation about the rows of a link, or at the end of step M53's chain, becomes one about the original rows, which step M23's check accepts |
| **`onward_keeps`** | no contradiction of step M53 is lost |
| **`onward_none`, `joined_none`** | a derivation rules out every solution of the original rows |
| `settled_right`, `seen_right` | where the search stops because all rows hold at 0, or because a solution was seen, no derivation could exist |
| `oneSum`, `joined`, `joined_keeps` | step M30's first question alone; the same after step M53, with nothing lost |

| Design choice | Instead of | Why |
| --- | --- | --- |
| A separate function with its own type of answer | a flag in step M53's search | the review wants the exact relation untouched for all other uses |
| Leave the condition out | carry it as a remainder of the sum | the brief's weaker system; what this loses is counted below |
| The derivation goes back link by link | sums of the original rows from the start | a link needs only its own rows, and nothing is written for a search that finds nothing |
| The cheapest unknown next, implied rows out (`tidy`) | the given order (`plain`) | `plain` meets the limit of 200 rows in 1,814 candidates, `tidy` in 2 |
| `sum` as a way of its own | only comparing with whole finders | added after the trial, when the finders found every candidate as one line. The protocol says so |

## 2. The cases of the brief

All of this is run by the kernel.

| Case | Test |
| --- | --- |
| step M53 stops at a condition, both orders go on and find it | `past` |
| the first unknown, last | `last_unknown` |
| what step M53 shows beside a condition stays | `kept` |
| one sum finds it too | `one_sum` |
| **adverse:** no solution in whole numbers only | `lost_parity`: it stays unfound, with the reason `settled` |
| **adverse:** a solution exists | `solvable` |
| **adverse:** no solution, and the quick look sees none | `none_seen` |
| **adverse:** the limits; a row about fewer unknowns | `limits`, `narrow` |
| **adverse:** a derivation with a changed number | `tampered` |
| **an importing client:** the original term has no value, from this derivation alone | `client` |

## 3. Recoveries, duplicates and stops

The rows of every moment of step M169's kind `edit`, 76,211 in ten sets, and a set that no trial had used, `strange`, 8,500. **What is true is said by Z3**, outside the kernel; solutions are checked.

| Found, each with a checked derivation | `fresh`, today | `plain` | **`tidy`** | `direct` | `m30` | `bounded` | **`sum`** | **`look, both`** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **21,008 candidates** | 0 | 19,194 | **21,006** | 21,006 | 21,008 | 21,008 | **21,008** | **21,008** |
| 1,476 where all but the first unknown was out | 0 | 1,466 | 1,466 | 1,476 | 1,476 | 1,476 | 1,476 | 1,476 |
| 35 where step M53 meets the limit of rows | 0 | 0 | 0 | 35 | 35 | 35 | 35 | 35 |
| 27,151 that step M53 shows, none in fractions | 27,151 | 27,151 | 27,151 | 27,151 | 27,151 | 27,151 | 27,151 | 27,151 |
| 148 that step M53 shows, in whole numbers only | 148 | 148 | 148 | 85 | 148 | 148 | **0** | 148 |
| **569 controls**, in whole numbers only | 0 | 214 | 269 | 240 | 569 | 569 | **0** | 0 |
| **`strange`: 3,654 candidates** | 0 | 3,142 | 3,639 | 3,643 | 3,654 | 3,654 | 3,654 | 3,654 |
| `strange`: 189 controls | 0 | 39 | 56 | 46 | 189 | 189 | 0 | 0 |

- **Duplicates: all of them.** Each of the 21,006 is found by M30 and by the command's finder too. None by the new search alone.
- **The kernel** was given each derivation of `tidy` and of `sum` for a candidate, 21,006 and 21,008, and takes every one. Tried on rows that 0 solves, it takes none.
- **Going on finds about half of the controls** (269), because a sum is divided and its constant rounded up.
- **Stops of `tidy`** where it goes on in vain: with a solution, "all rows hold at 0" in 25,604 and the limit of rows in 63; step M53's own limit in 95. Without one: 2 candidates at the limit of rows.
- **Rows:** `plain` makes 1.8 million in 36,164 requests. `tidy` makes 657,111 and leaves 317,789 of them out.
- **Size:** `tidy` writes 3.7 lines on average, 18 at most. M30 and `sum` always write one. No number has more than 62 bits.

## 4. Time

µs for a request on average, third run. The median of five, ways in turn, derivation and check inside the time.

| | `fresh` | `tidy` | `m30` | `bounded` | `sum` | `look, fresh` | `look, tidy` | `look, m30` | `look, bounded` | **`look, sum`** | **`look, both`** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| with a solution, 25,762 | 5.6 | 11.1 | 54.0 | 115.6 | 6.6 | 1.9 | 3.9 | 15.1 | 32.0 | **2.6** | **3.6** |
| without, 50,449 | 11.3 | 30.9 | 13.6 | 22.0 | 10.7 | 13.2 | 32.5 | 15.1 | 23.2 | **12.3** | **18.7** |
| of these the candidates | 4.2 | 49.2 | 13.2 | 21.5 | 12.2 | 6.2 | 50.5 | 14.7 | 22.6 | 13.8 | 18.3 |
| all | 9.4 | 24.2 | 27.3 | 53.6 | 9.3 | 9.4 | 22.9 | 15.1 | 26.2 | **9.0** | **13.6** |
| `strange`: with a solution | 5.1 | 20.9 | 324.4 | 869.0 | 10.9 | 2.4 | 8.5 | 73.6 | 250.4 | 4.3 | 5.7 |
| `strange`: all | 6.8 | 48.5 | 110.7 | 278.9 | 12.4 | 7.5 | 45.8 | 37.4 | 96.4 | 11.7 | 14.9 |

Small objects, all requests of the ten sets, on average: `fresh` 561, `tidy` 971, `m30` 1,573, `bounded` 2,626, `sum` 478, `look, sum` 424, `look, both` 726.

**These are the third and fourth run.** In the first two, step M53's ways and the longer chain were timed without the check of their derivation, against the protocol: their type has a proof that the check accepts, and a compiled proof does no work. The review
of the pull request found it. With the check they take up to 8% longer in the groups of this table where a derivation is found. The answers are the same, and so is every verdict.

- **The quick look pays for everything.** Three passes see a solution in 84% of the requests that have one (74% in `strange`). It also makes today's search faster there. **Against `look, fresh` going on still costs 2.1 times as much**, so T2 for `look, tidy` is met by the look, not by the search.
- **The finders are slow where there is a solution**, because they look for a contradiction in whole numbers and for a point. `sum` leaves both out. This, not the elimination, is what makes M30 dear.

**Tails, requests with a solution, against `fresh`.** Percentiles of the ratio, then the largest loss in µs:

| | median | 95% | 99% | largest | loss | `strange`: 95% | 99% | loss |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `tidy` | 1.02 | 8.1 | 17.5 | 192 | 1,150 | 17.9 | 30.5 | 498 |
| `look, tidy` | 0.16 | 3.1 | 12.7 | 191 | 1,150 | 10.3 | 27.5 | 511 |
| `m30` | 1.90 | 53.1 | 103.8 | 403 | 1,906 | 211.6 | 348.0 | 7,920 |
| `look, m30` | 0.18 | 18.6 | 69.6 | 408 | 1,312 | 124.0 | 228.0 | 4,514 |
| `look, bounded` | 0.16 | 26.7 | 158.1 | 1,272 | 4,782 | 455.0 | 1,030.8 | 28,307 |
| **`look, sum`** | 0.17 | 2.9 | 5.7 | 16.1 | 77 | 5.3 | 8.4 | 51 |
| **`look, both`** | 0.16 | 4.0 | 7.0 | 14.2 | 87 | 6.5 | 9.7 | 57 |

Over all requests the largest loss of `tidy` is 5.2 ms, and 8.9 ms in `strange`; that of `look, sum` 0.10 and 0.07 ms. **The gains** are at most 0.18 ms for any way, where step M53's rows grow. All ways are in `recorded/summary.txt`.

## 5. The rules fixed before

Third run; the fourth gives the same verdicts, and so did the first two.

| Rule | Ten sets | `strange`, held out |
| --- | --- | --- |
| **T1**, at least half of the candidates | met by all five, 21,006 or 21,008 | met by all five, 3,639 or 3,654 of 3,654 |
| **T2**, at most 1.10 where there is a solution | `look, tidy` 0.70, `look, sum` 0.46, `look, both` 0.64: met. **Not met:** `tidy` 1.98, `sum` 1.18 | `look, sum` 0.84: met. **Not met:** `tidy` 4.08, `look, tidy` 1.66, `sum` 2.13, `look, both` 1.11 |
| T3, `look, tidy` at most 1.10 of `look, fresh` | **not met**, 2.13 | **not met**, 3.49 |
| T4, no loss of 100 ms | met | met |
| T5, at most 64 bits | met, 62 | met, 33 |
| T6, `look, tidy` finds 99% of what M30 finds | met, 50,051 of 50,449 | **not met**, 5,832 of 5,981 |
| T6, and takes no longer than `look, m30` | **not met**, 1.52 | **not met**, 1.22 |
| **T7, the choice** | **`look, sum`**, 0.96 of `fresh` on everything; `look, both` 1.45, `look, tidy` 2.44. `look, m30` and `look, bounded` don't meet T2 | the same |
| T8, nothing of step M53 lost | `look, tidy`, `look, both`, M30: met. **`look, sum` loses 148** | **`look, sum` loses 11** |
| R0, the same answers, work and objects | met | met |
| R0, ratios within 0.05 | **not met** by 1 of 88 over all sets, 0.064, `look, tidy` against `look, fresh` in `drawn` | |

In single sets `look, tidy` breaks the ceiling of T2 in `fresh` (1.88), `held` (1.95) and `coarse` (1.35).

**The trial chose the ways and their settings**, among them `sum` and the three passes, on about 1,270 requests of four old sets. `strange` was run for the first time after the rules were committed.

## 6. What this suggests

- **P1. Don't build the longer chain into anything.** It is correct and finds what it was meant to find, but everything it finds is found faster by one sum. It stays as a study.
- **P2. For experiments that only want "no solution": the quick look, then step M30's first question** (`look, sum`). It is the only one that meets T1, T2 and T4 everywhere.
- **P3. Where nothing of today's answers may be lost: `look, both`.** The held-out set puts it at 1.11, just over the ceiling.
- **P4. A next step could be the quick look before M30's finder.** `look, m30` takes 0.55 of the time of `m30` here and loses no contradiction, by `seen_right`. The finder also gives a point, so for a command the solution that was seen has to be handed on.
  Whether a command should do it is a new question for Tim, after a measurement of the command itself.

## 7. Checks, and what is open

**Commands:** `lake build Cleap.Tests.M173Tests`; `scripts/m173/run.sh DIR` (4 minutes after `lake build`, more the first time, for Z3); `scripts/m173/evidence.py scripts/m173/recorded` reads the recorded run again. `scripts/m173/candidates.py DIR`, then in
`scripts/m173` `M173=DIR/candidates.old lake lean Replay.lean`, gives the derivations to the kernel (several minutes for each of the two files). `recorded` has every answer, time and number of objects of the third run for each request and what Z3 says; `summary.txt` with the comparison
of both, `second.txt` for the fourth, `replay.txt` for the kernel.

- **First unmet obligation:** nothing proves that one of these ways finds every contradiction in fractions when no limit is met. The theorems say only that what is found is right. `sum` missed none of the 55,450 requests of that kind here, which is an observation.
- **Outside the kernel:** the truth is Z3's. The number of candidates depends on it, the number of derivations doesn't.
- **The limits differ in kind:** step M53 and the sums have a limit of 200 rows, M30 one of pivots, facts and rounds. The table compares ways with their usual limits, not equal work.
- The requests are generated, and small: `strange`, the largest, begins with 3 to 7 unknowns and 6 to 12 rows.
