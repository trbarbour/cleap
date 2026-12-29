# Report: step REP153 (tight starts for a shorter family)

29 December 2026 · Claude for Timothy Barbour · Brief REP153 in `doc/TASK-LEAN-AFTER-1314.md` (PR 1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` (`main` with #1375) · Scripts `scripts/rep153/` · Trace [REP153](../trace/REP153.md)

## 1. Answer

**No shorter list was found. The upper bound stays at 1,988 tails, or 6,427 orders** (step REP142, `best_count`). The lower bound is 1,960 tails, or 6,399 orders.

* **Keeping the start is what helps.** Released starts end near 2,220 tails, and fixed ones near 2,050 with the same work.
* **The known list is a strong end point of its start.** Two of 48 new seeds, with a few exchanges, led to lists of 1,988 tails again: one is step REP142's list itself, and the other differs in one tail.
* **Two other starts reach 1,994 tails**, step REP90's number. These lists are far from the known one.
* **Three seeds are too few to judge a start.** The plan chose its starts that way, and it passed over the best one.

These are results of a search. They don't say that there is no shorter list.

## 2. Control

Step REP142's list passes `scripts/rep142/check.py`: 1,988 different tails, the empty one among them, and all 13,699 demands are served. Lean checks the same in `Cleap/Tests/REP142Best.lean`. A list with one tail taken out is refused.

## 3. The plan, and why there was a second one

Three parts, each without one field, are tight tables from the start. Up to the mirror image 59 triples of tables fit together. A run has 10 million steps and one seed. All budgets are steps, so a run can be repeated exactly; one was, with the same list.

| Stage | Runs | Shortest lists |
| --- | ---: | --- |
| 1. All 59 starts in three ways, seeds 1 to 3 | 531 | 2,005, 2,009, 2,011 |
| 2. The 8 starts that were best in stage 1, fixed, seeds 4 to 51 | 384 | 1,994, 1,998, 1,999, 1,999 |
| 3. Exchanges on the 100 shortest lists: 5,000 parts of 8 to 20 tails | 100 | 1,994, 1,997, 1,997, 1,997 |
| 4. Exchanges on the 5 shortest, three seeds: 40,000 parts of 10 to 25 tails | 15 | 1,994, 1,997 |
| *Outside of the plan:* step REP142's start, fixed, seeds 4 to 51 | 48 | 1,989, 1,992, 1,994, 2,001 |
| *Outside of the plan:* exchanges on the first three of these, as in stage 3 | 4 | 1,988, 1,988, 1,988, 1,994 |
| 5. The 50 other starts, fixed, seeds 4 to 19 | 800 | 1,998, 2,000, 2,005 |
| 6. The one start of these with 2,000 or fewer, seeds 20 to 51 | 32 | 1,994, 1,995, 2,000 |
| 7. Exchanges on the 40 shortest lists of stages 5 and 6 | 40 | 1,994, 1,994, 1,995, 1,996 |
| *Outside of the plans:* five starts with the same table in all three parts, seeds 20 to 51 | 160 | 2,002, 2,003, 2,004 |
| *Outside of the plans:* exchanges on the first four of these | 4 | 2,001, 2,002, 2,002, 2,002 |

`plan.py` has the stages 1 to 4 and was committed before they ran. Step REP142's start wasn't chosen for stage 2, because its first three seeds gave only 2,065, 2,025 and 2,026. The 48 extra seeds showed that this was wrong. So `again.py` fixed the stages 5 to 7 for the starts that still had only three seeds. It was committed before its runs too. The last 160 runs test a pattern seen in the results (section 5).

No exchange of up to four tails was tried one by one, since step REP142 did all of these for its list.

## 4. Fixed and released starts

Stage 1, 177 runs for each way, with the same starts, seeds and steps:

| Way | Shortest | Quarter | Middle | Longest |
| --- | ---: | ---: | ---: | ---: |
| Fixed | 2,005 | 2,032 | 2,052 | 2,144 |
| Released after half of the steps | 2,005 | 2,039 | 2,070 | 2,156 |
| Released from the first step | 2,179 | 2,214 | 2,221 | 2,243 |

For each of the 59 starts the best fixed run is shorter than the best released one. Released after half, one start got shorter than fixed, 12 were equal and 46 longer. So a release costs steps and gains nothing here.

176 of the 561 fixed runs of stages 1 and 2 found their last improvement in the last fifth of the steps. So longer runs would still gain something. Step REP142 saw little of that on its best list.

## 5. The starts

A name such as 3 1, 4 1, 5 1 means: without the field 3, 4 or 5, the table number 1 each time. The numbers are those of `scripts/rep142/faces.py`, from 0 to 5.

The 15 starts with 51 seeds, 10 million steps each, without exchanges:

| Start | Same table | Shortest three | Quarter | Middle |
| --- | --- | --- | ---: | ---: |
| 3 1, 4 1, 5 1 (step REP142) | yes | **1,989**, 1,992, 1,994 | 2,012 | 2,027 |
| 1 2, 2 2, 3 2 | yes | 1,994, 1,995, 1,998 | 2,018 | 2,031 |
| 1 5, 2 5, 3 5 | yes | 1,994, 2,011, 2,011 | 2,020 | 2,041 |
| 3 3, 4 3, 5 3 | yes | 1,998, 1,999, 1,999 | 2,021 | 2,032 |
| 3 4, 4 3, 5 3 | no | 2,001, 2,005, 2,010 | 2,016 | 2,024 |
| 3 4, 4 4, 5 4 | yes | 2,002, 2,003, 2,004 | 2,014 | 2,033 |
| 1 4, 2 4, 3 4 | yes | 2,004, 2,004, 2,006 | 2,028 | 2,041 |
| 1 3, 2 3, 3 3 | yes | 2,005, 2,007, 2,009 | 2,027 | 2,040 |
| 3 3, 4 3, 5 4 | no | 2,005, 2,006, 2,007 | 2,019 | 2,023 |
| 1 1, 2 1, 3 1 | yes | 2,007, 2,013, 2,014 | 2,031 | 2,039 |
| 3 3, 4 4, 5 3 | no | 2,007, 2,008, 2,009 | 2,017 | 2,026 |
| 3 3, 4 4, 5 4 | no | 2,007, 2,007, 2,009 | 2,015 | 2,024 |
| 3 3, 4 4, 5 5 | no | 2,007, 2,007, 2,012 | 2,015 | 2,019 |
| 3 3, 4 5, 5 4 | no | 2,010, 2,013, 2,013 | 2,017 | 2,024 |
| 3 0, 4 0, 5 0 | yes | 2,011, 2,012, 2,015 | 2,024 | 2,046 |

* **The four best starts have the same table in all three parts.** All 12 runs with 2,000 tails or fewer are from starts of this kind, out of 459 runs. The six other starts gave none in 306 runs.
* **Their middle is no better**: 2,037, against 2,023 for the six others. So these starts vary more, and need more seeds.
* All nine starts of this kind have 51 seeds now. The 44 others have 19.
* **Starts with table 0 are worse.** With the seeds 1 to 19 their middle is 2,081, against 2,036 for the others.

**Overlap after the search.** The 915 runs of stages 1 and 2 ended at 878 different lists. The table counts common tails with step REP142's list, under the best names for the fields and in either direction:

| List | Tails | In common |
| --- | ---: | ---: |
| 3 1, 4 1, 5 1, seed 14, exchanged | 1,988 | 1,988 |
| 3 1, 4 1, 5 1, seed 38, exchanged | 1,988 | 1,987 |
| 3 1, 4 1, 5 1, seed 7 | 1,994 | 1,836 |
| 1 5, 2 5, 3 5, seed 49 | 1,994 | 991 |
| 1 2, 2 2, 3 2, seed 25 | 1,994 | 774 |

So the lists with 1,994 tails of the last two rows are other families, not variants of the known one. The exchanges didn't shorten either: 120,000 parts of the first, and 5,000 of the second. In stages 3 and 4 together 1,092,622 parts could not be shorter, and 7,179 were left undecided at the limit.

The best lists of each family and the control were checked by `scripts/rep153/check.py`, without the search: all demands, and no tail can be left out alone.

## 6. To repeat it

The lists aren't stored, since each follows from its start and seed:

```
rustc -O --edition 2021 -o /tmp/starts scripts/rep153/starts.rs
rustc -O --edition 2021 -o /tmp/local scripts/rep79/local.rs
/tmp/starts fixed 49 10000000 OUT/f15_25_35.start      # 1,994 tails, about 20 s
/tmp/starts fixed 14 10000000 OUT/f31_41_51.start      # 1,989; then: /tmp/local parts LIST 1 5000 8 20 200000 gives 1,988
```

`plan.py` writes the starts into OUT, from the tables of step REP142. `extra.py` makes the 208 runs and the 8 exchanges outside of the plans; its first lines name them. For the list with 1,988 tails: `extra.py seeds /tmp/starts OUT f31_41_51 14 14`, then `extra.py exchange /tmp/local OUT 1 f31_41_51.fixed.14`. `summary.py` prints the numbers of the sections 3 to 5.

## 7. What is left

* The gap between 1,960 and 1,988 stays open from this side.
* If the search is continued, seeds should go to the nine starts with the same table in all three parts.
* Two independent seeds returned to the same 1,988 tails. So more seeds on that start are unlikely to give a shorter list with this program. Another kind of start, or an exact argument for a part of the tails, is more promising.
