# Report: step I36 (the exact pilot for batches, replayed)

25 December 2026 · Claude for Timothy Barbour · Brief: "I36" in `doc/TASK-LEAN-AFTER-554.md` · Scripts and data `scripts/i36/` · Trace `doc/trace/I36.md` · Base: main `4f38ff73`, the merge of PR 557

## 1. Answer

**The pilot that REPORT-I35 proposes would have cut the wait to about a third over the whole day of 24 December, at the failure rate seen so far.** Batches of up to four, no common file, no wait, only when four changes are ready. It is still a replay: nothing was landed, and no batch was compiled.

| 73 changes, 2% fail, one transient failure | one at a time | pilot |
| --- | ---: | ---: |
| Wait of the changes that land, median / 95% | 231 / 333 min | 79 / 156 min |
| Landed in each hour that the queue is busy | 5.3 | 7.1 |
| Runner minutes for each landing, all runs counted | 87 | 72 |

**It reverses** at these points, everything else held:

| What | The pilot stops saving time at |
| --- | --- |
| Changes that fail on the newer `main` | 12% with middle costs; 17% with low and 5% with high ones. Seen: 2 in about 140 (1.4%; under 4.4% at 95% confidence) |
| The queue's work for each further member | between 3 and 5 minutes, when 5% fail. Assumed: 1 minute, and that is a guess |
| Traffic | about three times as thin as that day's |
| Only Lean changes in the queue | already there: 32 runs instead of 33 for the day's Lean changes |

**Three things to know before choosing a pilot:**

1. **Most of the median's gain doesn't need Lean and Agda in one run**, which Tim declined on 24 December for two changes. At 2% failures the median falls from 231 to 106 minutes without it, and to 79 with it. The 95% wait depends on it more: 333, 216 and 156. Without it the pilot also stands more failures (section 4.4).
2. **One stop rule of REPORT-I35 would end the pilot at its first batch.** "A change that lands later than one at a time would have landed it" came true in the first batch (#482, by 4 minutes) and in the second (#485, by 7), with nothing failing: the oldest member waits for its companions' extra minutes. Section 5 has a replacement.
3. **No service target is met.** 30 of 73 changes land within 45 minutes (7 one at a time), and the median target is 15.

## 2. What was replayed

**The model is the reviewed one.** `scripts/i35/` is the same, file for file, at the reviewed commit `05bdee17` and at the merge `4f38ff73`. The scheduler (`batch.py`), its host and judge (`model.py`) and the sharing rules (`replay.py`) are used as they are. With I35's settings the new code gives I35's lines again, to the minute: 45 runs and 147 / 260 / 281, 23 and 45 / 76 / 80, 16 and 37 / 58 / 60.

| Round | Changes | Lean, Agda, both |
| --- | ---: | --- |
| *Reviewed*: REPORT-I35's, #474 to #529 | 45 | 20, 23, 2 |
| *Day*: the same, then on to #557 | 73 | 33, 35, 5 |

**Four ready is not four compatible.** The proposal says "only when at least 4 changes are ready". That has three readings, and all three were replayed: four that can be chosen, whatever they are; four of which none must be tested alone; four that fit together, so that the batch is full. While the condition isn't met, the oldest change is tested alone. In both rounds the three readings form the same batches. They differ in constructed cases (`test_gates`) and in Lean-only traffic.

**Every check of a member is kept.** Each change has its own full green run before it counts as ready, and that run is in the runner minutes below.

**What goes wrong is drawn first**, from a seed, and then every policy meets it, so the comparison is between pairs. A failing change goes back to its owner and doesn't return. What was built on it is never tested. Each draw also has one transient failure: the first run with a certain change fails for an outside reason, is diagnosed, and is made once more. A second one in a row stops the queue, which a test shows.

## 3. Nothing fails

I35's costs, so that the lines compare with its report. Waits in minutes from readiness.

| Whole day | Runs | Batches (size×number) | Wait: median / 95% / longest | Within 15 / 45 | Landed per busy hour | Runner min per landing: queue + main + own head |
| --- | ---: | --- | --- | --- | ---: | --- |
| one at a time | 73 | 1×73 | 226 / 324 / 428 | 3 / 7 | 5.4 | 28 + 29 + 28 |
| **pilot**, each of the three readings | 43 | 4×10, 1×33 | 55 / 102 / 150 | 6 / 30 | 8.0 | 20 + 20 + 28 |
| the same without the condition | 41 | 4×9, 3×2, 2×1, 1×29 | 48 / 81 / 150 | 6 / 33 | 8.3 | 20 + 20 + 28 |
| pilot, never Lean with Agda | 49 | 4×5, 3×2, 2×5, 1×37 | 84 / 184 / 239 | 3 / 18 | 7.1 | 18 + 19 + 28 |
| pilot, the generated lists may be shared | 39 | 4×11, 2×1, 1×27 | 46 / 76 / 150 | 6 / 34 | 8.5 | 19 + 20 + 28 |

| Reviewed round | Runs | Batches | Wait: median / 95% / longest | Within 15 / 45 | Landed per busy hour |
| --- | ---: | --- | --- | --- | ---: |
| one at a time | 45 | 1×45 | 147 / 260 / 281 | 3 / 8 | 5.4 |
| **pilot**, each reading | 24 | 4×7, 1×17 | 48 / 80 / 84 | 4 / 20 | 8.5 |

- **Left out of a batch** at least once, though ready: 9 of the day's changes. **Tested alone** by rule: 19 of 73, of which 10 touch the audit's files.
- **The condition costs a little** (55 against 48 minutes) and buys little here, since a batch of two or three is as safe as one of four. It keeps the pilot out of a quiet queue.
- **Lean alone gains nothing**, because 17 of its 21 changes that aren't tested alone add a line to `Audit/InventoryExamples.lean`. That one file, written by a program, separates 136 of their 210 pairs. If the three generated lists could be shared, a Lean-only backlog of 33 changes would fall from a median of 222 minutes to 148, against 197 under the pilot's rule. I35 built such trees in git. They weren't compiled.

## 4. With failures

### 4.1 Costs

I35 assumed one minute for each further member and nothing else. The brief asks for ranges:

| Cost | Low | Middle | High | From |
| --- | ---: | ---: | ---: | --- |
| Each further member | 30 s | 60 s | 180 s | A guess. 3 minutes is I35's own stop rule |
| More for a run with Lean and Agda together | 0 | 60 s | 189 s | Such runs took 475 s at the median against 488 for Lean and 445 for Agda (5 landings), so 0 is likely. High is the longest of ten less the median, in `REPORT-I37.md` |
| Lost early build, for a run with Lean in it that is a batch or follows one | 0 | 64 s | 142 s | The build job: 161 s with an early build (12 landings), 225 s without (26), 303 s in the slowest but two |
| `main`'s run after a landing | | | | Recorded for each landing: 21 runner minutes for Lean, 32 for Agda, 52 for both. A batch has one, not four. It holds up nobody |

A fourth setting takes today's queue, which spends 84 s around a run instead of about 170, and I37's saving of 72 s for each Lean run.

### 4.2 The whole day, middle costs

100 draws for each line. The waits are medians over the draws, the other figures are means. "Never" means that fewer than nine in ten of all arrivals landed.

| Failures | Chance | Policy | Landed / returned / never tested | Runs | Wait of those that land both ways: median / 95% | Wait of all arrivals: median / 90% | Landed per busy hour | Runner min per landing | Slower median in |
| --- | ---: | --- | --- | ---: | --- | --- | ---: | ---: | ---: |
| each by itself | 0% | one at a time | 73 / 0 / 0 | 74 | 235 / 334 | 235 / 329 | 5.4 | 85 | |
| | | pilot | the same | 43 | 66 / 138 | 66 / 107 | 7.5 | 68 | 0% |
| | 2% | one at a time | 69.4 / 1.4 / 2.1 | 72 | 231 / 333 | 235 / 332 | 5.3 | 87 | |
| | | pilot | the same | 43 | 79 / 156 | 84 / 160 | 7.1 | 72 | 0% |
| | 5% | one at a time | 65.7 / 3.6 / 3.6 | 70 | 224 / 331 | 237 / 381 | 5.1 | 90 | |
| | | pilot | the same | 46 | 122 / 222 | 134 / 289 | 6.3 | 77 | 5% |
| | 10% | one at a time | 58.5 / 6.9 / 7.6 | 66 | 205 / 310 | 241 / never | 4.8 | 96 | |
| | | pilot | the same | 50 | 178 / 296 | 213 / never | 5.2 | 88 | 33% |
| three neighbours at a time | 2% | pilot | 69.2 / 1.4 / 2.4 | 43 | 73 / 148 | 74 / 115 | 7.2 | 71 | 0% |
| | 5% | pilot | 65.1 / 3.6 / 4.3 | 44 | 82 / 165 | 88 / 224 | 6.6 | 76 | 3% |
| | 10% | pilot | 59.7 / 6.7 / 6.6 | 46 | 114 / 233 | 144 / never | 5.7 | 84 | 14% |
| each by itself, and one pair that fails only together | 0% | pilot | 71.9 / 1.0 / 0.1 | 45 | 74 / 174 | 75 / 150 | 7.1 | 70 | 0% |
| | 2% | pilot | 68.4 / 2.3 / 2.3 | 46 | 96 / 203 | 107 / 204 | 6.6 | 74 | 0% |
| | 5% | pilot | 64.8 / 4.5 / 3.7 | 48 | 134 / 249 | 143 / 363 | 5.9 | 79 | 7% |
| | 10% | pilot | 57.8 / 7.6 / 7.6 | 52 | 190 / 321 | 229 / never | 4.9 | 90 | 42% |

- **Both policies land the same changes in the end.** Batches change when, not what, so the waits are over the same changes.
- **Failures side by side cost less** than spread ones. **A pair that fails only together costs about as much** as another 1% of failures, 8 to 17 minutes of the median.
- **The reviewed round agrees:** at 2, 5 and 10% its median is 73, 103 and 119 minutes against 147.

### 4.3 Where it reverses

Mean saving of the pilot over the whole day, each failure by itself. The crossing is a straight line between two chances of the sweep.

| Costs | Median wait, minutes saved at 0 / 5 / 10 / 15 / 20% | Median wait: no gain from | 95% wait | Busy time | Runner minutes |
| --- | --- | ---: | ---: | ---: | ---: |
| low | 183 / 123 / 62 / 16 / −29 | 17% | 15% | 17% | 19% |
| **middle** | 166 / 91 / 25 / −25 / −72 | **13%** | 11% | 12% | 19% |
| high | 97 / 6 / −68 / −125 / −176 | 5% | 4% | 5% | 19% |
| middle, today's queue and I37 | 93 / 54 / 16 / −20 / −53 | 12% | 10% | 13% | 20% |

Without `main`'s own runs the runner minutes cross at 11%, not 19%.

| At 5%, middle costs, but | Median wait, minutes saved |
| --- | --- |
| 1 / 2 / 3 / 5 / 7 minutes for each further member | 91 / 68 / 41 / −10 / −62 |
| mixed runs 0 / 189 s longer | 99 / 73 |
| a lost early build 0 / 142 s | 102 / 76 |
| the same changes over 1 / 1.5 / 2 / 3 times the hours | 91 / 50 / 24 / 2 |
| only the day's Lean changes, as they came / all at once | 2 / 22 |

**So the cost of a further member decides more than the machines do.** The first batches of a pilot would measure it. The other two costs together take 54 minutes of the saving at their most.

### 4.4 The pilot, never Lean with Agda

The same rule, but a batch has Lean changes only or Agda changes only. Middle costs, each failure by itself, the same draws.

| Whole day | 0% | 2% | 5% | 10% | Median: no gain from, at low / middle / high costs |
| --- | ---: | ---: | ---: | ---: | --- |
| one at a time, median / 95% | 235 / 334 | 231 / 333 | 224 / 331 | 205 / 310 | |
| never Lean with Agda | 98 / 205 | 106 / 216 | 150 / 248 | 176 / 277 | 18% / 15% / 8% |
| pilot, both together | 66 / 138 | 79 / 156 | 122 / 222 | 178 / 296 | 17% / 13% / 5% |
| Landed per busy hour: one at a time, never together, together | 5.4, 6.8, 7.5 | 5.3, 6.4, 7.1 | 5.1, 5.9, 6.3 | 4.8, 5.2, 5.2 | |

- **Both kinds gain.** With nothing failing and I35's costs, the median of the Lean changes falls from 253 to 134 minutes and that of the Agda changes from 205 to 62. Only 3 of the 12 batches are Lean: the Lean changes gain mostly because the Agda changes ahead of them are out of the way sooner.
- **It is the more careful choice.** Its batches are smaller, so a failure costs less, and it needs no guess about mixed runs. From about 10% failures on it is as good as the mixed pilot, or better.
- A further member may cost just under 5 minutes before the median's gain is gone, at 5% failures.

### 4.5 I35's widest rule, apart

REPORT-I35 found the gain gone at 10%. That was this rule: size 8, a wait of 5 minutes, shared lists, stacks and audit entries. It isn't the pilot.

| Whole day, middle costs | 0% | 2% | 5% | 10% |
| --- | ---: | ---: | ---: | ---: |
| one at a time, median | 235 | 231 | 224 | 205 |
| pilot | 66 | 79 | 122 | 178 |
| widest rule | 42 | 56 | 136 | 244 |

The wide rule is better while next to nothing fails, and worse from about 5% on. Four is the safer size.

### 4.6 Against the formula

For one full batch in which each change fails by itself, the review adds two runs for each group that has a failure. I ran the scheduler, with the pilot's condition in place, on every one of the 16 and 256 sets of failing changes and weighted them in exact fractions. The two agree exactly:

| Size | 5% | 10% | 20% | most runs |
| --- | ---: | ---: | ---: | ---: |
| 4 | 1.761 | 2.448 | 3.621 | 7 |
| 8 | 3.195 | 5.035 | 7.906 | 15 |

This is a finite enumeration, not a proof for every size. In every case exactly the changes that don't fail were landed.

## 5. The stop rules

| Rule of REPORT-I35 | What the replay says | Instead |
| --- | --- | --- |
| Stop when a change lands later than one at a time would have landed it | True in the first two batches with nothing failing, and in no later one, since by then the pilot is ahead. At 5% failures it is 9 changes of 73 | Compare the queue's time for all batches so far, from the third on (5.1). First proposed: stop when the median of the members is worse for two batches in a row |
| Two red batches out of ten | At 2% failures it stops a sound pilot in 18% of the cases, at 5% in 58%, at 10% in 91% | Keep. It stops too soon rather than too late, and the reversal is near 12% |
| More than 3 minutes of the integrator's time for a further member | The gain goes between 3 and 5 minutes when 5% fail | Keep. This is the rule that matters most |

The replacement in the first line wasn't simulated when I proposed it. It has been since, and it doesn't hold (5.1).

### 5.1 The replacement, replayed (added after the pilot's tool landed with PR 587)

**"Two worse medians in a row" would often end a sound pilot, so the pilot doesn't use it.** It sees only the batch's own members. A batch of two may land them later and still free the queue sooner for all that wait behind it. The rule in force compares the queue's time: from the third batch on, the pilot ends if all batches together took longer than their members would have one at a time, returned ones included.

`stop.py` replays the day for the pilot that runs (four changes, never Lean with Agda, ten batches), with middle costs, 84 s around a run and 200 draws for each line. A pilot is sound if the whole day's median wait is no worse than one at a time in the same draw. Shares of pilots that a rule would end within ten batches:

| Queue minutes for a further member | Failing | Sound pilots | Sound, ended by: two worse medians | queue time | two red batches | all rules in force | Slower, ended by: two worse medians | queue time |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0% | 200 | 0% | 0% | 0% | 0% | - | - |
| 1 | 2% | 198 | 6% | 4% | 11% | 12% | 100% | 100% |
| 1 | 5% | 186 | 15% | 16% | 41% | 44% | 64% | 100% |
| 1 | 10% | 152 | 31% | 28% | 71% | 72% | 75% | 100% |
| 3 | 0% | 200 | 94% | 0% | 0% | 0% | - | - |
| 3 | 2% | 194 | 89% | 18% | 9% | 21% | 100% | 100% |
| 3 | 5% | 151 | 88% | 36% | 28% | 44% | 100% | 98% |
| 3 | 10% | 87 | 86% | 47% | 55% | 64% | 100% | 100% |
| 5 | 0% | 200 | 100% | 18% | 0% | 100% | - | - |
| 5 | 2% | 143 | 100% | 23% | 0% | 100% | 100% | 100% |
| 5 | 5% | 81 | 100% | 44% | 6% | 100% | 100% | 100% |
| 5 | 10% | 30 | 100% | 47% | 20% | 100% | 100% | 100% |

- **All rules in force together** end every slower pilot in these draws. At 1 minute and 5% failures they also end 44% of the sound ones, nearly all by two red batches. That is caution, and an early end proves little against batches.
- **At 5 minutes** the limit of 180 s for a further member ends every pilot, though without failures the day would still gain. Exactly 3 minutes is on that limit and counts as within it.
- **What it can't say:** it is one day's queue, and the rule in force was chosen on these same draws. Few pilots are slower where little fails: 2 of 200 at 1 minute and 2%.

## 6. For Tim

Whether to run a pilot is your decision, and nothing here starts one.

**I recommend a pilot of at most ten batches, first without mixing Lean and Agda.** It has about four fifths of the median's gain at 2% failures, stands more failures (15% against 13% with middle costs, 8% against 5% with high ones) and keeps to the decision of 24 December. Mixing them is a second step, for the longest waits, once the cost of a further member has been measured. When only Lean changes wait I expect next to nothing from either, unless the generated lists may be shared, which needs a trial of its own.

It would need code in `scripts/integrate.py` and the two scripts that read landings (REPORT-I35, section 5). The settings that it rests on, "up to date" and "no bypassing", are on for `main` since 25 December.

## 7. What this can't say

- **The sample.** One day with an unusual load, 73 changes, and 2 persistent failures in about 140 refreshed heads. One more, #528, was mended before its turn. Two red runs of this day, #510 and #542, passed on a second attempt.
- **Batches weren't compiled.** How long a run of four takes comes from single runs and the rule for `Cost` in I35.
- **A red run is charged as a whole run**, for both policies. A real one may end earlier, which would help batches more.
- **Owners' repairs aren't modelled.** A returned change is gone, and so is what stood on it. The arrivals don't react to a faster queue.
- **The runner minutes leave out early builds**, 14 that day at about 3 minutes each.
- **The first change of a batch is the oldest.** The real queue sometimes took another first, so the replay of one at a time has a median of 226 minutes where the record has 238.

## 8. Commands

```
scripts/i36/test_i36.py                   # 14 tests, five seconds
scripts/i36/study.py [quick]              # every table, also those left out here: scripts/i36/tables.md; nine minutes
scripts/i36/stop.py                       # section 5.1, 3 minutes
scripts/i36/facts.py > scripts/i36/facts.json      # from the records and a full clone, a minute; needs lake
scripts/i35/take_round.py 9f252971..4f38ff73 > scripts/i36/round-later.json                       # reads GitHub
scripts/i36/take_costs.py scripts/i35/round-3.18.json scripts/i36/round-later.json > scripts/i36/costs.json   # reads GitHub
MYPYPATH=scripts/i36:scripts/i35:scripts/i27:scripts python3 -m mypy --strict scripts/i36/*.py
```

`main`'s run after #557 hadn't ended when the costs were read. The change's own run stands in for it.

**Controls that failed as they should:** a condition met by three; a transient failure at every first attempt; failures drawn too rarely; no lost early build after a batch; a failing change that passes when alone; one run too many in the enumeration; a kept state that differs from the journal's.
