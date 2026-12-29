# Report M175: when a useful division is certain, and an order that makes more of them certain

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M175. Rules fixed before the measurement: `scripts/m175/PROTOCOL.md`. Base: main 5a3df3da (#1375), Lean 4.36.0. Study only: no command, limit or default changes.

## Result

**There is now a condition, tested on the guards alone, under which a division is certainly made and kept. It has one part for each of the two budgets.** If the guards and such divisions contradict one another, the search ends by the next round: with that contradiction, or at the limit for its steps or for the numbers of a table. It can't miss it for want of facts or divisions.

**The condition also shows a better order.** Each round now divides its facts in the order in which they came, so one long guard can use up all 1,000 divisions before a short guard has its turn. Dividing the *easy* facts first repairs that. A fact is easy if its largest coefficient is at most 1,000 and its sums stay within 128 bits.

| New requests | open today | open with easy facts first | lost |
| --- | ---: | ---: | --- |
| 4,500 mixed ones | 239 | 215 | 1, a point |
| 3,000 with a contradiction that one division shows, beside long guards | 595 | 0 | none |
| 3,110 of step M145 | 1,052 | 1,052 | none |

The second set was made for this question. Its share says nothing about users' queries.

**The order is no improvement for every request**: `front:295` loses its point. Run only after the command's own search, it can't lose an answer (`after_keeps`), and with 1,024 bits it then answers 170 of the 239 open ones in the first set. That would change the public command, so it is a question for Tim and isn't proposed here as decided.

## 1. The two budgets

| Budget | Limit | What uses it up before the division of fact `r` by `d` |
| --- | --- | --- |
| Trials | 1,000 divisions, for all rounds and both halves | every division before it, **also a refused one**: for each fact before `r` its largest coefficient less 1, and `d - 2` of `r` itself |
| Places | 60 facts | only a division before it whose sum is short enough and that says something new |

`Fits` asks both, and that the sum for `r` is short enough itself. The second half has a third limit, on the lines that it keeps. It is part of its count of free places (`M175Cut.left`).

This explains step M155's findings. A long guard costs trials with 128 bits, since its divisions are refused. With 1,024 bits it costs places.

| Theorem | What it says |
| --- | --- |
| `walk_admits` | a division that fits is there when the round ends, or a fact that implies it |
| `next_ends` | the same for a round of the search, and what follows for the next one |
| `firstBy_ends`, `laterBy_ends` | from the guards alone. A place is kept for the bound of each unknown, and in the second half of each sum of two |
| `lack_none` | the test names the first budget that is too small, and names none exactly if the condition holds |

## 2. The four cases

| Case | What the condition says | What the search does |
| --- | --- | --- |
| Two guards, `2a + 1 ≤ 2b ≤ 2a + 1` | holds from the guards alone. With no trial or no place it fails, and says which | ends by round 2 (`heart_ends`, without running it) |
| 58 guards of step M155 | 128 bits: holds in the round. 1,024 bits: **places**, both are taken by bounds before the divisions begin | answers, and doesn't (`crowd_ends`, `crowd_lost`) |
| `back:293` | nothing: its answer is a point, and no division makes it | see below |
| Eviction: `b ≤ 2a`, `7 ≤ 3a + 4b`, six places | holds, and with eviction the division leaves again in the same round | `eviction`, by the kernel. So no eviction stays the baseline |

**`back:293` isn't a displaced division**, against what I expected. With 128 bits the first half spends all trials on the long guard, and the second half finds the point without a single division. With 1,024 bits the first half is full after 70 trials and leaves 930, and the second half fills its places with them. Every fact that the short search has at its answer is there in the long search too, or follows from one there. Its corners aren't whole all the same. So no reservation brings this point back. The other lost points of step M155 weren't looked at one by one.

**The condition is about contradictions.** For points nothing like it can hold in this form, since a further fact can move the corner.

## 3. The order

`firstOf easy` puts the easy facts first and keeps the order within each group.

- **What it keeps** (`first_kept`): if the condition promises a contradiction with 128 bits by dividing easy guards, it does so with this order and any larger limit. No other fact can use a trial or a place that was counted.
- **What it doesn't keep**: a division of a guard that isn't easy, and points. The smallest lost point that `shrink` found has four guards: `531…·a ≥ 588…·b`, `2b ≥ 4c + 1`, `a + 4c ≤ 4b`, and `0 ≤ 1174c`, which says nothing but isn't easy.
- **Not chosen**: putting first all facts with short sums, however large their coefficients are. It left 89 of 600 trial requests open, because a guard of 60 bits is short and still has far more than 1,000 divisions. The common divisor of a row first was step M106's subject, and step M118 has its counterexamples.

## 4. The measurement

`now` is the command's search. `all` has 1,024 bits for each sum. `easy` and `both` are the two with easy facts first. `again` and `after` run `now`, and only without an answer `all` or `both`.

| Set | Setting | open | gained | lost | 99% of the requests within | longest | sum |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4,500 mixed | `now` | 239 | | | 66 ms | 408 ms | 20.5 s |
| | `all` | 97 | 144 | 2 | 100 ms | 412 ms | 30.1 s |
| | `easy` | 215 | 25 | 1 | 64 ms | 488 ms | 20.2 s |
| | `both` | 69 | 170 | 0 | 95 ms | 488 ms | 28.4 s |
| | `again` | 95 | 144 | 0 | 125 ms | 822 ms | 34.7 s |
| | `after` | 69 | 170 | 0 | 128 ms | 943 ms | 34.1 s |
| 3,000 with a needed division | `now` | 595 | | | 123 ms | 256 ms | 30.8 s |
| | `all` | 586 | 11 | 2 | 170 ms | 268 ms | 45.9 s |
| | `easy` | 0 | 595 | 0 | 6 ms | 11 ms | 3.2 s |
| | `both` | 0 | 595 | 0 | 6 ms | 11 ms | 3.1 s |
| | `again` | 584 | 11 | 0 | 253 ms | 486 ms | 65.4 s |
| | `after` | 0 | 595 | 0 | 124 ms | 197 ms | 31.9 s |
| 3,110 of step M145 | `now` | 1,052 | | | 560 ms | 772 ms | 142.5 s |
| | `all` | 1,032 | 20 | 0 | 562 ms | 777 ms | 143.3 s |
| | `easy` | 1,052 | 0 | 0 | 644 ms | 903 ms | 166.6 s |
| | `both` | 1,032 | 20 | 0 | 655 ms | 908 ms | 167.3 s |
| | `again` | 1,032 | 20 | 0 | 1,127 ms | 1,572 ms | 274.8 s |
| | `after` | 1,032 | 20 | 0 | 1,201 ms | 1,739 ms | 297.9 s |

**Lost, all of them**: with `all` `front:88` and `front:523` (points), `late:374` and `alone:435` (contradictions). With `easy` `front:295`, a point. With `both` none here. On the trial data it had lost three points: `front:1480`, `back:1428` and `back:293`.

**The rule of the plan is met**: `easy` gains 25 on the first set, and 1 loss is fewer than a tenth of that. My expectation was about 30 and at most one.

**The condition was never wrong**: in each of the four settings that `reach` knows, every request with a reserved division got its contradiction. With the usual order these were 669 requests, with easy facts first 2,053. And it is sharp in the second set: with the usual order 653 of 3,000 requests have a reserved division, 968 end before any division, and all 595 open ones are among the 1,379 that lack trials. With easy facts first none lacks anything.

**Slower by more than 100 ms** (medians of three runs of the search alone, compiled; no command was timed):

| Set | `easy` | `both` | `after` |
| --- | --- | --- | --- |
| 4,500 mixed | 1: `mixed:706`, 217 ms | 19, at most 291 ms (`back:855`) | 33, at most 535 ms (`back:821`), 23 of them without an answer |
| 3,000 with a needed division | none | none | none |
| 3,110 of step M145 | 14 without an answer, at most 134 ms (`thick:294`) | 17 without an answer, at most 202 ms (`thick:n86`) | 344, all without an answer, at most 967 ms (`thick:182`) |

`scripts/m175/summary.txt` names each of them. Heartbeats, which count allocations, go the same way: 566, 535 and 757 million for `now`, `easy` and `both` on the first set, 3,097, 3,556 and 3,569 on the third.

On step M145's requests nearly every guard has very long numbers, so the order finds nothing and costs 17% more time. This is the price of the order there. The likely reason is that the few easy facts now get their divisions, and the tables then have more rows. I didn't look into it further.

## 5. What is left

- **First unmet obligation**: contradictions that need a division of a division, or a sum of two rounds. `next_ends` can be used from any round on, but its condition then speaks of the state of that round and not of the guards.
- `takes` counts every place that could be taken. In a full round it can fail where the division gets its place all the same.
- Nothing is proved about points.

## 6. To run it

`scripts/m175/run.sh DIR` after `lake build`, about 30 minutes on four idle cores. `scripts/m175/runs.tsv.xz` has every reply and time of every run (`summary.py unpack`), and `summary.txt` is what `summary.py` makes of them. `orders`, `reach` and `shrink` are the programs.
