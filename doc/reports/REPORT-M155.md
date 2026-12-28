# Step M155: when a longer sum pushes out a useful fact

Brief: `doc/TASK-LEAN-AFTER-1201.md`, M155 (PR 1258). Base: c0e7d49f. Trace: `doc/trace/M155.md`. Plan, committed before the run: `scripts/m155/PROTOCOL.md` (a647e6fc).

`#logic_neg_find` refuses a sum of its rounds with a number above 128 bits, and a last sum above 256. Step M145 proposed 1,024 for both and found no loss. PR 1260 approves it on the condition that every settled answer is kept.

## 1. Result

**1,024 bits for every sum can lose answers, with the real 60 places.** Of 9,000 random requests with some long numbers six lose their direct answer, and one of the six is open afterwards, although today's command answers it. The other five are still answered by the table. In exchange 388 requests get a direct answer. Nothing is lost among the requests of
clients, the weeks and step M135's 77.

**The smallest loss has two guards:** `385a + 560b ≤ 7·10³⁸·c + 3000` and `35 ≤ 8a + b`. Another, with 58 guards, is checked by the kernel on both sides (`crowd_lost` in `Cleap/Tests/M155Lost.lean`). So the premise of step M145's theorem can't be left out for the command's own limits.

**Two ways lose nothing, and that is proved** (`Cleap/Bridge/M155Again.lean`):

1. **1,024 bits for the last sum only** (`last_keeps`, no premise). The rounds stay as they are, so the search does the same work.
2. **Two searches** (`again_answers`): the first way, and only where it has no answer and refused a sum of the rounds, a second search with 1,024 bits everywhere. It answers exactly where one of the two does.

| | today | 1,024 for the last sum only | two searches | 1,024 everywhere |
| --- | --: | --: | --: | --: |
| Can lose an answer | | no, proved | no, proved | **yes** |
| 4,500 new mixed requests: direct answers | 4,202 | 4,245 | 4,393 | 4,391 |
| gained, lost | | +43, 0 | +191, 0 | +191, −2 |
| The 77 of step M135: answered directly | 34 | 43 | 44 | 44 |
| the 77: yes or no in the end | 57 | 59 | 59 | 59 |
| 299 closed requests of clients, 78 weeks | | the same | the same | the same |
| `digits:17`, the whole command, once | 233 ms | 223 ms | 531 ms | 368 ms |
| the dearest miss, the search's part alone | 192 ms | same work | 1,758 ms | 1,632 ms |

**I recommend the first way**: `limits := { caps := { table := 1024, rounds := 128, final := 1024 } }`. It changes one number, makes nothing slower, and settles the same two more of the 77 (`digits:14` and `digits:22`) as 1,024 everywhere. The two searches give 148 more direct answers in the 4,500, but the table answers 145 of them today. The other three
are open. They can be added later. No public change is made here. The choice is Tim's.

## 2. How a fact is pushed out

The facts of a round have 60 places, and the divisors are shared by all rounds (1,000). Each division of a sum gives a new fact, if there is a place. With 128 bits the divisions of long sums are refused, and that leaves places to the short ones. With 1,024 bits they are kept, come first, and fill the places.

The two guards above, in the second half of the search:

| | facts at the start of rounds 1 and 2 | refused | end |
| --- | --: | --: | --- |
| today | 2, 6 | 1 | the solution a = 5 in round 2 |
| 1,024 everywhere | 2, 60 | 0 | no place left |

All six losses have this form: a solution that the second half finds in round 2 among 6 to 16 facts, where the long sums fill the 60 places. **The kernel can't check these**: the side without an answer needs more than 10 GB. They are runs of the compiled search, as in the command. The loss with 58 guards is made for the kernel. It has one gap for
the useful fact, and one guard that only uses up the divisors.

## 3. Direct answers and the fallback

| Request that loses its direct answer | after the table |
| --- | --- |
| `back:293` (first set) | **open** |
| `back:1428`, `front:187`, `front:1480` (first set) | yes, by the table |
| `back:84`, `front:286` (new set) | yes, by the table |
| the two guards | yes, by the table |

The one that becomes open, as a written query:

```lean
@[logic] def q : N :=
  let x4 : N := free; let x3 : N := free; let x2 : N := free; let x1 : N := free; let x0 : N := free
  atom!(8 * x0 + 1 * x1 + 6 * x3 + 4 * x4 ≤ 6 * x2 + 2) &>
  atom!(0 ≤ 8 * x0 + 7 * x2 + 8 * x4 + 1) &>
  atom!(7 * x0 ≤ 5 * x1 + 1 * x2 + 9) &>
  atom!(1190772135291125482727421365972681148110 * x2 + 880442610907960262474607668225012457885 * x4 ≤
    766943535286587664867225934981028104736 * x1 + 1041102833915984420225897036417503206680 * x3 + 19337460671240698662125625027364226247) &>
  atom!(920631036176 ≤ 618036721454 * x0 + 398533951685 * x1 + 1095457039987 * x3 + 145970322416 * x4) &> x0
```

Today: `has a result: 0, with x4 = 0, x3 = 0, x2 = 1, x1 = 8 and x0 = 0`. With 1,024 everywhere: `unanswered`. With either of the two other ways: as today.

The first set of 4,500 (seed 1) was used to find the losses, before the plan. The new set (seed 1551) was made after it. Two losses in 4,500 are fewer than the four before, as numbers this small may be.

**What a gain is worth.** 148 requests of the new set are answered directly only with long sums in the rounds. Today the table answers 145 of them, and three are open: `front:527`, `mixed:236` and `back:718`. The direct answer comes sooner, a median of 268 in place of 390 ms.

## 4. The 19 answers that step M145's theorem doesn't cover

| Requests | Answer | Why it is kept |
| --- | --- | --- |
| `twos` at 10³⁸, 10³⁹, 10⁴⁰, 10⁶⁰, 10⁷⁵, 10⁷⁶ and one more than each | contradiction | both facts that it uses are there with long sums too. The six with one more are answered earlier, in the first half |
| `digits:113` (old), `thick:212` and `digits:130` (new) | contradiction | each of the 3, 13 and 2 facts it uses follows from one fact of the long search |
| `digits` 82, 113, 144 and 256 (new) | solution | **nothing guarantees it.** The rounds differ before the answer, and the other solution was found all the same |

So 15 are contradictions whose reasons survive, and four are luck. This is no theorem yet for the 15: the search can also stop at a table that is too long, or at a corner that it takes for a solution. I tried a weaker premise than step M145's as a program (refusals only in the last round, or refused facts that aren't new). It covered
41 of about 325 unclear answers of the first set and none of the 19, so I didn't prove it. The theorems above need no such premise.

## 5. `digits:17`

The first difference is in **round 1 of the first half**. The request has three guards.

- **Today** all 1,000 divisions of that round give a sum above 128 bits. All are refused, no new fact is left, and the first half ends. Its divisors are used up. The second half starts with none, gets 7 facts from its joint sums, and ends in round 2.
- **With 1,024 bits** the first 57 divisions fill the 60 places. So a second round runs, on tables with 60 rows, and the second half still has 943 divisors and does the same. It ends at a table that is too long.

Neither has an answer, and the table gives it. The additional time is the work on 60 long facts in place of 3 and 7: 389 against 1,282 thousand heartbeats. With the two searches both are paid.

## 6. The rules of the plan

| Rule | Outcome |
| --- | --- |
| Nothing lost with the two searches, no contradiction between settings | **Yes**, in 7,610 requests of the search alone, and in the whole commands: 77, 34, 353 of step LU4's requests, 78 weeks, and the 148 gains |
| Every loss of 1,024 everywhere is named | `back:84` and `front:286`, both settled by the table |
| Second search more than 100 ms dearer, with more work | see below |
| No use of more than the quarter of the heartbeats | **Yes**: at most 11,728 of 50,000 |
| No request of clients or weeks more than 100 ms slower | **By the clock no, by the work yes.** `adaMon-1` (weeks of 4) took 511 and then 623 ms, and `adaTue-1` 446 (everywhere) and 561, with the same heartbeats (2,508). They search once |

**Dearer with the two searches than today, fast way alone, by work:** of the 77, `thick:7` (1,066 to 1,948 ms), `digits:5` (181 to 373) and `digits:17` (72 to 173). Of the held-out requests all eight misses, chosen as the dearest: `mixed` 327 (192 to 1,758), 539 (234 to 950) and 116 (494 to 773), `back` 686 (196 to 1,495) and 524 (396 to 940),
`front` 184 (184 to 1,153), 1072 (116 to 803) and 366 (325 to 620). And ten gains, `front` 244, 248, 516, 596, 612, 864, 936, 1088, 1236 and `mixed:236`, by 104 to 305 ms, where the command then saves the table.

**Dearer by the clock only**, with the same heartbeats: `purse:0`, `purse:9`, `thick:8`, `digits:23` and `crowd:0`.

**How often a second search runs:** for 208 of the 4,500, and it answers 148 of them.

## 7. What this doesn't show

- The mixed requests have numbers of up to 60 digits, by design. They say nothing about how often users have such numbers. For clients nothing changes in any setting.
- The whole commands ran once. Their times are for orientation. The fast way ran three times.
- 34 entries of `places` aren't closed terms and give the same error in all settings, as in step M145.
- **Changes after the plan:** the program that makes losses smaller took long numbers down by one, and wouldn't have ended. It now halves them, and runs after the commands. The run of the 148 gains was added after the first results, and ran on four cores. `lost.in` has the losses of the first set.
- **First unmet obligation:** a theorem that a contradiction survives more facts. It needs that a corner the finder reaches satisfies all facts (`settle`), which holds by its exact divisions (step M87) and isn't proved for the rounds. There is no theorem about cost.

## 8. Running it again

`lake build`, then `scripts/m155/run.sh DIR` on an idle machine, about an hour. `python3 scripts/m155/summary.py read` prints `recorded.txt` again. `finder.tsv` has each request of the search alone, with reply, steps, time and heartbeats in every setting. `runs.jsonl` has the commands, `rounds.txt` the rounds of the 19, `digits:17` and the losses.
