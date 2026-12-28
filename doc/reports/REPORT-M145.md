# Step M145: one limit for every sum in `#logic_neg_find`

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M145 (PR 1201). Base: 087b1f36. Trace: `doc/trace/M145.md`. Plan, committed before the run: `scripts/m145/PROTOCOL.md`.

`#logic_neg_find` allows 1,024 bits for each number of a table, 128 for each sum of its rounds, and 256 for the last sum of a derivation. The trial gives all three 1,024, in a private copy of the command, and changes nothing else.

## 1. Result

**With equal limits the command settles more and loses nothing.** Of step M135's 77 hard requests it says yes or no to 59 in place of 57. The two new ones are `digits:14`, which was open, and `digits:22`, where Lean stopped the command. Eight others are now answered directly and no longer need the table. In 24 new requests, chosen
because they are the dearest misses of today, there is one more answer. No settled answer was lost and none contradicted.

**It costs nearly nothing.** One request does more work and takes more than 100 ms longer: `digits:17`, 361 in place of 246 ms. The kernel's checks and the memory are as before.

**Why so little can go wrong is now a theorem.** As long as no sum of the rounds was refused, a longer limit changes nothing at all in the search (`rounds_wider`), and an answer stays an answer (`run_keeps`). This covers 1,884 of the 1,903 answers that the search alone finds today in 3,110 requests. The other 19 were compared, and all are kept.
It isn't true for every request and every setting: with room for only five facts, three guards with small numbers lose their answer (`lost` in `Cleap/Tests/M145Equal.lean`).

**I recommend the change**: `limits := { caps := { table := 1024, rounds := 1024, final := 1024 } }` in `NegFind.lean`. The brief allows no public change here. It is for the command's owner and Tim.

## 2. The search alone

Both settings compiled, on the same rows:

| Requests | Answers now | With equal limits | Gained | Lost | Answers that the theorem keeps |
| --- | --: | --: | --: | --: | --: |
| Step M135's 1,610, again | 986 | 1,086 | 100 | 0 | 973 |
| 1,500 new ones (seed 1451) | 917 | 992 | 75 | 0 | 911 |

All 1,610 agree with step M135's record in the reply, the limits that were in the way, and the numbers of steps, divisors and rounds. All gains are `twos` and `digits`, the two families with long numbers.

## 3. The commands

Each request was asked five times by each command, in turn, with Lean's usual limit.

| Requests | | Directly | By the table | Open | Stopped by Lean's limit | All medians together |
| --- | --- | --: | --: | --: | --: | --: |
| the 77 of step M135 | now | 34 | 23 | 14 | 6 | 368 s |
| | equal | 44 | 15 | 13 | 5 | 305 s |
| 24 dear misses | now | 1 | 10 | 7 | 6 | 257 s |
| | equal | 5 | 7 | 6 | 6 | 242 s |
| 6 answers that the theorem doesn't keep | both | 6 | 0 | 0 | 0 | 2 s |
| step LU4: 299 closed requests of clients | both | 200 | 86 | 13 | 0 | 59 s |
| step LU4: 78 weeks | both | 78 | 0 | 0 | 0 | 33 s |
| step LU4: 20 hard inputs and values | both | 18 | 0 | 0 | 2 | 5 s |

The 77 by name:

- **Open to direct:** `digits:14`. **Stopped to direct:** `digits:22`.
- **By the table to direct:** `twos` at 10⁷⁷, 10¹⁰⁰ and 10¹⁵³, `digits` 2, 3, 5, 21 and 23.
- **Still by the table:** `twos` at 10¹⁵⁴, 10²⁰⁰, 10³⁰⁷ and 10³⁰⁸, `purse` 5 and 10, `thick:9`, `digits` 7, 10, 12, 15, 16, 17, 18 and 20.
- **Still open:** `strip` 907, 1009 and 10007, `purse` 1, 2, 3, 4, 7 and 9, `digits` 4, 6, 9 and 11.
- **Still stopped:** `thick` 1, 2, 7, 8 and 10.
- The other 34 are direct on both sides.

The replies of today's command are those that step M135 recorded, for all 77. The new answer among the dear misses is `digits:n101`. In `places`, 34 further entries aren't closed terms, and both commands give the same error. The two hard requests that stop are requested values of 10,000 and 10³⁰, at Lean's recursion limit, on both sides.

### Slower by more than 100 ms

The plan asks for every request whose median is more than 100 ms higher. There are 18:

- **`digits:17`**: 246 to 361 ms, by the table both times. The search now keeps facts that it refused, and goes on for 121 ms in place of 14 before it gives up. **This is the only one with more work.**
- The other 17 take 6 to 31 seconds on both sides: `digits` 4, 6, 9, 11 and 16, `purse` 1, 2, 3 and 4, `thick` 7 and 10, the new `purse` 42, 69 and 291, the new `thick` 42 and 254, and one of the clients (`pinned`, value 1). Their heartbeats agree within 11 thousand of up to
  217,000, and by the theorem their searches are the same. Ten other requests with the same work are as much *faster*. So this is the clock, which varies by a few per cent.

## 4. The rules of the plan

| Rule | Outcome |
| --- | --- |
| No settled answer is lost at the usual limit, and there is no contradiction | **Yes**, in five rounds of 504 closed requests |
| No unreported error | **Yes.** Each reply is an answer, the table's reply with a reason, or Lean's message about a limit. As before this step, that message then takes the place of the reason |
| Every request more than 100 ms slower is named | 18, one of them with more work |
| The kernel's slowest check under a second, and under twice today's slowest | **Yes**: 386 ms, and 463 today. Both are requests with short numbers |
| With 20,000 and 10,000 heartbeats | nothing is lost, and four requests are gained: `digits` 14, 22, 23 and the new 101. `thick:9` is answered with 20,000 and stopped with 10,000, on both sides |

**The kernel.** The eight derivations with numbers above 256 bits took at most 130 ms.

**The work beyond a budget.** The search is one computation, and Lean looks at its limit only afterwards. At the usual limit the fast way never went beyond its quarter of 50,000: the most was 13,052, on both sides. With a limit of 10,000 its quarter is 2,500, so the same request (`thick:119` of the new ones) used 10,552 more
than its share, and the command 3,053 more than its limit. The command as a whole went beyond the usual limit in one request that matters, `digits:9`, by 16,700. That is the kernel's check of the table's reply, and it is the same on both sides (step M146).

**Memory.** Each hard request ran in a process of its own. The most was 2.6 GB for `digits:9`, on both sides. All requests above 100 MB ask the table. Where the longer sums avoid the table, 0.8 to 1.8 GB are saved (`digits` 14, 22, 23 and the new 101). No request needs 100 MB more.

## 5. What this doesn't show

- The hard requests were made to be hard. They say nothing about how often users meet long numbers. In the 299 requests of clients and the 78 weeks nothing changes.
- **A loss stays possible in principle.** The facts of a round have room for 60. A longer sum can take a place that another one needs. In 12,660 random requests with much smaller limits, tried before the plan, 15 answers were lost, all with room for five or eight facts and none with room for 60.
- The new dear misses were chosen with the unknowns numbered the other way round than in the written query. So one of the 24 (`purse:245`) is a miss of the search alone and is answered by the command. The order of the unknowns matters to the search.
- The table's checks count on the thread of the file, as in every use of the command, and the kernel goes on counting from check to check. No request was stopped by that here.
- The process with the timed rounds reached a time limit of my environment in round four. The file that was cut off ran again from its start. The memory runs were made three at a time, which doesn't change them. The table of the search's work was added to the summary after the run.
- First unmet obligation: a theorem without the premise, or a bound that says when 60 places are enough.

## 6. Running it again

`lake build`, then `scripts/m145/run.sh DIR` on an idle machine, about three hours. `python3 scripts/m145/summary.py read` prints `recorded.txt` again. `runs.jsonl` has each command with its five times and heartbeats, and the parts of each request. `staged.tsv` has the search alone.
