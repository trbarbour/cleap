# Step M135, second part: misses inside `#logic_neg_find`

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M135 (PR 1147). The part about the finder alone is `doc/reports/REPORT-M135.md`. Measured on main 2d490bf5. Trace: `doc/trace/M135B.md`. Plan: `scripts/m135b/PROTOCOL.md`.

## 1. Result

**The command loses nothing with Lean's usual heartbeat limit.** Of 77 requests written as real queries, `#logic_neg_show` says yes or no to 45. `#logic_neg_find` says the same to all of them and answers 12 more. The fast search found 34 of its 57 answers, and the table
gave the other 23 after a miss. For the 20 others neither has an answer.

**A miss costs up to 2.4 seconds more than asking the table at once.** 17 of the 43 misses are more than 100 ms slower. A direct answer was faster in every case, by 84 ms at least and by more than 20 seconds for
half of `thick` and `crowd`.

**There is enough left for the table.** Before the table is asked, a miss used at most 9,831 thousand heartbeats, a fifth of the share of 50,000 that the command allows for it.

**The kernel is no reason against longer sums.** With 1,024 bits for the sums in place of 128 and 256 there are ten more direct answers and none is lost. The slowest check of a derivation with a number above 256 bits took 94 ms.

**Three things can be better**, and I propose them to the owner of the command (section 6): the longer sums, keeping the reason when the table stops too, and an earlier step in `#logic_neg_show` that lets some requests keep a reply they already have.

## 2. The commands

Median time in ms, with the usual limit. "At the limit" means that Lean stopped the command.

| Kind | Requests | `#logic_neg_show`: yes or no / open / at the limit | ms | `#logic_neg_find`: directly / by the table / open / at the limit | ms |
| --- | --- | --- | --- | --- | --- |
| `twos` | 15 | 15 / 0 / 0 | 708 | 8 / 7 / 0 / 0 | 132 |
| `strip` | 6 | 0 / 6 / 0 | 3,240 | 3 / 0 / 3 / 0 | 1,756 |
| `purse` | 12 | 5 / 7 / 0 | 4,804 | 4 / 2 / 6 / 0 | 3,611 |
| `thick` | 12 | 2 / 0 / 10 | 22,793 | 6 / 1 / 0 / 5 | 1,191 |
| `digits` | 24 | 18 / 4 / 2 | 563 | 5 / 13 / 5 / 1 | 434 |
| `crowd` | 4 | 1 / 0 / 3 | 21,166 | 4 / 0 / 0 / 0 | 424 |
| `circle` | 4 | 4 / 0 / 0 | 2,428 | 4 / 0 / 0 / 0 | 537 |

The kinds were chosen to be hard, so the shares say nothing about what users ask. The two commands never contradicted each other.

**The 17 requests that got slower by more than 100 ms** are misses: seven `purse` (up to 2,397 ms, from 7.6 to 10.0 seconds), five `thick` (up to 1,406 ms), four `digits` and one `strip`. Nearly all of it is the search. The median delay of a miss is 541 ms for `purse` and
723 ms for `thick`. For no kind is the median of all its requests slower.

## 3. Where the work goes

With the command's own limits, times in ms, medians of each kind:

| Part | Time | Remark |
| --- | --- | --- |
| Reading the request | 26 to 211 | grows with the number of guards and unknowns |
| The search, if it answers | 1 to 178 | |
| The search, if it misses | 1 to 877 | at most 1,515 |
| The kernel's check of an answer | 31 to 218 | at most 302 |
| The table's reply | 189 to 21,240 | |

So for an answer the kernel's check often takes longer than the search. The kernel has a heartbeat count of its own there, and used none of the command's.

**Each limit by itself**, by real queries in `Cleap/Tests/M135BTests.lean`: rounds, steps, facts, archive, the length of tables, of the sums in a round and of the last sum. Each stops the search, and the table then answers. Without divisors neither has an answer for
`1 ≤ 5t - 5a - 5b ≤ 4`, and the command still ends with a reply. The five settings beside the usual one, on the 77 requests:

| Setting | Direct answers | Gained | Lost | Misses that the table answers |
| --- | --- | --- | --- | --- |
| usual | 34 | | | 23 of 43 |
| **both sums 1,024 bits** | **44** | **10** | **0** | 15 of 33 |
| 10 steps | 19 | 0 | 15 | 31 of 58 |
| no divisors | 27 | 0 | 7 | 26 of 50 |
| 15 facts | 33 | 1 | 2 | 25 of 44 |
| tables of 128 bits | 27 | 0 | 7 | 30 of 50 |

## 4. How long the kernel takes for long sums

| Longest number in the derivation | Derivations | Median | Most |
| --- | --- | --- | --- |
| under 64 bits | 17 | 118 ms | 231 ms |
| 64 to 255 bits | 7 | 28 ms | 44 ms |
| 256 to 511 bits | 8 | 41 ms | 69 ms |
| 512 bits or more | 1 | 94 ms | 94 ms |

The short numbers take longer only because those requests have more guards and unknowns. There is just one derivation above 512 bits, so I looked further after the run, outside the plan (`wide.py`): for `2c·a = 2c·b + c` the check takes 21 ms with 499 bits, 32 with 997,
30 with 3,322 and 22 with 9,966. **The length of the numbers doesn't matter at these sizes.** The number of guards and unknowns does.

## 5. Smaller heartbeat limits

- **One request is lost, with a limit of 10,000** (a twentieth of the usual one): `thick:9`. The table needs 7,078 and has its answer with `#logic_neg_show`. In `#logic_neg_find` the fast way uses 6,000 first. Its share is 2,500, but the search is one pure
  computation, and Lean checks the limit only after it. With 20,000 nothing is lost.
- In the other direction, `#logic_neg_find` replies to 19 requests with 20,000 where `#logic_neg_show` stops.
- **Some of these are the table's own reply.** `#logic_neg_show` first has the kernel check the reply, which counts on the same heartbeats, and reads the names of the unknowns last. If the check used up the limit, reading a name fails, although the
  reply is there and is checked. `#logic_neg_find` reads the names first. With the usual limit this happens once in the 77 (`digits:9`, where the table needs 216,108).
- I had expected that this would also help the weeks of step LU1 with four times the hours. **It doesn't:** the table alone stops at the limit for the same 12 weeks of 26. They don't get as far as the check.

## 6. The rules of the plan, and what I propose

| Rule | Outcome |
| --- | --- |
| Nothing is lost with the usual limit, and there is no contradiction | **Yes** |
| No command ends in an error | **No.** `#logic_neg_find` ends at Lean's limit for six requests, where the search misses and the table then doesn't finish. `#logic_neg_show` ends there for 15, these six included |
| Each miss names its cause | **No**, for the same six. Lean's message takes the place of the reason |
| Kinds with a median more than 100 ms slower | None. The 17 single requests are in section 2 |
| Longer sums are cheap enough for the kernel: under a second, and under twice the slowest usual check | **Yes**, 231 ms at most, against 302 |

Proposals, for the owner of the command. None is adopted here:

1. **1,024 bits for the last sum and for the sums of a round**: `caps := { table := 1024, rounds := 1024, final := 1024 }`. On the 1,610 requests of the first part this has 100 more answers and loses none.
2. **Keep the reason when the table stops too.** The command could then say that the fast search reached a limit of its own, and that the table reached Lean's.
3. **In `#logic_neg_show`, read the names before the reply** (`NegShow.Asked.text`). A reply that is checked is then never thrown away for want of heartbeats for a name.
4. Not needed now: a heartbeat count of its own for the search. It would help only with limits far below the usual one.

## 7. What this doesn't show

- The sample is small: 77 requests, each timed once for each limit. Differences of a few per cent mean nothing here.
- The first plan ran the table without any limit in the part-by-part runs. One request then didn't end in five minutes. It has had the usual limit since then, and the plan says so. A query with a negative number was also written wrongly and stopped the run once. The files that
  were finished before are not affected by either.
- Only requests without inputs, for any result, were asked. Inputs and requested values are in REPORT-LU4.
- `Probe.lean` calls the command's own functions in the command's order, but it is a copy of that order. The whole commands were timed as they are.
- First unmet obligation: a proof that the command always ends with a reply or a named reason. It is measured, and it is false while Lean's limit can stop the table.

## 8. Running it again

`lake build`, then `scripts/m135b/run.sh DIR` on an idle machine (about 70 minutes). `python3 scripts/m135b/summary.py scripts/m135b/runs.jsonl` prints `recorded.txt` again from the packed runs: one line for each command, and one for each request with its parts.
