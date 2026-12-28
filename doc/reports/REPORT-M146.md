# Step M146: when `#logic_neg_show` reads the names

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M146 (PR 1201). Base: 087b1f36. Trace: `doc/trace/M146.md`. Plan, committed before the run: `scripts/m146/PROTOCOL.md`.

`#logic_neg_show` settles the answer, records the table's reply with the kernel's check, reads the names of the unknowns, and writes the text. The names come last. The trial reads them before the record, or before the answer is settled, in private copies of the command. It changes nothing else.

## 1. Result

**Read earlier, the names never cost an answer, and one more request has its reply.** In 508 requests today's command replies 435 times, and both new orders give the same bytes each time. `digits:9` stops today with Lean's message about its limit, after its reply was checked. In both new orders the reply is shown.

**The gain is near the limit only.** The kernel's check may go beyond the command's limit, by about a third of the command's whole work in the requests tried. Today the first name after it then stops the command. So today the limit must cover the kernel's check too, and in the new orders it needn't: the eight requests at the edge need 29 to 36% less.

**Reading names costs nothing worth saving**: 0.4 ms in the median, and at most 3.6 ms, of a command that can take seconds.

**One failure moves earlier.** If the names can't be read *and* the reply can't be confirmed, today's message is about the reply, and the new orders' is about the names. Section 4 has the details.

**I recommend reading the names before the record.** It changes the order of two reads in `Asked.text` of `NegShow.lean`:

```lean
  let ops ← operandNames asked.type.getAppArgs
  return (← asked.record settled).text ops
```

Reading them before the settlement too would gain nothing more, since that takes 2 to 11 ms and stayed far below every limit. The brief allows no public change here. It is for the command's owner and Tim.

## 2. The parts, in today's order

Medians, and in brackets the most. A heartbeat here is one of Lean's thousands, of which a command has 200,000.

| Requests | Settle, ms | Record, ms | Names, ms | Text, ms | Record, heartbeats | Names, heartbeats |
| --- | --: | --: | --: | --: | --: | --: |
| 77 of `sample` | 2.3 (5.2) | 2,629 (29,737) | 0.4 (1.1) | 0.4 (2.9) | 22,519 (216,528) | 0 (0) |
| 16 of `hard` | 2.0 (3.9) | 649 (1,333) | 0.3 (1.8) | 0.2 (1.3) | 5,330 (10,425) | 0 (0) |
| 299 of `places` | 2.1 (11.0) | 164 (21,753) | 0.4 (3.6) | 0.2 (2.7) | 1,024 (154,271) | 0 (1) |
| 26 of `weeks 1` | 3.6 (5.8) | 2,727 (9,419) | 1.1 (2.6) | 0.5 (1.5) | 17,324 (59,928) | 1 (2) |
| 26 of `weeks 4` | 3.7 (6.2) | 9,633 (28,542) | 1.1 (1.9) | 0.2 (0.7) | 56,110 (200,000) | 1 (1) |
| 26 of `weeks 60` | 3.3 (4.6) | 8,977 (27,633) | 1.3 (2.2) | 0.3 (0.6) | 70,116 (200,000) | 1 (1) |

Only the requests that are accepted have parts. The reading of the request itself took 2.3 (383.5) ms. 34 of the 470 stopped in the record. The longest list has 29 names.

## 3. The command at the usual limit

| Requests | Asked | With a reply today | Stopped by a limit today | Another error today | With names first |
| --- | --: | --: | --: | --: | --- |
| `sample`, the 77 of step M135 | 77 | 62 | 15 | 0 | one more reply, `digits:9` |
| `hard`, step LU4 | 20 | 16 | 4 (recursion depth) | 0 | the same |
| `places`, step LU4 | 333 | 299 | 0 | 34 | the same |
| `weeks`, step LU4 | 78 | 58 | 20 | 0 | the same |

Replies and errors were compared by their bytes. The only text that differs is that of `digits:9`. The other 14 of `sample` and the 20 weeks stop within the reading of the reply, in every order. The 34 errors aren't closed terms, as in step M145.

`digits:9` uses 216,552 heartbeats today, of a limit of 200,000, and 216,522 and 216,585 in the new orders.

## 4. The edges

For each order, the least limit with a reply. At each of these limits, at one less and at one more, every order was asked again.

| Request | Today | Before the record | Before the settlement | Less |
| --- | --: | --: | --: | --: |
| `digits:0` | 925 | 622 | 622 | 33% |
| `twos:10^5` | 5,443 | 3,836 | 3,836 | 30% |
| `twos:10^308` | 6,284 | 4,018 | 4,018 | 36% |
| `circle:0` | 7,111 | 4,628 | 4,628 | 35% |
| `strip:5` | 22,546 | 15,990 | 15,990 | 29% |
| `purse:0` | 34,742 | 23,347 | 23,347 | 33% |
| `digits:14` | 148,578 | 103,676 | 103,676 | 30% |
| `digits:9` | 216,553 | 151,104 | 151,104 | 30% |

Between the two numbers today's command stops, although its reply is checked, and both new orders reply. Below the lower one all three stop, and from the higher one on all three reply with one text. **No limit was found at which only today's order replies.**

**Which failures move earlier:**

1. **Names that can't be read** (a query with the names' record and no source, `forged` in `Cleap/Tests/M146Names.lean`). Today this is reported after the record. In the new orders it comes before the record, or before the settlement. The message is the same, and it comes without the wait.
2. **So it goes before every failure of the record**: a refusal by the kernel, a reply that can't be read or isn't of the expected form, an answer over another library, and Lean's limit or recursion depth in the record. Where both faults are there, today's message is about the record and the new one about the names. The test does this with a
   refusal by the kernel. **In the 508 requests it never happened.** It takes a generated query whose source is missing.
3. **A limit reached while names are read** can now be met only if the work before the record used it up. Today it can also be met after the check.

A query that wasn't generated has no names, in every order: `unknown 1`. That isn't a failure.

**Why nothing can be lost is a theorem about work under a limit** (`sooner`). A last part that looks at the limit when it ends can go to any earlier place, and work that came to its end still does. For a part that doesn't look this is false (`sooner_needs`), and `sooner_gains` is the case of `digits:9`.

## 5. The rules of the plan

| Rule | Outcome |
| --- | --- |
| The same bytes wherever today's command replies | **Yes**: 435 requests, 870 comparisons |
| No answer lost at 200,000 | **Yes**, and `digits:9` gained |
| Each difference at an edge is named, with the part that stopped | Section 4. Today it is the first name after the check |
| Every request whose median is more than 100 ms higher is named | 121 medians, below. None with more work |
| The failures that move earlier are stated | Section 4 |

**The 121 higher medians are the clock.** The heartbeats of the orders differ by at most 40 of up to 217,000, and 137 other medians are more than 100 ms *lower* than today's. The three orders took 1,705, 1,737 and 1,708 seconds in all. Most of these requests were asked once in each order, and the last ones beside other work (section 6).
Each entry has the milliseconds more, for `r` (before the record) and `s` (before the settlement), and today's.

- **`sample`**: `twos:10^77` r 368 (of 719); `twos:10^308` s 253 (of 687); `twos:100001` r 103 (of 738); `strip:809` s 129 (of 3,028); `strip:907` r 459 (of 3,166); `purse:1` r 958 (of 15,311); `purse:4` r 1,764 (of 6,414); `purse:6` s 111 (of 6,171); `thick:0` r 213 (of 21,680); `thick:3` s 421 (of 22,245); `thick:4` r 552, s 717 (of 20,905); `thick:5` r 558 (of 22,178); `thick:8` r 142, s 854 (of 22,515); `thick:10` s 2,321 (of 24,045); `digits:9` r 942 (of 31,238); `digits:11` s 586 (of 17,247); `digits:19` r 144 (of 816); `digits:22` r 595, s 558 (of 21,459); `crowd:2` r 302, s 163 (of 20,344).
- **`places`**: `round3, 89` s 321 (of 5,974); `round3, 162` s 429 (of 7,113); `halves, 165` r 1,030, s 1,035 (of 10,296); `M11Client.odd, 633` s 109 (of 2,893); `round3, 747` r 229, s 231 (of 6,341); `pinned, 748` r 428, s 408 (of 7,699); `pinned, 749` r 289, s 785 (of 7,363); `later, 111` s 217 (of 1,514); `crowded, 145` s 190 (of 1,550); `crowded, 147` r 225, s 244 (of 1,429); `gap, 149` s 641 (of 4,564); `pinned, 182` r 1,303, s 239 (of 8,666); `pinnedBy, 188` s 379 (of 8,067); `priced, 250` r 1,736 (of 27,325); `sides, 582` s 246 (of 1,302); `unreadSide, 585` r 120, s 105 (of 284); `M7Client.parity, 588` r 292, s 182 (of 989); `tail, 592` r 175 (of 1,276); `sides, 600` r 103, s 323 (of 1,463); `M7Client.climb, 603` r 213 (of 904).
- **`weeks 1`**: `adaWeek+1` r 143 (of 1,914); `benWeek+1` s 129 (of 2,116); `adaFri-1` r 1,469 (of 7,117); `benMon-1` s 494 (of 2,229); `benTue-1` s 200 (of 2,601); `benThu-1` r 2,428 (of 6,461); `benFri+1` r 898 (of 2,065); `need-1` r 516 (of 1,929); `adaMon-1` s 775 (of 1,936); `adaTue-1` s 770 (of 2,175); `adaWed+1` r 312, s 226 (of 2,565); `adaFri+1` s 894 (of 2,301); `benTue+1` r 483, s 652 (of 2,630); `benWed+1` r 510 (of 2,459); `benThu+1` r 134, s 675 (of 2,216).
- **`weeks 4`**: `base` r 134 (of 6,945); `need+1` s 939 (of 6,392); `adaWeek+1` r 2,223, s 352 (of 7,249); `benWeek+1` r 1,041, s 1,661 (of 7,832); `adaTue+1` r 117, s 1,183 (of 7,483); `adaThu-1` r 4,643, s 10,861 (of 23,400); `adaFri-1` s 7,345 (of 27,767); `benMon-1` r 654 (of 7,136); `benWed-1` r 3,663 (of 24,910); `benFri+1` r 1,617 (of 7,416); `adaWeek-1` r 2,945 (of 26,404); `benWeek-1` r 6,647 (of 27,243); `adaTue-1` r 136, s 276 (of 6,241); `adaThu+1` r 7,642 (of 25,865); `benMon+1` r 4,985 (of 25,307); `benWed+1` s 1,615 (of 10,325); `benThu+1` r 8,158, s 11,315 (of 24,100); `benTue=0` r 858, s 1,707 (of 23,468).
- **`weeks 60`**: `base` r 892, s 403 (of 10,701); `need+1` r 578 (of 30,705); `adaWeek+1` r 1,419, s 384 (of 9,045); `benWeek+1` r 1,343, s 411 (of 9,171); `adaThu-1` s 2,259 (of 21,066); `adaFri-1` r 552 (of 21,028); `benTue-1` r 978 (of 9,900); `benThu-1` r 444, s 601 (of 21,114); `benFri+1` r 513, s 293 (of 8,956); `benWeek-1` r 5,394 (of 22,351); `adaMon-1` s 617 (of 4,365); `adaTue-1` r 261, s 573 (of 7,984); `adaWed+1` r 232, s 125 (of 10,502); `adaThu+1` r 144, s 242 (of 9,879); `benThu+1` r 124, s 167 (of 8,945); `benTue=0` r 501, s 161 (of 21,663).

## 6. What this doesn't show

- **The clock is rough.** The two files of weeks ran side by side, at first beside a file of clients' requests and later beside the edges. The plan wanted them one after another. I changed this to come to an end, as the heartbeats and the texts don't depend on it. A difference of a few per cent in time can't be excluded from the times, only from the heartbeats.
- **Each run had a thread of its own.** The kernel counts heartbeats for each thread and goes on counting from check to check (step M116). In a file with many such commands the kernel can therefore stop a later one earlier, in every order. In the first trial the least limits rose from run to run for this reason. No order repairs that.
- **`sooner` is about costs, not about Lean's program.** That reading names looks at the limit is seen in the runs and isn't proved. A name read earlier also adds its cost, at most 2 of 200,000 here, to what the record finds used.
- The trace's record has the usual limit, counted from its own start. The plan says why this was changed during the run.
- At the edges only eight requests were tried, all made by a program. The controls and the clients' requests have the nontrivial names.
- **Other changes:** on main since the base, step LU4's repair (`55138d7f`) changed `NegFind.lean`, and nothing changed `NegShow.lean`. No pull request was open at 01:50 UTC on 28 December, and among the 80 newest branches that aren't merged none changes them. `#logic_neg_find` reads the names first already.
- First unmet obligation: a proof that Lean's own `operandNames` looks at the limit when it ends, or a command whose limit holds for the kernel's check too. The second would answer less.

## 7. Running it again

```bash
lake build --wfail Cleap.Tests.M146Names       # the model, the controls and their messages
python3 scripts/m146/summary.py read           # the tables, from runs.jsonl; the same as recorded.txt
scripts/m146/run.sh DIR                        # everything again, about four hours; a run that was stopped goes on
```

`runs.jsonl` has every run: its request, order, limit, time, heartbeats, verdict, and the hash of its text.
