# Report: step M193 (a reserve for the final check of "no result")

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1440.md`, M193 (PR 1508) · base: main 9af8c3685, Lean 4.36.0 · rule and theorems: `Cleap/Bridge/M193Final.lean` · tests: `Cleap/Tests/M193Tests.lean` · measurement: `scripts/m193` · trace: `doc/trace/M193.md`

**If each alternative of a query has a contradiction, the kernel checks them all at once, and this check gets only what the searches left. After a search that is over its part that is nothing, and "no result" is thrown away.** In a private version the check never has less than an equal part of an alternative. In 149 requests at six limits no check is stopped any more, no answer is lost and none is wrong.
At the default limit nothing changes. One more request gets its answer at 100,000 heartbeats, three at 50,000 and 13 at 20,000. The check itself is small: at most 32 thousand heartbeats, of the 625 thousand that it has at least at 20,000.
At the default limit no request is slower. At 20,000 the 77 timed requests take 37.9 s and not 42.7 s, and two of them take 0.3 s longer, but they get an answer now.
No command changes. Whether `#logic_neg_find` gets the rule is Tim's to decide.

## 1. The one reserve

| | What the final check may use |
| --- | --- |
| Today (`rest`) | what is left of the fast way |
| This step (`part`) | what is left, and never less than an equal part: `max (limit - used) (limit / alternatives)` |

Step M186A gave each alternative this rule. So there is one rule for all parts, and no new number. It was fixed before the first run, and no other reserve was tried.

**The other kind of reserve doesn't work.** It would keep something back from the alternatives. A search can't be stopped, and once it is over by as much as was kept, nothing is left (`cut_nothing`).

## 2. The bound

`total_within`: with a limit L for the fast way and n alternatives, all parts together use at most

    L + (n + 1) · (L / n) + all overshoots

One L / n of this is the reserve. The last term stays, because nothing bounds what a search uses beyond its part: up to 10,884 thousand here. The bound without it is false, and a test has the counterexample. Another test reaches the bound exactly. In the measured runs the parts used at most 89% of it.

## 3. Answers

Step M186's 95 requests and 54 new ones, all of which have "no result" as the right reply and one expensive alternative at the first, the middle or the last place of 3 or 6.

| Limit, thousand heartbeats | Final checks | Stopped today | Stopped with the reserve | Requests that gain an answer |
| ---: | ---: | ---: | ---: | ---: |
| none | 76 | 0 | 0 | 0 |
| 200,000 (default) | 78 | 0 | 0 | 0 |
| 100,000 | 78 | 1 | 0 | 1 |
| 50,000 | 78 | 3 | 0 | 3 |
| 20,000 | 78 | 13 | 0 | 13 |
| 10,000 | 62 | 13 | 0 | 13 |
| 5,000 | 57 | 52 | 0 | 52 |

- Each stopped check becomes one answer. None was stopped by the kernel's own count.
- No reply is lost, none has another verdict, and none is wrong. The copy with today's rule has the command's text in every run.
- At 100,000 the gain is `no_8_01234567`, and at 50,000 also `no_2_01` and `no_4_0123`: step M186's queries in which every alternative is expensive. `measure.py tables` names all.
- **The place matters little.** At 20,000, with the expensive alternative first, in the middle and last, 21, 21 and 21 answers become 24 of 25, 23 of 24 and 24 of 25.

## 4. What each part uses

In thousands of heartbeats, with the reserve. "Over" is what the worst search used beyond its part. The table comes afterwards, with a part of its own.

| Limit | Most for an alternative | Over, how many and most | Final check: has at least | uses at most | The kernel's count, of | Table: asked, with a reply, most |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| none | 11,510 | none | no limit | 32 | 2,432 | 6, 6, 314,176 |
| 200,000 | 11,510 | 4, 5,259 | 8,514 | 32 | 2,432 of 50,000 | 22, 19, 231,865 |
| 100,000 | 11,510 | 14, 8,384 | 3,125 | 32 | 2,432 of 25,000 | 22, 9, 141,758 |
| 50,000 | 11,510 | 37, 9,946 | 1,562 | 32 | 2,432 of 12,500 | 22, 7, 56,174 |
| 20,000 | 11,510 | 93, 10,884 | 625 | 32 | 2,432 of 5,000 | 41, 8, 21,799 |
| 10,000 | 10,294 | 57, 9,981 | 312 | 12 | 2,122 of 2,500 | 77, 13, 8,154 |
| 5,000 | 8,053 | 69, 7,616 | 156 | 12 | 2,122 of 1,250 | 90, 15, 3,756 |

- **The final check is never over with the reserve.** Today it is over by up to 18, because it has nothing and notices only at its first look.
- **The kernel has its own count, and the reserve doesn't raise it.** Five checks were accepted at 5,000 with a count of 2,085 to 2,122 thousand, where they may have 1,250. Tried by hand, one of them is accepted with a limit of 750 too. So the kernel notices its limit late or not at all in some of its steps. I didn't look for which. No proof is affected, since the limit only says when to give up.
- The table is asked less: 41 times and not 54 at 20,000. None of the tables that aren't needed any more had a reply at that limit.

## 5. Each request without an answer

These have an answer without a limit, and none at the limit. The first reason that fits is counted.

| Reason | 20,000 today | with the reserve | 10,000 today | with the reserve | 5,000 today | with the reserve |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| The final check was stopped | 13 | 0 | 13 | 0 | 52 | 0 |
| A solution was found and not checked: nothing was left for the alternative | 14 | 14 | 18 | 18 | 6 | 6 |
| The request wasn't read in time | 0 | 0 | 24 | 24 | 47 | 47 |
| A search ended at a limit of its own | 2 | 2 | 2 | 2 | 2 | 2 |
| All | 29 | 16 | 57 | 44 | 107 | 55 |

At 100,000 and 50,000 the only reasons are 1 and 3 final checks, and with the reserve none is left.

**The largest rest is the same loss inside an alternative.** Its own search uses up its part, and nothing is left to check the solution that it found: 14 of the 16 at 20,000. The same rule, one level further down, might help. That is another question, and this step didn't try it.

## 6. Interruptions, and checks that stop

All in `M193Tests`:

- An interruption at each search and at the final check reaches the user, with both rules.
- With twice the whole limit used up in a search, today's rule loses "no result" and the reserve keeps it.
- With as much used up in the final check itself, it stops with both rules, and the reply says so.
- A final check that the kernel stops is reported with the kernel's limit, and the table is asked as before.

## 7. Times

The 77 requests with "no result" as the right reply, one process, nothing else running, medians of three:

| Limit | | Median | Slowest | All |
| ---: | --- | ---: | ---: | ---: |
| 200,000 | the command | 193 ms | 4,574 ms | 38.0 s |
| | today's rule in the copy | 193 ms | 4,598 ms | 38.1 s |
| | with the reserve | 192 ms | 4,571 ms | 38.0 s |
| 20,000 | the command | 192 ms | 4,221 ms | 42.7 s |
| | today's rule in the copy | 193 ms | 4,182 ms | 42.7 s |
| | with the reserve | 193 ms | 4,473 ms | 37.9 s |

Slower by more than 100 ms, both at 20,000: `no_8_01234567` (4,182 to 4,473 ms) and `no_4_0123` (2,254 to 2,525 ms). Both get "no result" now, where they had no answer. Nine are faster by more than 100 ms, since the table isn't asked in vain.

## 8. If Tim wants it

One line in `M178Find.search`: the final check runs with `remaining limit used n 0` and not with what is left. A query without alternatives doesn't come there.

Again: `lake build` in `scripts/m193`, then `python3 scripts/m193/measure.py tables scripts/m193/data`.
