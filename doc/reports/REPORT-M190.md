# Report M190: a query with choices where one alternative isn't read

Brief: `doc/TASK-LEAN-AFTER-1440.md`, M190. Base: main 9af8c368. Rules fixed before the run: `scripts/m190/PROTOCOL.md`; numbers: `scripts/m190/summary.txt`. A study: no public command changes.

`#logic_neg_find` reads each alternative of a query with choices as rows of guards. If one can't be read, such as one whose result is a `match`, the whole query goes to the table. The private `#m190_find` searches the alternatives that are read.

**Since step M190A `#logic_neg_find` does this itself** (`doc/reports/REPORT-M190A.md`), and `#m190_find` is gone. The programs in `scripts/m190` ran with the private command at commit f60b7d8b.

## 1. Result

- **24 more requests are answered** of 243 new ones: 123, before 99. None is lost, and no reply is wrong.
- **Where a readable alternative has what is asked for, the reply takes a quarter of the time**: 143 ms in place of 561 (medians of 114 requests).
- **Where the table is asked in the end, the reply takes longer**: by 88 ms where it stays open, by 65 ms where the table says no (medians). Almost all of it is the kernel's check of what the message tells of each alternative. If a search stops at its limits it is
  more, up to 1.5 s.
- **The order of the alternatives changes no answer**, in either command.
- In the recorded requests, only one query has such an alternative (`unreadSide`). It keeps its answer.

## 2. Why this is sound

- **A result of one alternative is a result of the query, whatever the others are** (`M190Ways.into`, for any result and for one value). The place in the list of alternatives is the injection. The kernel checks the reply on the query as it was written, by the
  statements of steps M178 and M179, which never spoke of the other alternatives. So nothing new is trusted. A wrong place, a wrong number, and a result from the unread alternative are refused (`M190Tests`).
- **"No result" can't be said while an alternative isn't read.** No evidence is accepted for it (`unread_any`), nor for "this value is excluded" (`unread_value`). `M190Tests.blind_open` is a query whose only readable alternative has no result, while the query has one.
- So the search ends with a result or with no reply. Then the table is asked, as before, with its own certificate. The message first says what is known of each alternative:

```
undecided by the fast search:
alternative 1 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 4·a + 6·b ≤ 7
  guard 1: 7 ≤ 4·a + 6·b
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
```

- `perm_iff`: queries with the same alternatives in another order have the same results.

## 3. The requests

45 queries. The alternatives that aren't read are a match as the result, a match behind a name that a guard uses, and an unknown bound inside the value of a name. Each stands at every place. The truth is worked out in Python without Lean, and all 234 texts
of the search were read back: names, numbers, place and guards are right.

| Set | Requests | Answered before | Now | s before | s now |
| --- | --- | --- | --- | --- | --- |
| two easy alternatives and one unread, six orders | 144 | 60 | 78 | 113.0 | 85.4 |
| an equation or a shared number, and one unread | 48 | 12 | 18 | 43.7 | 34.3 |
| with the trap of step M178 | 18 | 12 | 12 | 25.0 | 17.3 |
| two unread | 24 | 12 | 12 | 16.7 | 12.5 |
| controls: none is read, or nine alternatives | 9 | 3 | 3 | 5.4 | 5.5 |
| all | 243 | 99 | 123 | 203.8 | 155.0 |

The 24 new answers: the value 3 of the easy queries (18), and any result where two unknowns share a number (6). The controls keep their text word for word.

**The table is better than I expected.** It answers most of these requests with a result too. Where a readable alternative has one, the search is chiefly faster, and it adds an answer for one request in five (24 of 114).

**One set wasn't what the protocol says.** The trap was chosen because its search stopped at the limits. Since step M182A it has evidence. So 24 requests were added after the freeze, reported apart: `knapsack`, with an equation whose search does stop,
and `shared` (section 5). None gained or lost an answer.

## 4. Cost where the table is asked

| How the request ends | Requests | ms before | now | before again |
| --- | --- | --- | --- | --- |
| a result, by the search | 114 | 561 | 143 | 558 |
| no result, by the table | 6 | 728 | 793 | 730 |
| open | 114 | 949 | 1,037 | 958 |
| open, added after the freeze | 12 | 2,834 | 3,271 | 2,882 |

30 of the requests that end with the table, taken apart (medians): the request is read in 74 ms and again in 2, the searches take 1, **the kernel's check of what is told 61**, and the table 591. Heartbeats rise by about 20 thousand only, since they don't
count the kernel's work.

**Slower by more than 100 ms**: 51 requests of the 243 and 11 of the 24, all of which end with the table. `summary.txt` names each. The largest are `easy BAM(2)` for 12 with 382 ms, and `knapsack AMK(4)` with 1,505. Single numbers are rough: the command differs from
itself by up to 489 and 807 ms in these runs. In heartbeats the 12 late requests that stay open cost 0.3 to 11% more.

The frozen rule asked for new answers, no loss, and a median of at most 100 ms for the fallback. All three hold on the frozen set. On the late set the median is 437 ms, where a search is hard and the table takes seconds as well.

## 5. The first thing that is missing

**Evidence in two parts.** In `M190Tests.shared` the search has evidence against the first alternative, which the table can't settle. The second has a match, and the table can settle it (`alone`). The query has no result, and both commands leave it open, because
nothing puts the two together. By `M179Ways.no_iff` evidence of any kind against each alternative is enough. What is missing is a way to ask the table's checker about one alternative of the query.

Also not covered: more than eight alternatives, a choice inside a match, and `(changing := x)`.

## 6. For Tim

Should `#logic_neg_find` search the alternatives that it can read? It would take over the search with `none` for an unread alternative, and read the request once. I recommend it: new answers, faster replies, and a message that says which alternative is in the way,
for about 60 to 90 ms where the table is asked in the end.
