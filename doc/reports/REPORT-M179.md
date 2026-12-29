# Report M179: asking a query with choices for one value

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M179. Rules fixed before the measurement: `scripts/m179/PROTOCOL.md`. Records: `scripts/m179/data`, read by `measure.py tables`; its output is `scripts/m179/summary.txt`.
Base: main 792233c3 (#1437). Study only: no public command, default or rule changes.

## Result

`#logic_neg_find` can display a number for a query with a choice between sums and then not take that number back as a requested value: only the table is asked. The private `#m179_find` searches each alternative for the value.

Of 182 requests for a value it answers 174, and `#logic_neg_find` 117. **Nothing is lost and no reply is wrong.** The times add up to 28 s instead of 137 s. All 40 displayed numbers are accepted when they are asked back, instead of 30.

## 1. How it works

The parts are those of steps M170 and M178A. The alternatives of the query come from `M178Ways.ways`. Each gets the rows of its guards and the two rows of the value from `M170Value.valueRows`, and then a search of its own with the
command's limits and an equal part of its time.

`M179Ways.yes_iff` proves that **a value is a result of the query exactly where one of its alternatives has it**. One theorem covers any result and one value. The kernel evaluates the tests on the query as written:

| Reply | Evidence | Theorem |
| --- | --- | --- |
| "has a result: 6, by alternative 1 of 2, with a = 3" | numbers for that alternative, and the result is the requested one | `shows_sound`, `Shown.yes` |
| "this value is excluded, since no alternative has it" | a contradiction for each alternative, for this value | `excludes_sound`, `no_iff` |
| "undecided by the fast search" | for each alternative that can't have it, its own contradiction (`lacks_sound`), which says nothing about the query | none |

- **`asked_back`**: a number displayed for any result is accepted as a value, with the same alternative and the same private numbers. The search may still show another alternative or other numbers.
- **One value, two alternatives**: in `twice`, 6 is `2·a` with `a = 3` and `3·a` with `a = 2`. The first alternative is named. The kernel accepts either witness, but only for its own alternative.
- **A value can decide an alternative that stays open for any result.** The search in the first alternative of `stops` ends at its limits. With the value 6 for `a` it finds the contradiction.

## 2. Replies

Before and now, by what answered:

| | requests |
| --- | --- |
| **settled gains**: open before, answered by the search now | 57 |
| **direct gains**: answered by the table before, by the search now | 108 |
| answered by the search in both, with the same text | 5 |
| answered by the table in both | 4 |
| open in both | 8 |

`measure.py` read 171 replies of the search from their text alone, against the queries' guards in Python. All are right.

**One truth in the fixed list was wrong, not the reply.** For `fares` with 3,000,000,000 places I had written that 2,399,999,997 is no result. The reply named `a = 1199999998` in the first alternative, and `2·a + 1` is that number.
The list is corrected, with a note, and the request stayed in the count.

**What the command answered already is unchanged:**

- Steps M170's and M174's 877 requests: 829 have the text that step M178A recorded, among them all 480 values that the search answered. The other 48 are values of queries with a choice: none is lost.
- Step M143A's 941 recorded requests: 892 have the same reply. The other 49 are values of queries with a choice: two were open and are answered, and 47 have the same answer from the search. Heartbeats fall by 4.1%.

## 3. Times

Medians of three repeats, one Lean process, nothing else running. Seconds.

| requests | | answered before | now | before | now | before, again |
| --- | --- | --- | --- | --- | --- | --- |
| step M178's, asked for values | 71 | 44 | 69 | 77.9 | 9.1 | 75.5 |
| searches that stop, from step M178's tests | 6 | 6 | 6 | 10.2 | 0.6 | 10.2 |
| step M174's queries of this form | 35 | 26 | 32 | 10.9 | 2.8 | 11.0 |
| held out | 70 | 41 | 67 | 38.0 | 15.5 | 38.1 |

Two medians are more than 100 ms higher:

- **`jam(4)` asked for 8**: 2,390 to 2,704 ms. One alternative's search stops at its limits, and the table is asked after it, as before. It is open in both. This is a real cost.
- **`ninth(6)` asked for 10**: 1,718 to 2,347 ms. It has nine alternatives and isn't searched. The heartbeats are the same within 0.5%, and `#logic_neg_find` itself took 1.6 to 2.5 s for it. Asked eleven more times in turn, outside the
  protocol, the medians were 1,581 and 1,606 ms. So this one is noise.

The private command reads such a request twice, first as `#logic_neg_find` does. An adoption would read it once.

## 4. What stays open

- **More than eight alternatives** (`nine`, `ninth`): the table is asked, and the message gives their number.
- **An alternative that step M170 doesn't read**, such as a `match` (`capped`, `unreadSide`). It keeps the whole query from the search, also where another alternative has the value. That is the first unmet obligation, and it is the same
  for any result.
- **Unknowns bound inside the value of a name** (`inner`), as in step M178.
- An alternative whose search stops, beside others without the value (`jam`, `stuck`).

## 5. For a decision

By the rules fixed before the run this is worth a proposal: `#logic_neg_find` would search the alternatives for a requested value too. The parts would be `M179Ways`, one more case in `NegFind.problem`, and the requested number in
`M178Find`. Step LU9's page describes today's fallback and would change with it. The choice is Tim's.
