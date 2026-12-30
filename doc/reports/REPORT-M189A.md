# Report M189A: the second search in `(changing := x)`

`#logic_neg_find (changing := x)` uses the plain reply's second search too, by Tim's choice "Add it" of 30 December 2026 (14:40 UTC). Base: main with steps M188A and M193A, and step M194A. Rules fixed before the run: `scripts/m189a/PROTOCOL.md`. Records: `scripts/m189a/data`; tables: `scripts/m189a/summary.txt`.

## Result

**More changes are answered exactly, none less, and none wrongly.**

| Requests | Lines about an input | Better | Worse | Wrong |
| --- | ---: | ---: | ---: | ---: |
| 56 hard desks without alternatives, any result | 336 | 54 | 0 | 0 |
| the same desks, one requested number | 112 | 9 | 0 | 0 |
| step M180A's, with alternatives | 596 | 21 | 0 | 0 |
| step M188A's, one requested number | 1,811 | 4 | 0 | 0 |

Each better line is complete now: the number is proved the nearest, or it is proved that no number helps. **Of the recorded requests no line is open any more.** The desks were chosen to be hard, so their share says nothing about a user's queries.

@TIMES@

## 1. What changed

`M167Seek.Question.ask` is the one question that every search for a change asks. It calls `M182Retry.find` now: the first search on the guards as written, and after a miss that a second one may repair, that second search with its smaller limits. `find_keeps` proves that an answer of the first search stays as it is.

The kernel checks each line as before, and the words are the same. Queries without alternatives ask the same question, so they got the second search at the same time. Step M189 hadn't measured them. This step did it first (sections 2 and 4).

## 2. Queries without alternatives

A desk of step M189, with its hard offer alone. Its guards need a long search, and don't know the inputs. So whether they can hold decides each answer, and the judge needs no Lean.

- 26 directions: newly proved that no number helps. 24 of them are step M175's trap.
- 28 directions: newly exact.
- For one requested number: 9 newly exact.
- @LEFT@ directions stay open: the first search used up its steps, or the second one stopped too.

**Why this was measured and not only proved.** `find_keeps` is about one question. Where the first question of a direction was open and is now answered with a plan far away, the search goes on in other ranges. It could then stop where the old one didn't. No line did.

## 3. Requests with alternatives, and for one number

Each changed reply was compared with the one before. The 21 lines are those that step M189 recorded for its copy `retry`, word for word. The 4 are `nearer` with the result 1. `scripts/m180a/check.py` and `scripts/m188a/check.py` expect the exact lines now.

Step M180's record has six more requests as "asked the table". The plain reply answers them since step M182A, and the check had not followed.

## 4. Limits

- After a search that used up its steps there is no second one, as in the plain reply.
- The plain reply also divides the guards by common divisors before its first search. A question about a change doesn't. In step M189 this left nothing behind.
- An open direction still says "the fast search reached one of its own limits" and doesn't name both searches.

Again: `python3 scripts/m189a/measure.py tables scripts/m189a/data`.
