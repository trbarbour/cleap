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

On these hard desks 224 commands take 154 s instead of 151 s together, and the middle one 361 ms instead of 344. 35 are more than 100 ms slower, by 0.6 s at most, and 22 are more than 100 ms faster. Where no search stops the same searches run as before (`find_keeps`).

## 1. What changed

`M167Seek.Question.ask` is the one question that every search for a change asks. It calls `M182Retry.find` now: the first search on the guards as written, and after a miss that a second one may repair, that second search with its smaller limits. `find_keeps` proves that an answer of the first search stays as it is.

The kernel checks each line as before, and the words are the same. Queries without alternatives ask the same question, so they got the second search at the same time. Step M189 hadn't measured them. This step did it first (sections 2 and 4).

## 2. Queries without alternatives

A desk of step M189, with its hard offer alone. Its guards need a long search, and don't know the inputs. So whether they can hold decides each answer, and the judge needs no Lean.

- 26 directions: newly proved that no number helps. 22 of them are step M175's trap.
- 28 directions: newly exact.
- For one requested number: 9 newly exact.
- 42 directions stay open, and 11 for one requested number: the first search used up its steps, or the second one stopped too.

**Why this was measured and not only proved.** `find_keeps` is about one question. Where the first question of a direction was open and is now answered with a plan far away, the search goes on in other ranges. It could then stop where the old one didn't. No line did.

## 3. Requests with alternatives, and for one number

Each changed reply was compared with the one before. The 21 lines are those that step M189 recorded for its copy `retry`, word for word. The 4 are `nearer` with the result 1. `scripts/m180a/check.py` and `scripts/m188a/check.py` expect the exact lines now.

Step M180's record has six more requests as "asked the table". The plain reply answers them since step M182A, and the check had not followed.

## 4. Times

The whole command with its plain reply, at (8, 4), one process, nothing else running, medians of three. A second search costs up to 0.6 s where it runs. It often saves time too, because an answered question ends the search earlier. These are the 35 that are more than 100 ms slower. 20 of them have a better answer now.

| Desk | Request | Input | Before, ms | Now, ms |
| --- | --- | --- | ---: | ---: |
| drawn17 | any | `need` | 696 | 1288 |
| long_held14 | any | `need` | 1315 | 1827 |
| drawn14 | any | `need` | 532 | 949 |
| long_no | any | `need` | 1795 | 2161 |
| drawn14 | one number | `need` | 570 | 929 |
| drawn7 | one number | `need` | 541 | 898 |
| drawn10 | one number | `need` | 463 | 811 |
| drawn3 | any | `need` | 1321 | 1665 |
| drawn20 | one number | `need` | 552 | 834 |
| drawn18 | any | `need` | 296 | 570 |
| drawn9 | any | `need` | 511 | 778 |
| long_held15 | one number | `need` | 3375 | 3635 |
| drawn20 | any | `need` | 501 | 752 |
| drawn10 | any | `need` | 381 | 627 |
| drawn21 | any | `need` | 344 | 570 |
| drawn6 | any | `need` | 1419 | 1637 |
| drawn12 | one number | `need` | 344 | 559 |
| drawn19 | any | `need` | 521 | 726 |
| drawn18 | one number | `need` | 393 | 593 |
| drawn15 | any | `need` | 258 | 453 |
| trap1 | any | `need` | 561 | 754 |
| drawn12 | any | `need` | 230 | 422 |
| drawn23 | one number | `need` | 317 | 507 |
| long_held16 | any | `need` | 1751 | 1932 |
| drawn7 | any | `need` | 455 | 629 |
| drawn22 | any | `need` | 263 | 426 |
| long_held2 | one number | `need` | 723 | 885 |
| drawn11 | any | `need` | 534 | 694 |
| long_held1 | any | `need` | 2101 | 2252 |
| long_no | one number | `cap` | 1085 | 1236 |
| long_held14 | one number | `need` | 819 | 967 |
| drawn23 | any | `need` | 306 | 436 |
| drawn16 | any | `need` | 297 | 420 |
| drawn5 | any | `cap` | 681 | 786 |
| drawn15 | one number | `need` | 363 | 466 |

Step M189 timed the queries with alternatives: 385 lines took 121 s instead of 135 s.

## 5. Limits

- After a search that used up its steps there is no second one, as in the plain reply.
- The plain reply also divides the guards by common divisors before its first search. A question about a change doesn't. In step M189 this left nothing behind.
- An open direction still says "the fast search reached one of its own limits" and doesn't name both searches.

Again: `python3 scripts/m189a/measure.py tables scripts/m189a/data`.
