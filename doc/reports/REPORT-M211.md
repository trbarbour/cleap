# Report M211: how an input has to change where names have unknowns of their own

Brief: `doc/TASK-LEAN-AFTER-1570.md`, M211 (PR 1635). Base: main 760a398e6, with steps M198A and M199A. Rules fixed before the run: `scripts/m211/PROTOCOL.md`. Records: `scripts/m211/data`; tables: `scripts/m211/summary.txt`. **No public command changes.**

## Result

In `let y := (let z := free; z ≤ size &> 3 ≤ z &> z); y + y` the unknown `z` belongs to the value of `y`. `#logic_neg_find` reads such a query (step M202A), but `(changing := size)` says "how it has to change isn't read for this query". The private `#m211_find` says there: "size: exactly 2 more is enough (3)".

- **Of 1,131 requests about a change, 840 get a complete line, before 33.** All 239 that the command left open are among them. 78 more, where it said nothing, name a number that is enough and say what is open.
- **None is wrong**, against a count that works from the text of the query and moves nothing. The 33 complete lines keep their words.
- **Every number that is said was asked again directly, and has a result** (718 lines, 233 requests). The number before an exact one has none (640), or stays open (4).
- **A plain question gains too** if a choice follows the name, as in `let team := …; add team team <|> .succ team` (step LU12's example). Of 42 such requests all are answered, before 11.

## 1. What is new

1. **Each alternative is moved by itself** (`M211Each.each`). Step M202 moves the guards of a name only if every result needs the name, and its test says no wherever a choice follows. A case for the choice in that test ("both sides need it") would answer the `team` query. Writing the alternatives out first is
   simpler and does more: an alternative that needs the name is read beside one that doesn't. Step M202's theorem is used as it stands, and the alternatives keep their order (`ways_each`).
2. **The change is read a second time**, if the first reading leaves an alternative out and the second one reads more.
3. **The line is also said where the table answered**, or didn't. An alternative that isn't read leaves the nearest number open, and a number that is enough by another alternative is still enough.

## 2. The answer is about the query as it was written

| Claim | Theorem in `M211Each` |
| --- | --- |
| The alternatives are the same, in the same order, each one moved | `ways_each` |
| A number of the input has a result after the move exactly where it has one before | `works_front` |
| What is excluded, and what is enough, holds of the query as written | `parts_each`, `each_reading` |
| Asked again with the number that is enough, that query has a result, or the requested value | `again`, `again_for` |

The kernel checks a statement about the query as it was written. The moved query is only in the evidence. For one value the guard "the result is this value" is put in before the move, so the same theorem serves both kinds of request. Axioms: `propext` and `Quot.sound`.

## 3. The cases of the brief

All are in `Cleap/Tests/M211Tests.lean`, most with the direct question after them.

| Case | Query | Reply |
| --- | --- | --- |
| One draw, used twice | `twice` | 7 is never a result: "no number helps". Two draws would give 3 + 4 |
| Shadowing | `hidden` | the inner `z` keeps its own guards: 5 for any result, 6 for 10 |
| A guard that may not be moved | `lazy`, `lazyBeside` | nothing needs `y`, whose guard can't hold. "exactly 2 less is enough (3)"; after a move no number would help |
| Asked for in one case of a match | `only` | not moved, not read, and the line says so |
| An unread alternative | `sometimes` | "3 less is enough (2), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open from 4 down to 3" |
| Fixed against any result | `twice`, `team` | for the result 8 the number is further. In 217 pairs of the count it is never nearer than for any result |

## 4. Replies

| Set | Requests | Complete before | now | A number, rest open: before | now | Nothing said: before | now |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| one name, more names | 262 | 0 | 262 | 0 | 0 | 262 | 0 |
| shadowing | 95 | 0 | 95 | 33 | 0 | 62 | 0 |
| choices, and beside a match | 80 | 0 | 64 | 30 | 7 | 50 | 0 |
| step M190's orders | 288 | 0 | 176 | 104 | 49 | 112 | 0 |
| used after a choice | 210 | 0 | 210 | 0 | 0 | 210 | 0 |
| outside | 87 | 0 | 0 | 0 | 0 | 87 | 87 |
| not moved, or a match | 109 | 33 | 33 | 0 | 22 | 76 | 45 |
| all | 1,131 | 33 | 840 | 167 | 78 | 859 | 132 |

The others, 72 before and 81 now, are open without a number.

**Older requests:** all 2,089 lines of step M198A and all 1,818 plain requests of steps M170, M174 and M143A have the same reply as from the command.

## 5. Time

176 requests by lot, medians of four quiet rounds, ms:

| Kind | Requests | Before | Now | Slowest now |
| --- | ---: | ---: | ---: | ---: |
| the line was complete already | 3 | 125 | 126 | 129 |
| nothing said, now complete | 54 | 165 | 394 | 600 |
| a number with the rest open, now complete | 25 | 379 | 827 | 1,098 |
| open, now complete | 11 | 416 | 1,004 | 1,076 |
| nothing said, now with a number | 12 | 634 | 1,210 | 1,758 |
| nothing said, now open | 15 | 757 | 1,411 | 1,818 |
| nothing said, still nothing | 12 | 169 | 224 | 361 |
| plain | 44 | 147 | 152 | 917 |

- **125 of the 176 are more than 100 ms slower, named in `summary.txt`.** 117 of them have a line that is new or complete now, at most 978 ms more (`m190 two_MHA 5 20`). One still says nothing (`outside value 1 1`, 109 ms). Seven are plain requests of step M190's queries, which lose 102 to 164 ms with the same reply.
- **The move itself costs about 70 to 240 ms.** With the same query written by hand with everything in front, the whole reply takes 110 to 208 ms (`by_hand.py`). The kernel works the move out for the reply and for each direction. Writing the moved query out as a term was tried, and it saved nothing: the equation costs as much.

## 6. Limits

- A `match` in the value of a name, or a name that only a `match` asks for, stays unread, and so does a query with more than eight alternatives (87 requests of `outside`, 45 of `alone`).
- An alternative that needs only some of the names gets numbered unknowns ("unknown 1"), as the names are found by counting (30 lines of `uses`). No name is given to the wrong one.
- The truth is known for inputs up to 25. No line says more than that can show except "no number helps", which was compared up to there.

## 7. A question for Tim

Whether `#logic_neg_find` should do these three things: read the change a second time, move each alternative by itself, and say the line where the table answered. `move` in `NegFind.respond` and `M198Seek.changed` would go away with the private command.
