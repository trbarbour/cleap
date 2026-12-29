# Report M178: choices between sums

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M178. Rules fixed before the measurement: `scripts/m178/PROTOCOL.md`. Records: `scripts/m178/runs.jsonl.xz`, read by `measure.py tables`; its output is `scripts/m178/summary.txt`.
Base: main 5a3df3da (#1375). Study only: no public command, default or rule changes.

## Result

A query with a choice between sums can be answered by one search for each alternative. On 44 new requests the private command `#m178_find` answers 38 and `#logic_neg_find` 20. Nothing is lost, no reply is wrong, and the sum of
the times falls from 28.6 to 21.8 s. "No result" is where it matters most: 11 of the 16 requests without a result are settled, instead of 1.

The price is paid where a search stops at its limit. The table is then asked as well, and the four such requests take 0.11 to 0.52 s longer.

## 1. How it works

`M178Ways.ways` lists the alternatives of a query. Each is a whole query without the choice, in the form that step M163 reads.

- **What stands before a choice is in every alternative after it.** `g &> (x <|> y)` has `g &> x` and `g &> y`. `g &> x <|> y` means `(g &> x) <|> y` and has `g &> x` and `y`.
- **A name for a choice is one choice.** With `let x := a <|> b`, `x + x` is `2a` or `2b`, never `a + b`.

`derives_iff` proves that the query derives a value exactly where one of its alternatives does. A reply then rests on one of two theorems, and the kernel evaluates their tests on the query as written:

| Reply | Evidence | Theorem |
| --- | --- | --- |
| "has a result: 6, by alternative 2 of 2, with a = 3" | numbers for that alternative | `shows_sound`, `Shown.yes` |
| "no result at this input, since no alternative has one" | a contradiction for each alternative, no more and no fewer | `excludes_sound` |
| "undecided by the fast search" | for each alternative that has none, its own contradiction (`lacks_sound`), which says nothing about the query | none |

Two choices of the design:

- **Separate searches, not one for all.** Rows of different alternatives can't be put together, since they needn't hold together. So each has its own search, with the command's limits and an equal part of the time that the fast way
  has. No alternative can use up the time of another. What one leaves over isn't passed on.
- **The first alternative with a result ends the search.** One before it that stopped at a limit then doesn't matter. The message doesn't mention it.

## 2. The guard before the choice or inside it

`Cleap/Tests/M178Tests.lean` has the pair of the brief. At most 3 fit into a box, and one box or two are taken:

| Query | need 6 | need 7 |
| --- | --- | --- |
| `both`: `a ≤ 3` stands before the choice | 6, by alternative 2 | no result, with `a ≤ 3` in both contradictions |
| `one`: `a ≤ 3` stands in the first alternative | not asked | 8, by alternative 2, with a = 4 |

`loose` is `one` without the brackets around the first alternative. It is the same query, and the warning for such guards appears as before.

## 3. An alternative whose search stops

| Query | One alternative stops at the search's limit, and | Reply |
| --- | --- | --- |
| `stops`, 4 | the other has a result | "has a result: 4, by alternative 2 of 2" |
| `stops`, 6 | the other has none | undecided, with the limit that stopped the first and the contradiction of the second. Then the table is asked |
| `halts`, 5 | another one stops too, and the third has a result | "has a result: 5, by alternative 3 of 3" |
| `halts`, 6 | another one stops too, and the third has none | undecided |

So a stopped search never becomes "no result".

**The kernel refuses wrong evidence**: a result under another alternative's number, one that is too large by one, evidence against one alternative only, two pieces of evidence exchanged, one of them twice, and one too many.

## 4. New queries

The ten queries of `scripts/m178/Held.lean` were written before anything was asked. Medians of five turns, one Lean process, nothing else running.

| Requests | | answered by `#logic_neg_find` | by `#m178_find` | time of the first | of the second |
| --- | ---: | ---: | ---: | ---: | ---: |
| `ride`, `rideLoose`, `tariff`: two alternatives | 15 | 10 | 15 | 1.7 s | 0.4 s |
| `pack3`, `pairUp`, `eight`: three to eight | 16 | 3 | 16 | 4.7 s | 1.0 s |
| `wall`, `walls`: searches that may stop | 8 | 4 | 4 | 21.2 s | 19.4 s |
| `plain`: no choice | 3 | 3 | 3 | 0.1 s | 0.1 s |
| `nine`: nine alternatives | 2 | 0 | 0 | 0.9 s | 0.9 s |
| all | 44 | 20 | 38 | 28.6 s | 21.8 s |

- **Times by request.** The 35 requests with a choice that `#m178_find` answers take 19 to 233 ms, median 36 ms. `#logic_neg_find` needs 2 to 19 times as long for them.
- **More than 100 ms slower**: `wall(5, 1)` 245 ms, `wall(30, 900)` 162 ms, `walls(5, 1)` 516 ms, `walls(12, 1000)` 114 ms. In all four a search stopped at its limit, which is step M163's known trap: whole boxes with a rest that
  can't be. They have no answer with either command.
- **The texts.** `measure.py` has the guards of each alternative in Python and reads each reply as a person would. All 42 replies of queries that are searched are right.
- **Can that check fail?** Of 168 changed replies it noticed 141. The other 27 are listed in `summary.txt`. In them a number stands for an unknown that the alternative leaves free, the exchanged alternatives say the same about these
  numbers, or the reader can't see the difference: guards that no numbers satisfy imply everything. The kernel's check doesn't depend on this reader.
- **No choice, same reply**: `plain` has the text of `#logic_neg_find` for its three inputs, and takes 6 to 9 ms longer.

The run took 6 minutes. The protocol allowed 15.

## 5. What isn't read

- **Unknowns that are bound in the value of a name**, as in `let x := ((let p := free; …) <|> (let q := free; …))` (`inner` in the tests). Step M163's reader takes no such name, with a choice or without. This is the first obligation that isn't
  met. The value's unknowns and guards would have to move in front of the name, with a proof that this changes nothing.
- **More than eight alternatives.** `count` says how many there are before they are written out, since named choices multiply. `nine` goes to the table at once, which costs 1 ms.
- **A requested value.** The brief asks for any result only.

## 6. Evidence and checks

- No theorem uses more than `propext` and `Quot.sound`.
- The control for changed replies was added to `measure.py` after the run. The requests, the runs and the rules are as they were.
- After the run `unknowns`, which reads the displayed names, was rewritten without `partial`. All 44 requests were asked once more in all three ways, and every text is the one that was measured.
- On the base: the whole build with `--wfail`, `lake test`, the inventory, the pins and the cheap checks. No public message changes.

## 7. For Tim, later

A public change would be a new question. The numbers above speak for it: nothing lost, 18 more answers of 44, less time in all, and a price of up to half a second where nothing is found.
