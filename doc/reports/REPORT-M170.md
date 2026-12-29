# Report M170: ask for the number just displayed

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M170. Rules fixed before the comparison: `scripts/m170/PROTOCOL.md`. Records: `scripts/m170/data`, read by `measure.py tables`; its output is `scripts/m170/summary.txt`. Base: main
5a3df3da (#1375). Study only: no command, default or rule changes.

## Result

`#logic_neg_find` can say "has a result: 6" and then leave "is 6 a result?" open. Step M163's reader, which already serves "any result", closes that gap: **266 of 743 requests for a value are new answers, and all of them are
open today**. No verdict is lost, changed or wrong. The 388 requests that the search answers today get the same reply word for word.

Unlike step M164's way it doesn't cost time but **saves it: what is answered today takes 36% less time** (13.9 s instead of 21.7 s, limit: 5% more). Both of Ada's requests that failed step M164 are faster too. No request is more than 100 ms
slower.

By the rule fixed beforehand the best place is `every`: **one reader for all requested values**, in place of the two that the command has. Whether the command learns this is a question for Tim.

## 1. Answers

Three places for the new reader were compared with today's command. `fallback`: only where today's two readers give up because of the query's form. `second`: wherever the result is written out as one sum today, which is where
step M164 put its reader. `every`: all requested values.

| set | requests | by the search: today | in each of the three places |
| --- | --- | --- | --- |
| step M164's: step M143's nine sets | 432 | 374 | 374 |
| step M164's: `named` | 137 | 11 | 109 |
| step M164's: `undefined` | 3 | 0 | 0 |
| new: `back` | 171 | 3 | 171 |
| all | 743 | 388 | 654 |

- Step M164's 98 new answers are among them, with the same verdicts.
- **31 numbers that the command displayed for any result were asked back.** Today 5 of them are answered, now all 31 are, and each is a result.
- The three places give the same reply to every request, also where the table is asked. Private numbers, rows, derivation, names and text are the same as today's wherever today has an answer from the search.
- **89 requests go to the table as before**, with the whole reply unchanged: 72 for the query's form (a choice, a `match`), 7 that bring their own answer, 7 with an undefined input, 3 listings.

## 2. What is proved

- `rows_iff`: the requested number is a result at the actual input exactly when some numbers satisfy the guards' rows and the two rows of the value.
- `pair_iff`: at numbers that satisfy the guards the query has one result, and the two rows hold exactly when it is the requested one.
- `asked_back`: what "any result" shows, the request for that value shows, with the same private numbers. So 31 of 31 isn't luck.
- `covers`: whatever the command's two readers of a value read today, this one reads. So nothing can be lost by dropping them.

The kernel's 3,628 verdicts on right and changed evidence are what Python says. Where exchanged or zero numbers were accepted (22 times), they were right.

## 3. Names and hard cases

All 280 replies about queries with known conditions were read from their text alone and are right. Among them: two unknowns with one name and an unknown bound after a guard (`shades`, `quoted`, `ladder`), values between two results,
numbers of 31 digits. A total that is doubled 125 times has its two rows and its witness checked by the kernel in `M170Tests`; `#logic_graph` stops long before that.

## 4. Times

Medians of three repeats, one Lean process, nothing else running. In seconds.

| requests | | today | `fallback` | `second` | `every` | today, once more |
| --- | --- | --- | --- | --- | --- | --- |
| answered by the search today | 143 | 21.7 | 21.7 | 14.0 | 13.9 | 21.7 |
| new | 266 | 70.1 | 35.1 | 28.7 | 28.7 | 70.3 |
| left to the table | 40 | 14.1 | 14.8 | 14.2 | 14.2 | 14.1 |

In heartbeats, which don't depend on the computer, the first line is 27.5% less for `every`. I think the gain comes from this: the query isn't rewritten with its result as one sum, so neither `MetaM` nor the kernel has to work out a
second query. I didn't measure the parts apart.

**Ada's two hours**, in milliseconds:

| request | today | step M164's reader, then | `fallback` | `second` | `every` |
| --- | --- | --- | --- | --- | --- |
| seven hours | 1,534 | 1,923 (1,606 without it) | 1,543 | 1,058 | 1,035 |
| nine hours | 1,027 | 1,451 (1,348 without it) | 1,040 | 864 | 846 |

**The nine slower requests of step M163A** ask for any result, which no variant touches. They take 444 to 487 ms in all ways. Asked for a value instead, the same whole boxes are all answered (46 requests in `back`): the requested
number fixes the total, and then the search doesn't stop at its limit. Why it stops without that is step M174's question.

**More than 100 ms slower than today: none**, in any place. `fallback` takes 5% more time where the table is asked in the end, since it reads such a query three times.

## 5. What follows from it

- `fallback` was expected to be the careful choice. It keeps today's answers at today's cost, but it is the slowest place, and it leaves the command with three readers of a value.
- `every` leaves one, and `NegFind.problem` gets shorter: `M143Flat.flat`, `M143Sums.sumRows` and their claim are no longer asked. I recommend it.
- Not measured: the same reader for "any result" of a plain query, the last place where another one is asked. Then the command would have one reader for everything.

First unmet obligation: a choice between two totals (`fork`, `chosen`) is still not read.

## 6. Checked

- `Cleap/Tests/M170Tests.lean`: the displayed number asked back and its two neighbours, the cases of section 3, three replies of the table, six replies equal to the command's, fourteen pieces of evidence, a total doubled 125 times,
  and a theorem about all results of a query (`bounded_values`). Axioms: `propext` and `Quot.sound`.
- To run again: `cd scripts/m170 && lake build`, then `python3 measure.py typed DIR`, `judge DIR`, `time DIR 0` to `2`, `tables DIR`.
