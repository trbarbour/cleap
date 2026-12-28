# Report M164: one reader for requested values

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M164. Rules fixed before the comparison: `scripts/m164/PROTOCOL.md`. Records: `scripts/m164/data`, read by `measure.py tables`; its output is `scripts/m164/summary.txt`. Base: main
be9e3a71 (#1312). Study only: no command, default or rule changes.

## Result

`#logic_neg_find` has step M143's reader for "is this value a result?". It reads a total in the result, but not one that is named before the guards. Step M154's reader can take its place without losing anything, and it
answers all 98 new questions of the form that the command can't read today. All of them are open today.

But it costs too much to take the place as it is. The questions that the command answers today take 7% more time in all (24.0 s instead of 22.4 s), and the limit set beforehand was 5%. So **step M154's `plain` shouldn't replace
`flat`**.

## 1. Answers

| set | requests | by the search: today | with `plain` |
| --- | --- | --- | --- |
| step M143's: `other` | 250 | 201 | 201 |
| `fallbacks` and `later` | 63 | 63 | 63 |
| Ada's hours, both ways | 30 | 30 | 30 |
| `held` | 80 | 80 | 80 |
| `choice` | 9 | 0 | 0 |
| new: `named` | 137 | 11 | 109 |
| new: `undefined` | 3 | 0 | 0 |

- **No verdict is wrong, lost or changed**, in 572 requests.
- **Witness and wording**: the 385 requests that the search answers today get the same reply in every part: private numbers, rows, derivation, names and text. There was nothing to account for.
- **98 are new**, and the table leaves all of them open today.
- The 89 others stay with the table, with the reply that they have today. They have a form that isn't read (a choice, a part that isn't a sum), an input that isn't defined, or ask for something else.

## 2. What is proved

- `rows_iff`: the requested number is a result at the actual input exactly when some numbers satisfy the guards' rows and the two rows of the value.
- `pair_iff`: the two rows are the value's equation. At numbers that satisfy the guards the original query has one result, and the two rows hold exactly when it is the requested one.
- `plain_of_flat`: whatever `flat` makes readable, `plain` reads. So the 385 aren't luck.

The kernel's 2,375 verdicts on right and changed evidence are what Python says. Exchanged numbers were accepted 8 times, and in those cases both orders are right.

## 3. Names

`measure.py` has each new query as functions of the names, and reads nothing but the text of the reply. All 109 replies are right. Every two names of every reply were exchanged as a test of the check itself. Where the
exchanged text was still accepted, it was still true: the numbers were equal, or the lines treat both names alike. `summary.txt` lists each case.

## 4. Times

Medians of three repeats, one Lean process, nothing else running.

| requests | | today | with `plain` | today, once more |
| --- | --- | --- | --- | --- |
| answered by the search today | 140 | 22.4 s | 24.0 s | 22.0 s |
| new | 98 | 26.3 s | 20.8 s | 26.5 s |
| left to the table | 40 | 14.4 s | 14.5 s | 14.4 s |

In heartbeats, which don't depend on the computer, the first line is 9% more (98,069 instead of 89,825 thousand).

**Two requests take more than 100 ms longer**: Ada's seven hours (1,606 to 1,923 ms) and nine hours (1,348 to 1,451 ms). They are the largest queries here. Two equal runs of the second one
differ by more than this loss, but the heartbeats confirm both. No other request loses more than 71 ms.

## 5. What follows from it

There are two ways to get the 98 answers without the cost:

1. **Ask `plain` only where `flat` finds no sum.** Today's answers then cost what they cost today. The command keeps two readers, and that is what this step was meant to end.
2. **Use step M163's reader for values too.** It reads the same queries as `plain`, takes about a third less time on "any result", and gives the result as one row of coefficients, so the value's two rows are at hand. That would be one
   reader for both questions.

The second is the better one if its times hold. It isn't measured here, since step M163 (#1332) hasn't landed and this step was to use no other new study.

First unmet obligation: a choice between two totals (`fork`, `chosen`) is still not read.

## 6. Checked

- `Cleap/Tests/M164Tests.lean`: a named total in a guard with a value between two results, an unknown after a guard, two unknowns with one name, a choice, an undefined input, six replies equal to the command's, thirteen pieces of
  evidence, and a theorem about all results of a query (`early_values`). Axioms: `propext` and `Quot.sound`.
- To run again: `cd scripts/m164 && lake build`, then `python3 measure.py typed DIR`, `judge DIR`, `time DIR 0` to `2`, `tables DIR`.
