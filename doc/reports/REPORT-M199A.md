# Report M199A: guards divided by their common divisors in `(changing := x)`

`#logic_neg_find (changing := x)` divides each guard by the common divisor of its coefficients before its first search, as the plain reply does. Tim chose it on 31 December 2026 (19:37 UTC, "Add it"), after step M199's study. Base: main d9903a84b (#1632).

## Result

| Requests | Replies | Better | Worse | Wrong |
| --- | ---: | ---: | ---: | ---: |
| step M189A's four recorded cohorts | 4,300 | 0 | 0 | 0 |
| step M199's 24 desks with large common divisors | 224 | 12 | 0 | 0 |

These are step M199's numbers (`REPORT-M199.md` section 2). **The installed command was asked all 4,524 requests again on today's main, and says word for word what the study's copy said.** The 12 lines were "at least so much more is needed, and whether that is enough is undecided". Now it is proved that no number of this input helps.

A request that a user could write (`M199Client.screws`): bags of 3,500 screws, boxes of 7,000, 1 to 1,200 screws left over. At 8 bags no number of boxes does it.

- Before: "bags: at least 15 more is needed (23), and whether that is enough is undecided"
- Now: "bags: no number helps while the other inputs stay as they are"

`M199Tests` prints both lines. With up to 3,600 left over (`loose`) the nearest numbers, 7 and 9, are named.

## What changed

- `M167Seek.Question.ask` calls `M182Retry.look`, the plain reply's two searches, in place of `M182Retry.find`. That is one line, and every query goes through it: with or without alternatives, for any result or for one number.
- **The kernel checks what it checked before**: the evidence on the guards as they are written, and the number on the query itself. `M205Lift.command_accepted` proves that evidence found on the divided guards is accepted for the written ones.
- The words, the limits and the plain reply are the same.
- The copy that step M199 measured, `M189Retry.whole`, is the command's search now (`one_whole`). `M189Retry.retry` stays as the search before this step.
- Step M198's private copy of the search, which gives its reasons for stopping, follows the command: it is `M194Stops.look`.

## Times

The replies' work is the study's: the heartbeats of the four sets that record them (672 requests) are the same in sum, to 0.00%. So the times were not measured again. From step M199, medians of three:

- 80 commands on the new desks took 13.8 s in place of 26.5, and none lost 100 ms.
- Step M189A's 224 hard commands took 182.4 s in place of 187.5. **Seven were more than 100 ms slower by the clock**: `long_held12` 298, `drawn2` (one number) 291, `long_held1` 181, `long_held11` (one number) 178, `drawn17` 162 and 122 (one number), `long_held15` (one number, `cap`) 102. Their heartbeats differ by at most 0.3%, so this is the machine's noise and not the change. For five of the seven no guard has a common divisor, and `one_plain` proves that the search is the same.

## Limits

- **Not proved: that no answer is lost.** The first search gets other rows, and could stop where it didn't. No recorded line was lost. The plain reply has the same exposure since step M170A.
- The 24 desks were made to have large divisors. They don't say how often a user's query has them.
