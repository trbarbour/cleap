# Task brief: step M12 (the cases that are left take turns, and shares within the bounds)

24 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-M11.md` (section 7), [the review of the Lean work](REVIEW-LEAN-THROUGH-413.md) (M11) and `doc/DESIGN.md` D41, D43

**Near the root:** none. `Cleap/Bridge/M9Cases.lean`, and new `Cleap/Bridge/M12*.lean`.

## Goal and scope

After step M11, 484 of 50,000 generated systems are open because the points were used up, and 269 of them have a solution. The points that are left go into the trial as one list, so a long first case takes the turns of all the others. And a guard such as `100 ≤ a + b + c` with each at most 40 stays open, though `40, 40, 20` is an answer.

Parts, in stop order, each worth landing alone:

- **M12.1** A last pass in which each point that is left is a list of its own.
- **M12.2** A last pass whose shares respect the upper bounds of the single unknowns from the start.
- **M12.3** What is open then, sorted again, with the systems that still climb looked at.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on 4.36.0 with the library's own `look` and `leftOpen`, on systems made anew from another seed. Every witness was checked against all the guards.

| | A | B | C |
| --- | ---: | ---: | ---: |
| Systems | 6,000 | 6,000 | 4,000 |
| Open now | 159 | 84 | 170 |
| Of these, with points left over | 91 | 71 | 43 |
| M12.1 with the earlier trials' lists in front | 17 | 28 | 8 |
| **M12.1 with the points that are left alone** | **18** | **28** | **9** |
| M12.2 alone, started from zero | 8 | 0 | 3 |

- **M12.1 answers about a quarter of the systems with points left over** (55 of 205), and so perhaps half of those that have an answer. The report's 216 of 481 counted from step M10, before M11's trial had taken some of them.
- **The earlier lists only cost turns:** they have been tried already.
- **M12.2 has to be a pass of its own.** On 300 systems of one guard with coefficients 1 to 3 and caps up to 150, each with a solution, the library finds 270. With the new shares put behind the earlier lists it is 270 again, since those lists use up the turns. In a pass of their own, from zero, it is 300.
- **Why no filter can do it.** For `100 ≤ a + b + c` with caps of 40, the vectors of total 100 number 5,151, of which 231 are within the caps. In the order of `nextVector` the first of them is number 1,871, and the window is 400. The review counted this, and it was counted again here with the same figures.

Not run: the kernel's time for any of it, requested values, and any proof.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| O1 | Where the passes go | Behind everything that there is, and only where that is undecided: M12.1, then M12.2, each with a budget of its own. An earlier order isn't changed, because that would change witnesses |
| O2 | When | M12.1 wherever points are left over, also without a guard that pushes up three. M12.2 where a guard pushes up three or more, or two with too many ways |
| O3 | What a pass gives | Numbers or nothing. `trial_found` serves both. A refutation stays the search's own (`searchMore_refuted`), and what was found is found still, the same numbers (`searchMore_of_found`) |
| O4 | The bounds | From guards with one unknown, at the point where the pass stands. The first unknown's share starts where the others at their bounds can just make up the rest, so no prefix is tried that can't succeed. An unknown without a bound gets what the guard lacks |
| O5 | No shares within the bounds | Nothing is concluded. It would be a refutation, and that needs a certificate (P3 of the report, not now) |
| O6 | Budgets | Fixed before the comparison. Turns, and beside them the points looked at, the empty lists passed and the appends to the queue, since a hundred lists make each append longer |
| O7 | What is counted | The gain on what is open **now**, each pass beyond the one before it, on the sets of REPORT-M11 from the same seeds. A figure from an earlier step isn't quoted for this one |

## Tests

| Id | Test |
| --- | --- |
| T1 | `100 ≤ a + b + c` with caps of 40: an answer. With caps of 33: undecided, and no "no" |
| T2 | A system whose first case that is left uses up the turns, and whose second has an answer: found after M12.1, and not before |
| T3 | The outcomes of step M11 on its three sets: none that was decided changes, down to the numbers and the certificates |
| T4 | A requested value, answered by each of the two passes |
| T5 | Coefficients above one, with a cap that makes a share end on a value that overshoots |
| T6 | The mutant that filters a window by the caps, in place of making shares within them, fails T1 |

## Acceptance criteria

1. T3. Axioms at most `propext` and `Quot.sound`.
2. The time in the kernel for a system that stays open is reported, before and after.

## Out of scope

A certificate for three unknowns. The report's 151 systems that would need one are those of one reason out of four (187 open, 36 of them with a solution). M12.3 counts all four. Of the 294 that still climb none has a solution, so M12.3 looks among them for a short common reason, and proposes, and builds nothing.

## What to report back

`doc/reports/REPORT-M12.md`, `doc/trace/M12.md`.
