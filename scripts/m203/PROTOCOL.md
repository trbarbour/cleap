# Step M203: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M203. Base: main 001d8780 (#1569). No public command, limit, default or form of evidence changes.

**The question.** Step M195 found that the kernel's check is nearly all of a long confirmation. Does it get shorter if it is put together from lemmas about its pieces? Where does its time go?

## The ways

- `today`: `#logic_neg_confirm`. The kernel's check is one computation, `confirmRows`.
- `split`: today's functions, in lemmas: the rows of the request, the lines without zeros, each eight lines, the last row. It shows what pieces do alone.
- `one`: one computation again, with functions written for the kernel and rows in a tree.
- `pieces`: those functions, in lemmas as for `split`.
- `again`: `today` a second time, as a control.

## What came first

I looked at step M195's requests with 28 and 100 days, 7 and 9 exams, and the dense one with 90 unknowns while I wrote the functions. There the check took 0.24 to 0.44 of today's time with `one` and `pieces`, about 0.9 with `split`, and `pieces` wasn't faster than `one` on the whole. The number of lines in a block, eight, was chosen from trials with 1, 4, 8 and 16. So those five requests aren't blind, and the conditions below are set where I expect them to hold, but for 3.

In a trial on 28 days, evidence with a wrong first line took 105 to 120 ms instead of 80. Today's check stops at that line, and the new ones make all rows first. So condition 6 may fail. In the trial of the programs, today's command and the new ones accepted the large requests with 160 and 220 days and 11 exams.

## Requests

- **long**: the 13 of steps M176A and M195.
- **new**: bakeries of 40, 82 and 110 days, dense requests over 44 and 84 unknowns, one filled over 60 (`requests.py new`), and step M159's exams of 6 and 8, which this step hasn't looked at.
- **short**: 623 of step M141's, chosen as in step M176.
- **large**: bakeries of 160 to 300 days and 11 to 13 exams, under Lean's ordinary limits (`requests.py large`).

## Measurements (`Pieces.lean`)

The ways take turns, and another one comes first in each round. One round isn't counted. The machine does nothing else.

- **whole**: the command from its text to its message, 6 rounds, for short ones 3. The run ends if two ways differ in message, statement or axioms.
- **wrong**: the same with the first line wrong and with the last one wrong, 2 rounds.
- **parts**: the check alone, with all that `Meta` does for it, its heartbeats, and the number of new constants, 4 rounds. Then the kernel checks every new constant again, so the figure has all intermediate lemmas and tables, and nothing of `Meta`.
- **limits**: whether each command accepts the large requests.
- **memory**: the peak of a whole process for 100 days, 10 exams and the dense request with 90 unknowns, 3 times.
- **imports**: the time of a file that imports the public command's module, and of one that imports the theory of this step too, 10 times.
- **editor**: step M195's program at 100 days and 9 exams, for `#m203_pieces` against today's command.

## Conditions

1. The same message, statement and axioms everywhere, and after a refusal nothing is left (`M203Tests` counts the constants).
2. `one` and `pieces` each take at most 0.7 of today's whole command, together over the long requests, and also over the new ones.
3. **Pieces are worth their lemmas only if `pieces` takes at most 0.9 of `one`** in the check, together over the long requests and also over the new ones.
4. Short requests take at most 1.02 of today together, with `one` and with `pieces`.
5. All checks of the kernel together, with the intermediate lemmas, take less than today's for `one` and for `pieces`, for each long and each new request.
6. No median is over 100 ms slower than `today`, for right and for wrong evidence. Each one that is gets named, with the control beside it.
7. No command that isn't today's refuses or stops at a large request that today's accepts.
8. The peak of memory is at most 1.05 of today's for each of the three requests.
9. An editor gets the same hover, definition and uses everywhere.

Budget: two hours.

## After the counted run: a repair, and a second run

This part was written after the first run, whose version is commit 4eb400669. There condition 7 failed: with 13 exams `one` stopped at Lean's recursion depth, and today's command accepts. The reason is `grow`, which makes the tree of rows. It is repaired (`REPORT-M203.md`, section 5), and the first run's figures stay.

`again.sh` measures the repaired version with the same inputs, rounds and conditions, for `today`, `again`, `one` and `pieces`: right evidence, wrong evidence and the large requests. The parts, memory, imports and the editor aren't measured again. Its records are the files `repaired-*.tsv`.

## After the review: from text to syntax

*Whole* above means from the command's text to its message. `rounds` in `Pieces.lean` starts its clock when the text is syntax already. So `parse` measures that part by itself, once for all ways, since their texts differ in the command's name alone. `summary.py` adds it to the sums (`parse-*.tsv`).
