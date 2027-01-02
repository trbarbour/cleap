# Step M228: can the table still lose an answer? Fixed before the run

Base: `main` at ab819a0238 (#1761), with step M217A's reader and step M220A's rule in the command. Brief: `doc/TASK-LEAN-AFTER-1702.md`, M228.

## Sides

One private copy of the command (`M197Found.respond`), so the same reader for all. `Edge.lean` runs it.

- `share`: the rule before step M220A. The check of a found result has all that is left of the fast way, and one equal part at least.
- `spare`: the command's rule now, up to two parts.
- `none`: found results are never checked. It says what the table needs.
- `command`: `#logic_neg_find` itself.

A **loss** is a pair of a request and a limit where `share` has an answer and `spare` has none.

## Known before this was written

Small trials with other guards (about 60 runs, on regular rows and on step M186's guards), and one draw each of `crowd` with 4, 6, 8 and 12 unknowns, which are not used here. They showed what the costs depend on. **No loss was seen**, but the costs say that there should be some:

- More rows make the check dearer by 13 thousand heartbeats each, the reading of the request by 18, and the table by 73. So for many short rows all three are far below 16 times the check.
- An easy alternative without a result **before** the one with it costs the table about a million, and the fast way hardly anything. After it, it costs neither.

So the three costs can be set apart: the check by the number of rows, the table by the number of easy alternatives before, and the equal part by the number of all alternatives.

## Requests

`families.py`, all drawn with fixed seeds and all kept, whatever they turn out to do. The alternative with a result has k rows over 8 unknowns with coefficients from -9 to 9, true at a drawn point (see the changes at the end).

- **grid** (24): k is 6, 12 or 20, two draws each; 0, 1, 2 or 3 easy alternatives before it, and as many after it as make 8.
- **parts** (8): the first draws with k = 12 and 20, among 4 or 6 alternatives, 0 or 1 before. There two parts are an 8th or a 12th of the whole limit.
- **nearest** (1): `competing_held0_held5`, the nearest one of step M220A (17), at 16,000 to 17,500, every 250.

## Runs

1. **Profile**: `spare` and `none` at 60,000. It gives what is used before the check, what the check needs, and what comes after.
2. **Need of the table**: `none`, by halving between 3,000 and 30,000 down to 20 thousand heartbeats.
3. **Prediction**, written to a file before step 4: a plain model (`predict` in `measure.py`, the arithmetic of `M220Spare`) says for every limit from 3,000 to 40,000, every 10, whether `share` and `spare` have an answer, and of which kind.
4. **Transitions**: each limit where the model's reply changes for one of the two, 60 below and 60 above, and the middle of each range of predicted losses: `share` and `spare`. Where the two differ, `command` too, and both sides a second time.
5. **Default**: 200,000, `share`, `spare` and `command`.
6. **Times**: one process with nothing else running, five pairs in alternating order, `share` and `spare`, at the middle of the predicted losses and at 200,000, for the first request with a loss of each k; and `share` against itself.

## What is written down

Losses and gains by name and limit. Where the program and the model differ, and by how much. For each loss the limit over what the check needs. What the table had and needed.

## Hypotheses

1. There are losses on the grid, each below 16 times what the check needs (8 and 12 times with 4 and 6 alternatives).
2. The model's reply is the program's at every limit tested.
3. Gains cover a wider range of limits than losses.
4. Nothing differs at 200,000.

## Rules

- **Stop and think it through, then tell Tim if it stays**: a wrong reply, a check that `share` accepts and `spare` doesn't, a difference at 200,000, or another text of `command` than of `spare`.
- The requests are built to lose. **So their counts say nothing about how often a user meets a loss.**
- The command's rule isn't changed in this step, and no other is tried.

## Changed after the first profiles, before any limit was tried near a transition

1. The generator had the sign of the constant wrong, so the rows didn't hold at the drawn point, and two of the first four draws had no result at all. Corrected.
2. Six profiles with the right sign, rows that hold with 0 to 2 to spare: with 12 and 20 rows the table has no answer at 60,000, or the fast search finds nothing. Then there is nothing to lose. These six stay in the set as `tight`, without easy alternatives before.
3. The grid and `parts` have rows that hold with 50 to 150 to spare, `loose`, from the same program and seeds. So the table has an answer at all.

A request has **nothing to lose** if no result is found at 60,000, or if the table has no answer at 30,000 without checks. It is run at the default only. The profiles before 2 aren't used.

## Added after the run

`command` had another text than `spare` in one of 44 pairs, `loose6_0_8_1` at 5,060, so the rule said stop. `edge` runs both every 5 thousand around it. That limit is the edge itself: the table begins to answer at 5,065 with the command and with the copy. In a trial of the same limits in another order the command answered at 5,060 already, three times of three, and the copy at 5,065. So the need of the table differs by a few thousand heartbeats with what ran before in the same file, and this is no other rule. `tables` allows for this one pair, within 5 thousand of the edge, and no other.
