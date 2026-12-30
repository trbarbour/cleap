# Step M189: the second search inside a repair, fixed before the run

Base: 9af8c3685. For a query with choices, `#logic_neg_find ans (changing := x)` asks for the nearest `x` with a result (`M180Seek`). Each question to the finder there is one search. The plain reply has a second search after a missed division (`M182Retry`, step M182A).
This step asks what that second search would give inside the repair.

`command` is `M180Seek.change` itself. `plain`, `retry` and `whole` are the private copy `M189Retry` with another finder, and the same check by the kernel:

- `plain`: the first search alone, as in the command. Proved: the copy is then the command's search.
- `retry`: `plain`, and after its miss the second search under M182A's condition. After a search that used up its steps, the second one doesn't run.
- `whole`: what the plain reply uses, so with step M174's division first. It isn't proposed by itself. It tells whether `retry` leaves anything behind.

## Seen before this was written

The 12 `stops` requests of step M180 at 4, 5 and 8. `command` and `plain` gave the same lines. With `retry` and `whole` every open line of `late`, `lateLast` and `alone` became exact, with the number that had been said before. `behind` stayed as it was. Nothing was run on the new desks; two of them were only compiled.

## Requests

1. **Recorded**: the 336 requests of step M180 about queries with choices, 596 lines (`scripts/m180/run.py`, `asks`). Its record stays as it is.
2. **New desks**: 56 in `desks.in`, with a public `need` and `cap`, at 4 points each: 224 requests, 448 lines (`queries.py`). An easy offer, a hard one whose guards need a long search, and in every third desk a third offer. The hard guards know neither input, so if they can hold or not decides every answer:
   - `trap` (12): step M175's trap with new numbers, false by hand;
   - `drawn` (24): by lot (seed 189) from step M182's 615 queries whose first search missed a division. If they hold is known from step M182A's record, where the kernel checked it, and open for 4;
   - `long` (20): step M186's slow ones, open for 6. In some the first search uses up its steps.

## Judging

Without Lean, from the guards: every number, alternative, bound and "no number" that is said. Where nobody knows whether the hard guards hold, some answer to that has to fit everything said about the request, on all sides. Wrong answers are made from right ones, and the judge has to notice them.

Each direction that changes is one of these, and they are counted apart:

- the same witness, newly proved the nearest;
- a nearer witness (and whether it is proved the nearest);
- a first witness;
- newly proved that no number helps;
- a sharper bound, still open;
- LOST: a weaker answer than before.

## Times

`stops`, `ride`, `boxes`, `pairUp`, `eight`, and the new desks at (8, 4) and (8, 1), where the reply is "no". One process, nothing else running, three repeats with the sides in turn, medians. The recorded random queries aren't timed.

## Rules

- **Stop and tell Tim first** if a line is wrong, if `plain` has another line than the command, or if `retry` loses anything.
- `retry` is worth proposing if it gains lines outside the four known queries and loses none.
- Each line slower by more than 100 ms (median) is named.
- No command changes in this step.
