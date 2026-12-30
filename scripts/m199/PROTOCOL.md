# Step M199: guards tightened before the first search for a change, fixed before the run

Base: 001d87805 (#1569). `#logic_neg_find (changing := x)` asks every question with `M182Retry.find`: a first search on the guards as written, and after a missed division a small second one. The plain reply divides each guard by its common divisor before its first search
(`M182Retry.look`). Here the questions about a change get that too.

`before` is the base. `now` is a disposable copy of it with `tighten.patch`, which changes one line (`M167Seek.Question.ask`). So both sides are the whole command.

## Seen before this was written

- Step M189 had this search as `whole`, for queries with alternatives only: the same answers as without the division, and its times are 121.2 s for 121.5 s (read again today from its records). So no gain in time is expected on the hard desks.
- Of the 56 desks, 19 have a guard with a common divisor. Nothing was run with the patch.

## Requests

Four cohorts of step M189A, unchanged, each reported alone:

1. `any`: 336 lines, 2. `value`: 112 lines, 3. `m180a`: 336 requests with alternatives, 4. `m188a`: 1,109 requests about one number.

New, since those desks weren't made for common divisors (`desks.in`, seed 199, written once by `draw`):

5. **`common`**: 24 desks with divisors from 1,200 to 9,000, more than the 1,000 divisions that a search may try. 16 hide it in guards that don't know the inputs: two unknowns, three, or two guards with different divisors; half of them can hold. 8 are `linked`: `c · need + 1 ≤ 2c · x0 ≤ c · need + r`.
   There the divisor of the guard changes from `c` to `2c` once a number is put in for `need`. With `r ≥ c` exactly the odd numbers have a result, and with `r < c` none has. Four points: (8, 4), (8, 1), (4, 1), (7, 1), 192 lines. One requested number at (8, 4) for the 16: 32 lines.

## Judging

Step M189A's, without Lean: from the guards alone, with wrong answers made from right ones that it has to notice. A direction is the same, newly exact, newly proved that no number helps, a new or better bound, or LOST. In `m180a` and `m188a` each changed line is shown.

## Times

The whole command, one process, nothing else running, three repeats with the sides in turn, medians: step M189A's 224 commands, and the new desks at (8, 4). Every loss above 100 ms is named. The 35 losses that step M189A named are looked at one by one, and so are the 15 of them without a better answer.

## Rules

- **Stop and tell Tim** if a line is wrong or something is lost.
- The change is worth proposing if it settles lines and loses none. Time alone is a reason if the 15 get back at least half of what they lost, and no other command loses more than 100 ms.
- No command changes in this step.

## Added after the first results

- The desks were made with "more than 1,000 divisions" in mind. Two rows over two unknowns turned out to be settled anyway, and only those with a third unknown or an input stop. The desks stayed as they were drawn.
- `again`: the 35 commands once more, on the base and on a copy with `plain.patch` (the search from before step M189A). It decides which of the losses come from the second search, by heartbeats. Nothing in the rules above depends on it.
