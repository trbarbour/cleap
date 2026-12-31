# Step M212: a failed check and the table after it, fixed before the run

Base: step M197A's branch (PR 1648), in which `#logic_neg_find` gives the check of a found result an equal part at least. The program is step M197's (`scripts/m197/Trial.lean`), whose private copy now makes both readings of step M202A:

- `command`: `#logic_neg_find`.
- `left`: the copy with the rule before step M197A: the check has what the search left.
- `share`: the copy with the command's rule.

## Known before this was written

Single requests were tried by hand to find the control that the brief asks for. `after_held3_8_0` and `after_held0_8_0` have it: the search is over, the check is stopped, and the table answers. **With `share` each also loses that answer in a narrow range of limits**: from about 11,000 to 11,300 thousand heartbeats, and from about 8,300 to 8,600. Tim was told at once. The table can't read a query whose names have unknowns or guards of their own: `second` with only such alternatives stays undecided.

## Requests (`queries.py`)

The alternatives are step M186's, and `none` is an easy one without a result (6 ≤ x0 ≤ 5). `n…` is the same as the value of a name, so only the second reading has it.

1. `after` (20): one expensive alternative with a result, `held0` to `held4`, of 2, 4 or 8, first, and last of 8.
2. `competing` (6): two expensive ones, so the table may find the other one.
3. `second` (6): the expensive one is only in the second reading.
4. `alone` (4): the fast way has no result at all, and the table may: step M193's `held12_4_0` and `held12_8_2`, and `held0` with one and with two more unknowns.
5. `slow` (1): `yes_4_0` at input 4, which step M197 found 120 ms slower.

## Limits

Step M197's six, all three sides. Then **a grid** from 6,000 to 40,000 thousand heartbeats, each 5% above the last, `left` and `share`, to see how often a limit falls into such a range. Where the two differ in verdict, the command is asked too.

## What is written down

For each limit: answers won and lost, apart from each other; the answers that the table gave after a failed check, with each rule; what the searches and checks were over by, summed over a request. For each run: whether the fast way with `share` used more than with `left` and an equal part for each found result (`ran_share`), and the bound `M186Policy.total_within`.

Times: every request at 20,000, and the five of `after` with eight alternatives, the expensive one first, at 12,500, where the table answers `after_held3_8_0` after a failed check. One process, nothing else running, three repeats with the sides in turn, medians. Each request more than 100 ms slower is named.

## Rules

- **Stop and tell Tim** if a reply is wrong, if an answer is lost at one of the six limits, if one is lost at a limit where the theorem excludes it, or if `share` has another text than the command.
- The lost ranges are counted and named, whatever comes out. No other rule for the check is tried.
