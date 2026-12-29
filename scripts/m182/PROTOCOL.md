# Step M182: a small second search after a missed division, fixed before the run

Base: 792233c3. `now` is the command's search (`M174Divide.look`: each guard is divided by its common divisor, sums of 128 bits, the last of 1,024). `retry` is `M182Retry.look`: `now`, and if that stopped with a division it didn't try, and neither
at its steps nor at a table, a second search of 500 steps, 300 divisions and 40 facts with easy facts first, on the guards as written. `easy` is `now` with easy facts first, without a second search. `written` is `now` without the first division (before
step M170A). `once` divides in the first round only.

## Seen before this was written

Step M175's 10,610 requests (seeds 1752, 1350 and 1451) and step M155's 4,500 (seed 1). The rule for a second search and its limits were chosen on them: 159, 175 and 20 answers more in the search alone, none lost, at most about 0.1 s each. There
the first division gained 20 answers of the search alone and lost 7 (all points). These programs were tried on 206 requests of seed 1752, 18 of them as queries.

## Requests

1. **New, the search alone** (`alone`, seed 1821, never used): 4,500 of `scripts/m155/mixed.py`, 3,000 of `scripts/m175/needed.py`, and `scripts/m135/asked.py` with 250 of each kind. Beside them the 4,500 of seed 1752 (`seen`) and step M155's
   `lost.in` and `held.in`, with `front:295` (seed 1752) and `back:293` (seed 1). All five settings.
2. **The command** (`command`): each of those with a second search or lost by the first division, and 60 other open ones, written as queries, in a private copy of the command with `now` and with `retry`.
3. **Recorded requests**: 877 of steps M170 and M174 (`asked`) and 941 of step M143A (`sweep`), with long numbers and the 58-guard request in step M161's 17 of `under`.
4. **Small limits** (`under`): 1,000 to 50,000 heartbeats (the default is 200,000), for step M161's 17, at most 30 requests that the table answers after a missed division, and at most 20 that the second search answers.
5. **Times** (`time`): the new requests with a second search, alone and in the command, one process, nothing else running, three repeats, medians. `again` is `now` once more, for the noise.

Not measured: queries with a choice, whose alternatives have searches of their own (step M186 is about their shares).

## What is recorded

Whether a recovered point changes the final answer: the table may have given one before. Whether the second search's time costs a reply of the table. How often both searches stop. Heartbeats, medians, tails. Stops are counted apart from "no result".

## Rules

- **Stop and tell Tim first** if two replies contradict, or if a settled reply is lost at the command's own heartbeat limit.
- `retry` is worth proposing if no reply is lost at that limit, and the requests with a second search take no longer in all than before, in the command. Losses below that limit are listed with it.
- Each request slower by more than 100 ms (median) is named.
- Whatever comes out, no command changes in this step. That would be a question for Tim.

## Changed after the freeze, before the times

- `sweep` and `under` write step M143A's input files into a directory of their own. Their first start had stopped on a name that was taken.
- `verdict` knows four more openings of the table's replies, all for "no result". No reply changed.
- `time` asks all new requests with a second search in the search alone, but in the command 100 of them by lot (seed 1821). The table takes 10 to 40 s for some, so all of them with three repeats would take an hour and a half.
