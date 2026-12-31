# Step M198: a partial repair as intervals, fixed before the run

Base: 001d87805. `#logic_neg_find (changing := x)` may leave a direction open. Today it says so with one bound for all alternatives and "the fast search reached one of its own limits". `M198Seek` is its search with the questions kept, and it names for each open alternative the numbers that it leaves open and what stopped both searches there.

## Seen before this was written

`twoStops`, `farFirst` and `unread` of `M198Client`, and `partsOnly` of `M189Client`, at one point each, and four trials of an equation for `farFirst`. In all four the command left out a number that its own search had found: for a query without a choice it says "at least 1 less is needed (7)", and not that 8 less is enough. None of the requests below was asked.

## Requests

Every public input, in both directions, for each request.

1. **Small desks**: step M180's 398 requests for any result (`scripts/m180/run.py`, `asks`), and every fourth of step M188's 1,109 for one number (`scripts/m188/run.py`, from the first one on). Every number of these can be counted.
   Since the command leaves almost nothing open there, each is asked with four settings: `command`; `steps4`, 4 steps for the first search; `bits4`, tables of 4 bits; `rounds1`, one round and no division for the first search. The plain reply always has the command's limits.
2. **Hard desks**: step M189's 56 (`scripts/m189/desks.in`), with the command's limits. As they are, with alternatives, at 4 points, and with their hard offer alone, as in step M189A, at 3 points for any result and at (8, 4) for one number (`scripts/m189a/wanted.in`).

## Judging, without Lean

- **Each interval against a full count**, for each alternative by itself: no excluded number has a result by it; the number that is enough has one by the alternative that is named. For each open direction: the nearest number with a result, if it is nearer than the one that is said, is in a gap of an alternative that has it. If the gaps have no number with a result, what is said is the nearest one.
  The hard desks' guards can hold, can't, or nobody knows. In the last case one of the two has to fit everything said about the desk.
- **Each question**: "nothing there" has no number with a result in its range, and a number that is found has one. The question that stopped reaches into the gap.
- **Each stop against counters** that the search doesn't have, as in step M194: every stopped question is searched again with counters for its steps, divided facts and table sizes, by the program that compares. The limits are written down there and not taken from Lean. Whether a second search ran is decided from the counters too.
- **The command's line** is put together from the intervals by the program, and has to be the command's, letter by letter. A complete line has to be the same. An open one may differ only by the words in brackets, and by a number that the command leaves out. Those are counted and named.
- Wrong intervals and stops are made from right ones, and the judge has to notice them: an exclusion one number further where that number has a result, a gap without its first number, and a list of limits with one left out or one more.

## Times

The line about one input, for the hard desks at (8, 4): the command's and this one, one process, nothing else running, three repeats in turn, medians. The searches are the same, so nothing should be slower. Each line that is more than 100 ms slower is named.

## Rules

- **Stop and tell Tim** if an interval, a stop or a complete line is wrong.
- No command changes in this step.
