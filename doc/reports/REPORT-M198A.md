# Report M198A: an unfinished repair says what is still open, and why

This puts step M198's words into `#logic_neg_find (changing := x)`, by Tim's choice "Give the full reasons" of 31 December 2026. It has step M208's proofs too (`doc/TASK-LEAN-AFTER-1570.md`, PR 1635). PR 1635 asks for the detail "on request". Tim's later choice is to give it always, so there is no option. Base: main d9903a84b with step M199A (PR 1636).

## Result

Where the nearest number isn't settled, the line names the numbers that are still open, how far they were asked, and what stopped each search. For the crowd of 2687 in the exercise on repairs:

> **Before:** people: whether another number helps is undecided, since the fast search reached one of its own limits
>
> **Now:** people: 49 more is enough (2736); whether a smaller change is enough is undecided, since it is open from 2688 up to 2735 (asked about 2687 alone, the first search reached its limits (1000 divisions; 8 rounds), and the second one reached its limits (300 divisions; 8 rounds)); 2687 less is enough (0); …

**All 2,089 replies of step M198's requests are the recorded ones, letter for letter.** That step compared them with a full count and its stops with separate counters. Complete answers keep their words.

## 1. What changed

- **`M198Seek.replyText` is the whole reply**, one match over all kinds of answer, for any result and for one value, with and without choices. Before, three searches with words of their own did this (steps M171, M180 and M188). They stay for the studies that compare.
- **A number that the search has found is always said**, also for a query without a choice (step M198, section 3, point 1).
- **"Exactly" and "no number helps" are said where no other number is left** (point 2).
- **An unread alternative**: the table is asked then, and the line about the change is as before.

## 2. Why the stronger answer is right (step M208)

| Claim | Theorem in `M198Gaps` |
| --- | --- |
| A number that is said to be enough has a result by the alternative that is named, wherever a nearer question stopped | `enough_works` |
| With nothing open, that number is the nearest | `strongest` |
| With nothing open and no such number, no number helps | `strongest_none` |
| Nothing is open below 0, or between neighbours, also if nothing was excluded | `gap_zero`, `gap_adjacent` |

The kernel checks the premise about the query itself, by `parts_reading`. That a search stopped isn't a premise anywhere.

Step M198's count has the cases that step M208 asks for, under the smaller limits that bring them up: 49 directions with a number that was left out, and 169 where none is left. Fixed results, ties, 0 and neighbours are among them. `Tests.none_left` and `one_left` have the two sides of the last case by hand. That count was made before step M199A. The 2,089 requests here are the ones with the command's own limits.

## 3. Replies

`scripts/m198a/check.py`, 5 minutes; `summary.txt`:

| Requests | With a result | Complete | Open | Different |
| --- | ---: | ---: | ---: | ---: |
| Small desks, any result | 257 | 481 | 0 | 0 |
| Small desks, one number | 52 | 403 | 0 | 0 |
| Hard desks with alternatives | 0 | 397 | 51 | 0 |
| Hard desks alone, any result | 0 | 298 | 38 | 0 |
| Hard desks alone, one number | 0 | 103 | 9 | 0 |

- `scripts/lu10/repairs.py` asks 138 requests about the desk: none is wrong. It leaves the reasons in brackets out before it reads a line.
- **Guides:** `scripts/lu8/REPAIRS.md` and one line of `scripts/lu10/FIX.md` have the new words. **Two more printed replies are out of date because of step M199A, not of this one**: in `FIX.md` the desk with 130 hours is "exactly 6 less" now, and in `scripts/lu11/TOGETHER.md` more hours are settled. Both exercises are about an open answer, so they need other numbers. That is step LU12's.

## 4. Time

Step M198 found no loss in the sum over 336 lines, and three lines that were slower in every round. Here they are again, eight rounds with the order changed each time, medians in ms:

| Line | Before | Now | Slower in |
| --- | ---: | ---: | --- |
| `drawn19` alone, `need` | 698 | 769 | 8 of 8 rounds |
| `long_held1` alone, `need` | 2,379 | 2,513 | 5 of 8 |
| `long_held5` alone, `need` for 5 | 1,951 | 2,051 | 6 of 8 |

So they are 5 to 10% slower. **`long_held1` loses more than 100 ms**, 134. The others lose 70 and 100. The searches are the same (`one_same`). What differs is what is kept and what the kernel is asked, and this step didn't separate the two.

## 5. Limits

- **The line can be long.** With several open alternatives it passes 100 words.
- **A limit that is named isn't always the one that would have to be raised** (step M194, section 4), and these limits have no option.
- How far was asked, and why a search stopped, is what the search says of itself. No proof is about it.
