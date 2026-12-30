# Step M201: how much is excluded where an alternative's result is a sum, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M201. Base: main 001d8780.

**The gaps.** Step M191A left 66 requests unexplained although every alternative has evidence. All are about two queries whose second result is `x + x`: `ride` (47) and `boxes` (19). The evidence for it is `outsideImage` (39: an odd number is no `x + x`) or `valueGuard` (27: the one `x` fails a guard).
`#m201_show` compares the value with a sum by one coefficient for each unknown, and explains the rest as `#logic_neg_show (explaining)` does.

**Known before this was written.** 17 requests were asked by hand: `boxes` 6 for 3; `ride` 7 3 for 0, 5 and 9; `opposed` 4 2 for 5 and 9; `beside` 1 for 5 and 9; `named` 3 for 2 and 1 for 0; `twin` 2 for 5 and 3 for 1; `before` 3 for 5; `partly` 3 for 5 and 4; `many` 2 for 9 and 5.
After them `many` got a larger bound and `twin` was added, since the table has no evidence at all about `named`.

## The requests

- **Step M191's 819**, among them the 66.
- **New, 819**: `opposed` (`x + x` from below, one unknown from above), `beside` (`x + y` beside `x + x`), `twin` (`x` and another name for it, beside `x + y`, with a guard after the name), `before` (a guard before the choice), `partly` (the second result adds a `match`), and two for which the
  table should have no evidence: `named` (`3x` through a name) and `many` (three unknowns). Nine inputs of 0 to 8 for each, by a fixed seed, with the numbers 0 to 11 and "any result".

## Rules

- **Stop** and tell Tim if an explanation contradicts a result, or if a request that step M191 explains gets other words.
- **The text is read back** by step M191's judge: the alternatives, their guards, the guards' places and the results are written by hand from the definitions, and every number from 0 to 16 is tried for each unknown. So the first line is what the alternatives have in common and no more; each alternative's line
  holds with all its guards and with the named ones alone; each guard is that one, and its place in the query is right; the cases cover every choice of numbers once, and each is so.
- **A piece of evidence missing, or one twice**: nothing may be said.
- **What still isn't explained** is counted by the kind of evidence and the reason.
- Where more is true than is said, it is counted. That isn't a failure.
- The control: wrong explanations made from right ones, and how many the judge notices.

## Time

`run.py time`, one process alone, five rounds in turn, medians: every fourth of the 66 and every 25th of the new. The explanation comes on top of the reply. Each over 100 ms is named.

## Added after the freeze

None of the 1,638 requests needs `twin`'s guard after the name: where that guard alone would exclude a number, the second alternative has it as a result. So the query `later` was added after the first run, with 117 requests in the same way. The tables count it apart (`late`). It isn't in the timing sample.
