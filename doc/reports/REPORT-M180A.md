# Report M180A: `#logic_neg_find (changing := x)` for queries with choices

29 December 2026 · decision: Tim's choice "Yes, adopt it" on the card that followed step M180 · base: step M179A · trace: `doc/trace/M180A.md`

**The command now says how a named input has to change also where the query has a choice between sums.** Before, it said that this isn't read. For boxes of 6, at most three, or of 10, at most two, and a size of 8 (`Cleap/Bridge/M180Client.lean`):

```text
size: exactly 2 more is enough (10), by alternative 2 of 2; exactly 2 less is enough (6), by alternative 1 of 2
```

"Exactly" is said only where every alternative rules out something nearer. If the search of one stopped, the line names it, and a number that is enough is still given.

## What changed

- `NegFind` uses `M180Seek.replyText` in place of `M171Seek.replyText`, which is removed. It is one match over all kinds of reply, so a new kind doesn't compile without a line. For a query without a choice it calls step M171's search, as before.
- The search, its limits, the kernel's check and the words are step M180's, as Tim saw them on the card. Requests without `(changing := …)` take the same path as before.
- `#m180_find`, the private command of the study, is removed. Its tests now ask `#logic_neg_find`, with the same printed replies.
- The tutorial no longer says that a query with a choice isn't read.

## Evidence

- **The command itself, asked about step M180's queries with choices**: `scripts/m180a/check.py`, 336 requests of 61 queries, 596 lines about an input, all as recorded. That record was compared with trying every case without Lean. 250 lines have an exact number, 15 are open, in 101 no number helps, 224 need no change, and in 6 the table was asked.
- **The study's count again with this version**: `scripts/m180/run.py ask`, 398 requests. The record is the same but for the times.
- **Queries without a choice**: `scripts/m167a/check.py`, 732 lines about an input, none wrong.
- **The guides**: `scripts/lu8/session.py run`, all 100 printed replies the same.
- **One reply in the tests changed**, and it had to: `both` in `Cleap/Tests/M178Tests.lean` said "isn't read for a query with a choice". Now it says "exactly 1 less is enough (6), by alternative 2 of 2". The second alternative needs `need ≤ 2·a` with `a ≤ 3`, and `2·3` is 6.

## Time

One process alone, five rounds, the median of each of 155 inputs, in ms: the line on top of the plain reply.

| Query | Alternatives | Step M180 | Now: middle, slowest | Over 100 ms |
| --- | ---: | --- | --- | --- |
| `ride` | 2 | 60, 66 | 63, 79 | 0 of 40 |
| `boxes` | 2 | 63, 87 | 76, 109 | 3 of 27 |
| `pairUp` | 4 | 160, 201 | 180, 240 | 60 of 60 |
| `eight` | 8 | 394, 397 | 420, 428 | 5 of 5 |
| Searches that may stop | 2 | 414, 739 | 467, 781 | 23 of 23 |

The timed code is the study's, letter by letter. The plain replies took 6 to 22% longer in this run too, and an earlier run of the same version had 77 ms for `ride` and 420 for the last row. So the difference looks like scatter of the machine. No time is lost where no input is named.

## What still isn't answered

A request for one value, more than eight alternatives, a `match` in an alternative, and unknowns that are bound inside the value of a name. The line says so.
