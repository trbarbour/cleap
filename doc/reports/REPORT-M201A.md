# Report M201A: `#logic_neg_show (explaining)` where an alternative's result is a sum

31 December 2026 · decision: Tim's choice "Add it" on the card that followed step M201 · base: main 08e07b9f · trace: `doc/trace/M201A.md`

**`#logic_neg_show (explaining)` now also explains an answer about a query with a choice when an alternative's result is a sum, such as `x + x`.** Before, it named the alternative and said that its evidence can't be read. `boxes` gives `x` from `6x = 6`, or `x + x`. Asked for 3 (`M201Tests`), below the usual answer:

```text
how much is excluded: 3 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 3 or more, by guard 2:
  guard 2: 6·x = 6
  in 2 cases:
    if x ≤ 2: none is 3 or more
    if x ≥ 3: no result, by guard 2
alternative 2 of 2: none is 3, whatever its guards say
  in 2 cases:
    if x ≤ 1: none is 3 or more
    if x ≥ 2: none is 3 or less
checked by the kernel on the query itself
```

Without the word every reply is what it was, and so is every explanation that there was before.

## What changed

- `M191Explain.explained` is one function for both kinds of evidence. Step M191's reader goes first. Only if it can't read an alternative are the sums read, and only for that alternative (`Read.orSum`).
- The kernel checks `M201Sum.pieces_ok`, a statement about the original query, for each explanation.
- `M201Explain` and `#m201_show`, the study's private command, are removed. Its tests ask the public command, so they have the table's answer above the same explanations.
- Evidence that is about the guards alone, such as a cycle, keeps the reason it had when it can't be read either way.

**Another design** was to choose between two whole explanations, step M191's and step M201's. It needs no change to either, but keeps two copies of the reading, the check and the words.

## Evidence

**The command itself, asked the requests of steps M184 and M201** (`scripts/m201a/check.py replies`, protocol fixed before the run). Each of 3,774 replies is the one without the word and then the recorded explanation, letter by letter:

| Evidence | Explained | A reason |
| --- | ---: | ---: |
| For the alternatives of a choice | 691 (281 before) | 0 |
| Other, or none | 282 | 2,801 |

The records were compared with trying every case without Lean: no explanation was wrong, and in 109 of the 410 new ones it says less than is true.

Wrong evidence is refused with a reason: a piece missing, every piece twice, evidence of another kind (`M201Tests`).

One reply of the older tests changed, in `M191Tests`: it was the example of a sum that can't be read, and is explained now.

## Time

57 requests, five rounds, one process alone; milliseconds, on top of the reply (`scripts/m201a/times.jsonl`):

| Requests | Reply | Explanation | 95 of 100 | Slowest |
| --- | ---: | ---: | ---: | ---: |
| 28 with a sum, explained now | 155 | 79 | 126 | 133 |
| 29 explained before | 327 | 81 | 127 | 139 |

**Over 100 ms**: `before 0 = 7` 133, `before 2 = 6` 126 and `before 4 = 5` 110, which are new, and `three 1 = 0` 139 and `three 6 = 1` 127, which were explained before. Before this step the 28 took 2 ms, for one line that said why there is no explanation. No time is lost without the word.

## What still isn't explained

- Sums for which the table has no evidence, such as `3x` or three unknowns.
- The result of a query without a choice, if it is a sum.
