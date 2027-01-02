# Report M218A: `#logic_neg_show (explaining)` for a guard about a whole sum

2 January 2027 · decision: Tim's choice "Yes, add it" on the card that followed step M218 · base: step M218 · trace: `doc/trace/M218A.md`

**`#logic_neg_show (explaining)` now also explains an answer where a guard bounds the sum that is the result**, such as `k ≤ a + b` for `a + b`. Before, it gave only a reason. `together` (`M218Tests`), asked for 2 at 3, below the usual answer:

```text
how much is excluded: no result is 2 or less
by guard 1 alone:
  guard 1: 3 ≤ a + b
checked by the kernel on the query itself
```

Without the word every reply is what it was, and so is every explanation that there was before.

## What changed

- `M191Explain.Read.orSum` asks `M218Joint.tree` in place of `M201Sum.sumTree`. That asks `sumTree` first, and where it finds nothing it adds a guard that the evidence names to one side of the value. The check is the same, `M201Sum.pieces_ok`, by the kernel on the query itself.
- `M218Explain` and `#m218_show`, the study's private command, are removed, and so is the patch. Its tests ask the public command, also with damaged evidence.
- One reply of the older tests changed, in `M214Tests`: it was the example of a sum that gets only a reason.

## Evidence

**The command itself, asked step M218's 4,299 requests** (`scripts/m218a/check.py`, protocol fixed before the run). Each reply is the one without the word and then the recorded explanation, letter by letter:

| Requests | Number |
| --- | ---: |
| Explained since this step | 328 |
| Explained before | 1,196 |
| A reason, or no evidence | 2,775 |

The records were judged without Lean in step M218, and none was wrong. The run takes 24 minutes with four processes: in some queries the plain reply alone takes 7 s.

`scripts/m214a/check.py` compares with step M214's record, where 23 of these explanations are still reasons. So it reports those 23 from now on.

## Time

Nothing is timed again: the code is step M218's. There an explanation of the 23 recorded sums took 57 ms in the middle and 82 at most, on top of a reply of 87 ms. Before, each took 4 ms, for one line with the reason. No time is lost without the word.

## What still isn't explained

- Two guards that are both needed, such as `k ≤ a + 2b` with `k ≤ 2a + b`.
- An unknown used twice beside another, such as `a + (a + b)`: the table has no evidence there.
- Cycles that aren't one sum of guards, and absence rules.
