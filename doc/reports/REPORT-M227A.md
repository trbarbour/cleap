# Report M227A: `#logic_neg_show (explaining)` for two guards that exclude a sum together

2 January 2027 · decision: Tim's choice "Yes, add it" on the card that followed step M227 · base: step M227 · trace: `doc/trace/M227A.md`

**With this change `#logic_neg_show (explaining)` also explains an answer where two guards exclude a sum only together**, such as `k ≤ a + 2b` with `k ≤ 2a + b` for `a + b`. Before, it gave only a reason. `crossed` (`M227Tests`), asked for 1 at 2, below the usual answer:

```text
how much is excluded: no result is 1 or less
by guards 1 and 2 alone:
  guard 1: 2 ≤ a + 2·b
  guard 2: 2 ≤ 2·a + b
checked by the kernel on the query itself
```

Without the word every reply is what it was, and so is every explanation that there was before.

## What changed

- `M191Explain.Read.orSum` asks `M227Three.tree` in place of `M218Joint.tree`. That asks `M218Joint.tree` first, and where it finds nothing it adds two rows of guards that the evidence names to one side of the value. The check is the same, `M201Sum.pieces_ok`, by the kernel on the query itself.
- `M227Explain` and `#m227_show`, the study's private command, are removed, and so is the patch. Its tests ask the public command, also with damaged evidence.
- One reply of the older tests changed, in `M218Tests`: it was the example of two guards that get only a reason.

## Evidence

**The command itself, asked step M227's 6,279 requests** (`scripts/m227a/check.py`, protocol fixed before the run). Each reply is the one without the word and then the recorded explanation, letter by letter:

| Requests | Number |
| --- | ---: |
| Explained since this step | 45 |
| Explained before | 2,465 |
| A reason, or no evidence | 3,769 |

The records were judged without Lean in step M227, and none was wrong. The run takes 31 minutes with four processes: in some queries the plain reply alone takes 7 s.

`scripts/m218a/check.py` compares with step M218's record, where seven of these explanations are still reasons. So it reports those seven from now on.

## Time

Nothing is timed again: the code is step M227's. There a new explanation took 73 ms in the middle and 119 at most, where the reason took 5. Five of 60 requests took over 100 ms longer: `M227Client.beside` at 2 for 1, 5 for 3, 6 for 3, 8 for 4 and 8 for 5, by 102 to 114 ms. No time is lost without the word.

## What still isn't explained

- Values that only whole numbers exclude, such as 1 for `k ≤ a + 3b` with `k ≤ 3a + b` at 2. No multipliers exist there (`M227Tests.halves_open`).
- An unknown used twice beside another, such as `a + (a + b)`: the table has no evidence there.
- Cycles that aren't one sum of guards, and absence rules.
