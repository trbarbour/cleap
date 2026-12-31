# Report M214A: `#logic_neg_show (explaining)` for a sum without a choice

31 December 2026 · decision: Tim's choice "Add it" on the card that followed step M214 · base: step M214 · trace: `doc/trace/M214A.md`

**`#logic_neg_show (explaining)` now also explains an answer about a query without a choice when its result is a sum, such as `x + x` or `x + y`.** Before, it gave only a reason. `coins` gives `a + b` where `2a + 3b = k`. Asked for 5 at 7 (`M184Tests`), below the usual answer:

```text
how much is excluded: no result is 5 or more
by guard 1 alone:
  guard 1: 2·a + 3·b = 7
in 11 cases:
  if b = 0 and a ≤ 4: none is 5 or more
  if b = 0 and a ≥ 5: no result, by guard 1
  ...
checked by the kernel on the query itself
```

Without the word every reply is what it was, and so is every explanation that there was before.

## What changed

- `M191Explain` reads the evidence of a query without a choice as that of its one alternative (`oneOf`, `oneText`), where step M184 has only a reason. If that finds nothing either, the reason stays.
- This also explains a cycle of guards that is one sum of them, as it is written. Step M191 did that for a choice already.
- `M214Explain` and `#m214_show`, the study's private command, are removed. Its tests ask the public command.

## Evidence

**The command itself, asked step M214's 2,847 requests** (`scripts/m214a/check.py`, protocol fixed before the run). Each reply is the one without the word and then the recorded explanation, letter by letter:

| Requests | Number |
| --- | ---: |
| A sum, explained since this step | 469 |
| A cycle of guards, explained since this step | 66 |
| Explained before | 477 |
| A reason, or no evidence | 1,835 |

The records were compared with looking for results without Lean, and none was wrong. In about a third of the sums, 152 of 469, the explanation says less than is true, and never more.

Two replies of the older tests changed, both in `M184Tests`: they were the examples of a sum that gets only a reason. A third command there had no expected reply and is removed.

## Time

Nothing is timed again: the code is step M214's. There an explanation took 63 ms in the middle, on top of a reply of 100 ms. **Three of 31 took more than 100 ms**: `capped 0 1` for 8, 138; `parity 6` for 9, 126; `coins 3` for 6, 125. Before, each took 2 ms, for one line with the reason. No time is lost without the word.

## What still isn't explained

- A guard that bounds the whole sum, such as `k ≤ a + b`, and a value below it: 23 of the recorded sums.
- A result with a name in it, where the query has no choice: the table has no evidence there.
- Cycles that aren't one sum of guards, and absence rules.
