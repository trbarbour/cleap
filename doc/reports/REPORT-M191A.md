# Report M191A: `#logic_neg_show (explaining)` for queries with a choice

30 December 2026 · decision: Tim's choice "Yes, on request" on the card that followed step M191 · base: main d87f6f04 · trace: `doc/trace/M191A.md`

**`#logic_neg_show (explaining)` now also explains an answer about a query with a choice.** Before, it said that it can only read evidence for one alternative. At most `low`, or at least `high`, asked for 5 at 3 and 7 (`Cleap/Bridge/M191Client.lean`), below the usual answer:

```text
how much is excluded: 5 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 5 or more, by guard 1:
  guard 1: a ≤ 3
  in 2 cases:
    if a ≤ 4: none is 5 or more
    if a ≥ 5: no result, by guard 1
alternative 2 of 2: none is 5 or less, by guard 1 (guard 2 of the query):
  guard 1: 7 ≤ a
  in 2 cases:
    if a ≤ 6: no result, by guard 1
    if a ≥ 7: none is 5 or less
checked by the kernel on the query itself
```

Without the word every reply is what it was, and so is every explanation for a query without a choice.

## What changed

- `M184Explain.explanation` has an argument for evidence with a part for each alternative. `M191Explain` puts step M191's explanation there. Both are inside the same limits of Lean.
- The elaborator of the form moved from `M184Explain` to `M191Explain`, which `NegFind` imports. The registration check lists that file now.
- **What can't be read is a value, not an exception** (`Unsaid.data`). The private command of the study stopped with an error there, and in the public one that would have cost the reply.
- `#logic_m191` is removed. Its tests ask the public command. They have the table's answer above the same explanations.
- The tutorial says whose guard numbers these are.

**Another design** was to move the words of step M184 to a file of their own, below both explanations, and to leave the elaborator where it was. That would move more code and gain nothing for the user.

## Evidence

- **The command itself, asked the requests of steps M184 and M191**: `scripts/m191a/check.py`. Each of 2,838 replies is the one without the word and then the recorded explanation, letter by letter:

| Evidence | Explained | A reason |
| --- | ---: | ---: |
| For the alternatives of a choice | 281 | 66 |
| Other, or none | 282 | 2,209 |

  The records were compared with trying every case without Lean.
- **All 126 answers that step M184 left open for a choice are explained.** One of them was in `M184Tests` as an example of a reason, and is removed there.
- **It leaves nothing behind**: no declaration, and nothing after a failure (`E5Fixtures/Explaining`).

## Time

Nothing is timed again: the code is step M191's. There an explanation took 66 ms in the middle on top of a reply of 190 ms. **One took more than 100 ms**: `three` 7 for 1, 111 ms. No time is lost without the word.

## What still isn't explained

- An alternative whose result is a sum, such as `x + x`: 66 requests. The reply names the alternative and the reason.
- What the explanation says can be less than is true, in 201 of the 281, and never more. Mostly an alternative has no result at all, but the table's evidence is about the one number.
- Without a choice: evidence from a cycle among the guards, from the numbers that give one value, and a result that is a sum.
