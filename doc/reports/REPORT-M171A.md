# Report M171A: `#logic_neg_find (changing := x)` for queries that name their totals

29 December 2026 · decision: Tim's choice "Yes, adopt it" on the card that followed step M171 · base: step M170A · trace: `doc/trace/M171A.md`

**The command now says how a named input has to change wherever its search reads the query**, also where the query gives names to sums, or adds more than two numbers. Before, it said that this isn't read. For the desk of `Cleap/Bridge/M171Client.lean` with 7 hours needed on Monday and 10 in the budget:

```text
budget: exactly 1 more is enough (11)
```

## What changed

- `NegFind` uses `M171Seek.replyText` in place of `Change.replyText`, which is removed. The search, the limits, the kernel's check and the words are as they were. Requests without `(changing := …)` take the same path as before.
- `Change.change`, step M167A's search for plain lists of guards, stays for the studies that compare with it.
- `#logic_m171`, the private command of the study, is removed. Its tests now ask `#logic_neg_find`, with the same printed replies.
- The tutorial and the two pages of step LU7 no longer say that a query with names for sums isn't read.

## Evidence

- **Step M171's count**: 605 requests, 1,796 answers, none wrong, compared with trying every case without Lean. For 229 of these inputs the command had an answer already, and it is the same.
- **Earlier replies, asked again with this version**: `scripts/m167a/check.py`, 646 lines about an input, none wrong. `scripts/lu6/check.py` and `scripts/lu7/check.py`, all 12 and 22 printed replies the same.
- **One reply in the tests changed**, and it had to: `bounded` in `Cleap/Tests/M163ATests.lean` said "isn't read". Now it says "exactly 1 more is enough (6)". With `3 ≤ 2·x` the least `x` is 2, and `2·x + 2` is 6.

## Time

Step M171 measured 22 ms more for the middle input than step M167A's reader and 49 ms at most, and 0.12 s in the middle and 0.2 s at most on top of the plain reply. Tim was told this before the choice. No request got more than 100 ms slower.

## What still isn't answered

A request for one value, and a query that goes to the table, such as one with a choice or a `match`. The line says which.
