# Report: step M167A (`#logic_neg_find` says how a named input has to change)

28 December 2026 · decision: Tim's choice "Only when asked" on a card, 28 December · base: main d131e82a with step M155's new limits, Lean 4.36.0 · code: `Cleap/Bridge/NegFindChange.lean`, and the last lines of `NegFind.lean` · tests: `Cleap/Tests/M167ATests.lean` · check: `scripts/m167a` · trace: `doc/trace/M167A.md`

**Where a query has no result, the user can name one input and gets the nearest number that has one.**

```
#logic_neg_find (changing := budget) short7.plan

no result at this input, since these can't hold together:
  guard 25: 6 ≤ aMon + bMon + cMon
  … six more guards
budget: exactly 7 more is enough (59)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
```

- **Without a named input every reply is as before.**
- **Every number in the line is checked by the kernel**, with step M167's theorem.
- Of 646 lines compared with step M167's record, all agree.

## 1. What the line says

All other inputs stay as they are.

| Line | When |
| --- | --- |
| `budget: exactly 7 more is enough (59)` | 59 has a result, and no number from today's up to 58 has one |
| `k: exactly 1 more is enough (4); exactly 1 less is enough (2)` | both directions help |
| `ben: no number helps while the other inputs stay as they are` | proved for every number |
| `budget: no change is needed` | the query has a result |
| `budget: at least 7 more is needed (59), and whether that is enough is undecided, since …` | a search stopped after it had excluded a part |
| `…; whether less helps is undecided, since …` | one direction is open. The other one is still said |
| `hi: how it has to change is only said for a request for any result` | one value was requested |
| `lo: how it has to change is only said where the fast search answers` | the table was asked |

"Exactly 7 more is enough" is about 59 alone. With other queries a larger number can fail again.

## 2. The form of the command

The card had proposed `#logic_neg_find short7.plan changing budget`. **This was changed.** Lean would read `changing budget` as two more arguments of `short7.plan`, unless `changing` became a reserved word in every file that imports the command. In the bracket before the answer it is no reserved word, and it looks like the inputs that users write already, `desk.input (needMon := 6)`.

The names are those of `#logic_graph … public`. Another name is an error that lists them.

## 3. What it costs

Nothing, unless an input is named. Then it is step M167's time on top of the plain reply: 0.1 s for the middle desk and 0.7 s for the slowest, in each direction.

The size of an input costs nothing, as for the plain reply. Step M167 counted the inputs' successors. Here its check works on the numbers as they are written, and `answerN_eq` proves that it is the same check.

If one of Lean's limits stops the extra search, the plain reply is still given.

The search has the limits of the command (`commandLimits`, with step M155's 1,024 bits for the last sum), so both parts of a reply can go equally far. The comparison of section 4 was made again with them.

## 4. How it was checked

- `scripts/m167a/check.py` asks the command about all 538 requests of step M167, without a name and with up to two names each. The expected lines come from step M167's record, which was compared with a count of plans that doesn't use Lean: 410 exact, 236 where nothing helps, and 86 without a need for change. No line differs, and without the line each reply is the plain one.
- The tests of `#logic_neg_find` and the two printed desk sessions (`scripts/lu6`, `scripts/lu7`) pass unchanged.
- The command still declares and records nothing, also after a failure (`E5Fixtures.Find`).

## 5. What isn't covered

- Requests for one value, and two inputs at once.
- The guides don't mention it yet. The thread for Lean usability does that after this has landed.
