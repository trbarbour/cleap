# Report: step M140 (the guards behind a refusal, on the original term)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1033.md`, M140 (PR 1147) · base: main b19ded70, Lean 4.36.0 · theory: `Cleap/Bridge/M140Shown.lean` · tests: `M140Client.lean`, `M140Tests.lean` · trace:
`doc/trace/M140.md`

**From accepted evidence, a list of guard numbers can be shown that is proved to be enough.** The numbers are those of the original term. With only these guards, and the equation of the requested value where it is
shown, there is still no result.

- **The evidence goes along.** Its references are changed to the shorter term, and it is proved that the check accepts it there.
- **The exception of step M122 can't happen here.** It needed a condition, because leaving out all guards can move a private number to the front. For accepted evidence the condition always holds (`clear_settled`).
- **Wrong evidence is refused first**, also where the wrong line is one that nothing needs.
- **The list isn't always smallest**, and nothing here says that it is. No command, rendering or message changes.

## 1. How it works

`explain` takes the term, the request and the evidence:

1. Check the original evidence. A refusal is returned as it is, with the original's line number.
2. Drop zero multipliers, then unused lines (step M126).
3. Collect the guards that the remaining rows come from, and whether the value's equation is among them. That is the list to show.
4. Leave out the other guards (step M122), and give each row in the evidence its new number.

If the value's equation isn't used, the shorter request is about every value.

## 2. What is proved

| Theorem | It says |
| --- | --- |
| `explain_ok` | The new evidence is accepted for the shorter term, and that term has no result, or not the requested one |
| `shown_enough` | The same holds on the original term whatever stands in the place of the guards that aren't shown (step M108) |
| `carried_source` | Every row that the new evidence names has the coefficients, the constant and the origin of the original's row |
| `places_shown`, `shorter_count` | Guard `j` of the shorter term is the `j`-th number that is shown, and there are no other guards |
| `carried_support` | The new evidence uses every guard of the shorter term |
| `clear_settled` | No private number moves to the front |
| `explain_error` | A refusal is that of the original evidence, and every refusal of it is returned |

**Why `clear_settled` holds:** one shown guard is enough for the condition. If none is shown and a private number is bound right behind the guards, the term has no equation for a value either. Then the evidence would
name no row at all, and from no row nothing can be refuted.

## 3. The cases of the brief

| Case | Shown | Note |
| --- | --- | --- |
| Evidence from guard 3, which equals guard 2 | 1, 3 | the one that was used, not the first equal one |
| Evidence that names both equal guards | 1, 2, 3 | enough, and not smallest |
| Both rows of an equation | 1 and the value | shown once |
| One row of an equation | 0 and the value | shown once; the shorter term keeps both rows |
| An equation with its swapped copy beside it | 1, 4 | followed by position; by content the row looks like guard 0's |
| The value is excluded by the result alone | the value only | the shorter term has no guard |
| The value stands in an unused line | 1, 2 | becomes evidence about every value |
| A private number right behind the guards | 1, 2 | never an empty list, by theorem |
| An unused line names row 99, or says a wrong constant | refused, line 0 | the rest alone would be accepted |

## 4. What isn't shown

- **Smallest lists.** In the second case guards 1 and 2 would do. Finding a smallest list is a search, and none is made here.
- **Wording.** How guards would be named to a user is open. Any such message is Tim's to decide.
- **First unmet obligation:** the evidence of the table's other rules, such as lists of multipliers (`freeN`). `explain` takes derivations only.

## 5. How to check it

`lake build Cleap.Bridge.M140Tests`. The kernel or the type checker computes every answer in the tests. Nothing was measured. No command, table, rule or default changes.
