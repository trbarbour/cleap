# Report: step M108 (the guards that a contradiction rests on)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M108 (PR 976) · base: main 99c108b0, Lean 4.36.0 · theory: `Cleap/Bridge/M108Support.lean` · queries: `M108Client.lean` · tests: `M108Tests.lean` · trace: `doc/trace/M108.md`

**An accepted derivation gives a list of guard numbers, and these guards are enough: every other guard can be replaced by any guard whatever, and the contradiction is still there.** This is proved for all terms, public inputs and replacements, for evidence about every value and about one.

- **The equation of a requested value is told apart.** It is a flag beside the numbers, never one of them. Evidence about one value stays about that value.
- **The numbers of the guards stay, and those of the rows don't.** An equation has two rows and an inequality has one. So the derivation has to follow its rows, and offered as it was it is refused.
- **The list is enough, and no more is promised.** It can be longer than needed, and another list can do as well. The tests show both.

No message, command, rule or table is changed, and nothing is stored between requests.

## 1. What was there, and what is new

Step M98 names the part of the term behind each row (`account`), proves that the named guards never all hold (`guards_met`), and that a derivation stays accepted where the named rows are the same under the same numbers (`same_rows`).

| New | |
| --- | --- |
| `support` | the numbers of the named guards, rising, each once, and the flag for the value's equation |
| `trim`, `trim_check`, `trim_support` | rows added with the multiplier 0 are left out. The derivation stays accepted, and no guard is added to its support |
| `replace` | the term with other guards outside the support. The private unknowns, the number of guards and what stands after them stay |
| `replace_guards`, `replace_value` | **the moved derivation is accepted for the new term** |
| `replace_guardSupport`, `replace_valueSupport` | and it has the same support |
| `replace_excl`, `replace_not` | so the new term has no result, or not this value |
| `replace_confirmed` | `#logic_neg_confirm`'s check accepts the moved evidence, with the same table and the same claim |
| `without_equation` | evidence about one value whose support has no equation is evidence about every value |

## 2. The cases of the brief

`crowd` asks for `a` with five guards: `a + b = t + 4`, `2a + 1 ≤ 2b`, `b ≤ a`, `b ≤ a` again, and `t + 5 ≤ 3`.

| Evidence | Support | What it shows |
| --- | --- | --- |
| guard 1, twice guard 2 | 1, 2 | |
| guard 1, twice guard 3 | 1, 3 | **equal guards are told apart**, by the number that was used |
| guards 1, 2 and 3, once each | 1, 2, 3 | **not the smallest**: guard 3 can go |
| the first, with guards 4 and 0 taken 0 times | 0, 1, 2, 4 | **a multiplier of 0** puts a guard in the list. After `trim` it is 1, 2 |
| guard 4 alone | 4 | **the false guard** is enough by itself, and stands in no other list |

Each was replayed by the kernel with two sets of replacements, one of true guards and one with false ones, in which equations become inequalities and the other way round.

**What can't be replaced:** without guard 2, `a = 0`, `b = 1` satisfies the rest, so no derivation is accepted (`needed`).

**About one value.** `even` asks for `w` with `w = 2u` and two other guards. The evidence that 7 is no result has the support "guard 1, with the value's equation". Whatever the two others are, 7 is no result (`seven`), and 8 is one if they are true (`eight`). Offered as evidence about every value it is refused, before and after.

## 3. Status

| Claim | Status |
| --- | --- |
| Replay after any replacement, same support, same claim; `trim`; rising numbers | proved, axioms `propext` and `Quot.sound` |
| The supports and the moved derivations of the two queries | computed by the kernel |
| A smallest support | not claimed. Finding one is another problem, and `crowd` shows that there can be several |

Nothing was measured, since nothing here runs in a command.

**First unmet obligation:** a public list of guards. The numbers count from 0 in the order of the term, but a message would have to show the guards themselves, and to say that the list is enough and perhaps not smallest. The review of step M98 asks to hold such a message until this difference is settled. It is settled here in the theorems, and not in any wording.

**A limit of `replace`:** the number of guards stays. A guard that is taken away altogether is covered only as a true one, such as `0 ≤ 0`.
