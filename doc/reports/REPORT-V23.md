# Report: step V23 (occurrences written beside the lift, for `List.filter`, in comparison mode)

22 December 2026 · `doc/TASK-V23.md` · V23.1 to V23.5 done; W11 followed once step P22 had landed (section 3). Comparison mode: no production module changed, and production still refuses `List.filter`.

## Findings

1. **The arm written from the term is production's, expression for expression, for `List.filter`** and for every unit of the class whose source and arm say the same (section 3). So a switch would change no generated code there.
2. **Lean can copy a recursive call before the lifter reads the source.** In a recursive `@[logic]` definition, `(fun r => add r r) (f k)` is lifted as `add (f k) (f k)`. Over a coin it answers 0, 1, 1, 2, where `let r := f k; add r r` answers 0 and 2. This breaks D27. Lean reduces a redex whose arguments are all calls of the definition's own group (`betaReduceLetRecApps`) when `Cleap/Meta/Surface.lean` declares the skeleton. **Nothing in this step can see it:** the lifter and the translation here both read the source after the reduction. A text search of the library and the examples found no definition of this form. **Since mended** (PR 321, `doc/trace/Q16.md`): the front end keeps the redex, and compares the body declared with the one written. A definition lifted by `logic_narrowing` after Lean has stored it is still read as stored.
3. **Production's check of the supplies looks at the wrong argument in units with a type parameter.** `recCallSupplies` takes the third argument of a recursive call, which is the supply in a recursion on a number. In `List.filter.G` the third is the continuation. A list unit with two independent calls at one supply, each an operation's argument, is accepted by production's checks (`V23Tests.sameSite`). The generator builds only recursions on numbers from this check, so I know of no wrong result. The validator reads the supply by the lifter's record. **It must be mended before a switch** that removes G3's first check for these units, since the second would then see nothing. `findings` takes the place from the level's type.
4. **The two accounts disagree on one unit, for a good reason** (`V23Lams.nested`): two matches on one bound result, one inside the other. In the first's arm the lifter knows the result and writes the constant. The source's term selects on the result again. The exception is withheld and both terms are shown, as W8 asks.

## 1. Theorems

| # | Statement | Where | Axioms |
| --- | --- | --- | --- |
| H1 | `once_sound`: two runs that no selection separates have two sites | `Cleap/Bridge/V23Term.lean` | `propext`, `Quot.sound` |
| H2 | `Made.disjoint`: independent calls have disjoint supplies | `Cleap/Bridge/V23Rec.lean` | `propext`, `Quot.sound` |
| H3 | `den_congr`, `covers`: the value depends on the predicate only at the runs made | `V23Term.lean`, `V23Rec.lean` | `propext`; `propext`, `Quot.sound` |
| H4 | `List.filter.occObl`, generated through `obl_of`, naming the unit | `Cleap/Bridge/V23Fixtures.lean` | `propext`, `Quot.sound` |

H1 to H3 hold for every term. V20's invariant and V21's obligation for `List.filter` are proved again from the term (`filter_inv`, `filter_g3Obl`), and are the statements those steps emit.

## 2. Tests

| Id | Result |
| --- | --- |
| T1 | The seven terms give the appendix's numbers. A selection inside a delayed computation that is run twice is two selections, and their arms don't exclude each other |
| T2 | Every form is written and read back. Each mutation is caught, by S5 in every case (below) |
| T3 | Every wrong lift of step V21 is refused. A guard's arm, a matcher and a fuel level that run a call twice are refused beside an arm that is `List.filter`'s own. Another unit's theorem, another statement about the unit and a missing theorem don't count. A different table under the same term is refused by the comparison, and by the kernel (S4) |
| T4 | Section 3 |
| T5 | A unit that fails G3 and has a site that isn't literal: with the exception granted, the outcome is the site, and all three checks are printed |
| command | Records 4 declarations. An injected failure after the work, or after the first declaration, leaves nothing, and a retry succeeds |

What catches a mutation of the arm:

| Mutation | S4 (value) | S5 (reading) |
| --- | --- | --- |
| A binding that isn't used, dropped; the same for a delayed one | no | yes |
| A binding exchanged with a delayed one, in either direction | no | yes |
| Two calls in place of two reads of one result | no | yes |
| A binding written as a redex | no | yes, as unreadable |
| The arms exchanged | yes | yes |
| Another site | yes | yes |
| Another operation | yes | yes, as another table |

**S4 finds none of the changes that G3 is about.** They change how often something runs, and not a value.

## 3. The comparison on the tree (T4)

On this branch, from `main` at `c62ed17`, over the units in the import of all modules:

| | Units |
| --- | ---: |
| lifted | 1006 |
| of the class's type | 8 |
| the arm written is production's | 7 |
| withheld (`nested`, finding 4) | 1 |

**The only one of the 8 that isn't this step's own is `List.filter`.** The other seven were written for the test: a recursion bound before the match, a bound result not used, arms exchanged, a selection inside an operation, a source redex, an arm with no call. So the evidence is about the ways a source can bind, and not about many programs. Step V21's reader agrees on 6 of the 7. It can't read a selection inside an operation.

No source of this class gives a `delay`: the lifter writes no delayed computation there. That form is tested on terms only.

**The names of calls (W11).** Since step P22 the lifter's record names a returned function by its call, and step V22's reading names it from the body. Over the import of all modules, at `main` `e04d85c`, all 821 bodies with a record were read by both. They name the same 69 sites, and the same function at each. Step P22 made this comparison from the record's side. `Cleap/Bridge/V23Calls.lean` also makes it from the body's, so a call that the record leaves out is found. In a unit of `List.filter`'s class neither names any: its one function is a parameter.

## 4. What is still trusted, against section 5 of the note

| The note | Now |
| --- | --- |
| 1. The term is the source's meaning | Trusted. Compared with the lifter's account, which starts from the same pre-definition (finding 2) |
| 2. `emit` writes what the term says | Checked for each unit by a reader written apart from it, and by equality with production's arm |
| 3. The run count of the matcher and the fuel level, and of the other arms | Compared with the class's equations as written (`V21Exact.exactly`) |
| 4. Lean's declaration and the compiled code keep the bindings | Trusted. The arm read is the elaborated one, and the kernel ties it to the declaration by value only |

## 5. Is the switch ready to be proposed?

By the six conditions of the note's section 6: **not yet.** One thing remains.

| Condition | State |
| --- | --- |
| 1. One procedure decides | `decideUnit` returns the evidence's data or a typed reason, and the command and the comparison both call it. Production doesn't call it yet: that is the switch |
| 2. It discharges G3 only, and every other check runs | Done in the comparison (`findings`, `outcome`). In production the checks are one pass that stops at the first, and the check of the supplies must be mended first (finding 3) |
| 3. It fails closed | Done |
| 4. The evidence is for the unit as it is now | Done (`noException?`: the term and the table are made again, and the theorem's type is compared) |
| 5. The regressions stay | Done |
| 6. Representation first, with S5 on every unit of the class | Done, on 7 units |

It is production's check of the supplies, which must take the supply's place by type (finding 3). The fault of finding 2 is mended.

## 6. Decisions and readings

- **A match on an expression is a binding and a selection on the bound result,** as the lifter writes it (D27). The appendix's `filt` selects on the predicate's call directly. Both are terms, and they write different arms.
- **Operations are numbered by their place,** so a term and its table determine each other. An operation is as large as it can be: `a :: a :: r` is one.
- **`select` gives a list only,** where the appendix also allows a Boolean. No unit of the class needs the other.
- **A run isn't only a digit.** Arms are compared by the address of their selection, so one written selection run twice is two.
- **S1 failing withholds the exception** and doesn't fail the lift. The term is well formed by its type; what fails is the reason for the exception.
- **A unit outside the class is an error of the command,** since the command was asked for that unit. The comparison reports it and goes on.
- **`List.filter`'s class takes the predicate before the list** in its fuel level. `V23Lams.listFirst` is outside for that reason only.
- **The brief and the design agree** where both speak.

## 7. Census

The production verdicts are unchanged. `Audit/pins/records/`, `main` at `c62ed17` and this branch:

| | validated | failed | no record |
| --- | ---: | ---: | ---: |
| `main` (`c62ed17`) | 779 | 6 | 6 |
| this branch | 787 | 6 | 6 |

The eight additions are the programs of `Cleap/Bridge/V23Lams.lean`. No line that was there changed. Production refuses six of the eight by G3, as it does `List.filter`, and `Cleap/Bridge/V18Tests.lean` has a new pin that lists them, one for each module with such a disagreement. That is the one file changed that isn't new, besides the generated lists.

## 8. The encoding for `List.zipWith` (W10)

Written down in section 8 of the note, and checked in Lean without being built. One form changes: a selection has a continuation for each constructor, each under the types it binds. A Boolean's bind nothing, so `List.filter`'s forms keep their types, and every present term embeds with no cast. The lifter's arm for `List.zipWith` also binds the list it has taken apart and doesn't use it, which the term must be able to write.

## 9. Proposals

- **P1.** Mend finding 2 in `Cleap/Meta/Surface.lean`, and compare the skeleton declared with the one intended. Done in PR 321.
- **P2.** Take the supply's place from the level's type in `recCallSupplies`, before any switch.
- **P3.** Then the switch for `List.filter`'s class: `Lift.lean` writes the arm from the term, and production asks `decideUnit`.
