# Report: step REP141 (restrictions with three extra lists)

28 December 2026 · Claude for Timothy Barbour · Brief REP141 in `doc/TASK-LEAN-AFTER-1258.md` (PR 1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · New module `Cleap/Bridge/REP141Faces.lean` · Tests `Cleap/Tests/REP141Sizes.lean`, `Cleap/Tests/REP141Places.lean` · Trace [REP141](../trace/REP141.md)

## 1. Answer

Take a clean table for seven fields whose surplus are three lists. That there are such lists is a premise. Nothing here says whether such a table exists.

**If all three lists are absent, 23 of the 35 triples of lengths are left** (`sizes`):

| Shortest | Lengths that are left |
| ---: | --- |
| 3 | 3 3 3, 4 3 3, 5 3 3, 4 4 3, 5 4 3, 6 4 3, 5 5 3 |
| 4 | 4 4 4, 5 4 4, 6 4 4, 7 4 4, 5 5 4, 6 5 4, 7 5 4, 6 6 4, 7 6 4, 7 7 4 |
| 5, 6 | 5 5 5, 6 5 5, 7 5 5, 6 6 5, 7 6 5, 6 6 6 |

This comes from four restrictions:

* **At most four fields are in all three lists, and together they have 18 fields or less** (`few`, `total`).
* **No two of the lists have the same three fields** (`not_same`).
* **If one list has three fields**, no other field is in both others, and these have ten fields or less together (`three_sizes`).
* **If two lists have three fields**, they have one or two in common, and the third has at most five (`two_threes`).

**If one list is empty**, only once, the two others are absent with two fields or more each. They have **at most three common fields** (`common_three`), so ten or less together. If one has three fields, the other one has no others (`empty_three`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The faces

The *face* `x` are the tails without the field `x`. Its surplus are the lists without `x`, each as often as before (`Surplus.face`). So with three lists there are four kinds of faces (`Face`, `face_cases`):

| Lists left | What the face is | What is used |
| ---: | --- | --- |
| 0 | a tight table | REP94: at most four such faces |
| 1 | one tail too many | REP95: four fields or more. REP121, REP127, REP128: 38 of 1,800 lists by places (`alone`) |
| 2 | two tails too many, for six fields | REP110 |
| 3 | three tails too many, for six fields | not used |

## 3. The proofs

* **`three_sizes`.** Let `p` have three fields. A field `x` of both others that `p` lacks would leave `p` alone in the face `x`. But a list that is alone has four fields or more.
* **`not_same`.** Let `p` and `q` have the same three fields. If the third list has another field, the face without it lacks only `p` and `q`, and REP110 excludes that. If not, all three lists have the same fields. Then four fields are enough for a contradiction: the kernel tries all choices for the demands of the three lists, for the 36 possible orders (`four_none`).
* **`common_three`.** Without a field of both lists only the empty one is left. The other words are then a bijective table, with one of REP111's 90 arrangements. REP111's check says that such arrangements agree for at most three fields. Its lemmas are stated for one absent list, so their proofs are repeated here for any set of fields (about 100 lines).

**The rules for two lists don't carry over as they are.** With two absent lists and three fields, equal lists are never possible (REP110). With three lists over just three fields, `0 1 2` can be there twice, with `2 1 0` (`three_alone`).

## 4. Tables where the restrictions fail

A SAT solver found three tables for five fields with 68 tails, and the kernel checks them:

| Theorem | Extra lists | What fails with five fields |
| --- | --- | --- |
| `same_five` | `0 1 2`, `2 1 0`, `0 1 3` | `not_same` |
| `outside_five` | `0 1 2`, `0 1 3`, `0 2 3` | `three_sizes` |
| `common_five` | empty, `0 1 2 3 4` twice | `common_three` |

`other_lists`: other lists, and a table without one of its tails, are refused.

## 5. What the solver says, without a proof

* **It seems that no absent list has three fields.** If it has, then in some face with six fields only this list and one other are left. For the other one, 11 of 178 kinds are possible there, all with no common field or with five fields or more. With `three_sizes`, only two lists of five fields that both have the three can go together. None of these 256 combinations has a table for seven fields. So the 16 triples with four fields or more would be left.
* **It seems that with an empty list the two others have the same fields.** If only one of them has the field `x`, then the face without `x` has the empty list and one absent list as its surplus. The solver finds no such table for six fields. REP111 proves this for seven fields and left six open. With `common_three` both would have the same two or three fields.

Both would need certificates for six fields, as in REP110.

## 6. What is left

* The first unmet obligation is the 16 triples with four fields or more in each list, and the case with an empty list. The faces with two lists left are hardly used yet, because most results for two lists are for seven fields.
* That three lists always exist is the join of steps REP137, REP138 and REP139.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP141Sizes          # 13 seconds
python3 scripts/rep141/tables.py            # a second, needs python-sat
python3 scripts/rep141/tables.py --three    # some minutes
python3 scripts/rep141/tables.py --empty    # some minutes
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
