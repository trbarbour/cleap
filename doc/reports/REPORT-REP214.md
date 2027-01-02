# Report: step REP214 (three identical supports)

2 January 2027 · Claude for Timothy Barbour · Brief REP214 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `ab819a023895d5cc5451345a831ba019b23b910b` (`main` with #1761) · Lean 4.36.0 · New module `Cleap/Bridge/REP214Repeats.lean` · Test `Cleap/Tests/REP214Triples.lean` · Program `scripts/rep214/triples.py` · Trace [REP214](../trace/REP214.md)

## 1. Answer

**At most two absent lists have the same three fields, if some field is in no absent list** (`triple_two`). So the classes A, B and C are excluded in Lean. The proof counts places in words. It needs no search and no certificate, and it holds for any number of fields.

Two facts give it, and both say more than the brief asks for:

* **A list with `k` fields is absent at most `k / 2` times**, if some field is in no absent list (`count_le`). So a list with three fields is absent once at most.
* **Two different absent lists with the same three fields are each other's reverse** (`reversed`). This holds without the other field.

The same test takes eight classes more, which steps REP204 and REP208 had excluded by program only. By program, of the 4,241 patterns in 308 classes that step REP203 leaves, **4,200 in 297 are left**. The bounds stay at 6,400 to 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned. No premise is left open.

## 2. The proof

A table that lacks some lists has, for each field `x` and each word `u` without it, one word that becomes `u` without `x`, and one more for each absent list that does (`Lacks`).

1. **Places aren't neighbours** (`apart`). Let `y` be in no absent list, and take two words of the table that become `w` without `y`. If `y` is at the places `i` and `i + 1` in them, then both become the same word without the field between these places. That word has `y`, so no absent list becomes it, and the table can have just one such word.
2. **`count_le`**. If `w` is absent `m` times, then `m + 1` words of the table become `w` without `y`. None of them is `w`. So `y` has `m + 1` places among `k + 1`, and no two are neighbours. This gives `2m ≤ k`.
3. **`crowd`**. Only `k + 1` words become a word with `k - 1` fields without `x`: that word, and `k` with `x` in some place. Those of the table and the absent ones are different. If two different lists with three fields become the same word, that needs three words of the table and two absent ones, and there are four.
4. **`reversed`**. So two such lists differ without each of their fields. Each pair of fields then has the other order in the second list, which is the first one read backwards.
5. **`triple_two`**. Each list is there once, and each is the first one or its reverse.

No order of the fields is assumed, so cycles such as `012`, `120`, `201` are covered.

## 3. Order types and the number of letters

`types` checks in the kernel that each of the 36 choices for the second and third list is a turn of just one of seven. The program finds the same seven on its own.

| Lists with the same three fields | Order types | With a table for three fields | With a table for four or five |
| ---: | ---: | --- | --- |
| 1 | 1 | `012` | `012` |
| 2 | 4 | `012 210` | `012 210` |
| 3 | 7 | `012 012 210` | none |
| 4 | 16 | none | none |

So the restriction to three letters isn't enough, and the fourth letter is. This agrees with the digest of the plan. For six fields, one list with three fields can't be absent alone. This was known (step REP186A's patterns leave it out).

## 4. Classes

| Class | Patterns | Here |
| --- | ---: | --- |
| A: `1236`, and `456` three times | 4 | `abc` |
| B: `0123`, and `456` three times | 4 | `abc` |
| C: `01236`, and `456` three times | 4 | `abc` |
| `3456`, `2356`, `23456`, `12356`, `123456`, `012356` or `0123456`, and `456` three times | 7 × 4 | `others` |
| `456` four times | 1 | `all_four` |
| **Together: 11 classes** | **41** | |

`remains` states what is left for seven fields, after step REP203 and without a premise.

## 5. Use for other steps

* **REP215 (class D)**: in `0123`, `123`, `123` the two short lists are each other's reverse. That leaves 6 of its 42 order types, by program. In its other test, `0123`, `345`, `345`, it leaves 4 of 24.
* **Any step that searches orders**: a choice that has a list more than `k / 2` times, or two lists on one triple that aren't reverses, can be dropped first.
* `not_by` is step REP203's theorem for seven fields, for any list of shapes with `Never`.

## 6. Controls

| Control | Lean |
| --- | --- |
| A table for five fields that lacks `012` alone | `once` |
| One that lacks `012` and `210` | `twice` |
| One that lacks `0123` twice, as `count_le` allows | `four_twice` |
| Without the fourth field it fails: a table for three fields lacks `012` twice and `210` | `three_fields` |
| The check of these tables says no with a list more, another list, or a word less | `refused` |
| No table lacks `012` and `120`, with three fields or more | `no_other` |
| No table lacks `012` twice, with four fields or more | `not_again` |

## 7. What is proved, evaluated or estimated

* **Proved in Lean**: sections 1 and 2, the seven types, the exclusion of the 11 classes, and the controls.
* **Evaluated by program**: the counts 4,200 and 297, the table of section 3 beyond the named controls, and the order types left for REP215.
* **Not estimated**: how much of the other classes `count_le` saves.

**First unmet obligation**: none for this brief. Whether `k / 2` can be reached for five fields and a table for six isn't answered here. By the program for five fields the bound is reached for lists of three and four.

## 8. Cost and how to reproduce

`REP214Repeats` takes about one second. `REP214Triples` takes 25 seconds and 2.9 GB, most of it for the imports and the small tables. No proof takes more than 6 s. I have not timed the second kernel.

```
lake build Cleap.Tests.REP214Triples
python3 scripts/rep214/triples.py --small
lake env lean scripts/rep186/tables.lean | python3 scripts/rep214/triples.py
```
