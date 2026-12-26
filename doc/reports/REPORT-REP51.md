# Report: step REP51 (runtime paths and patterns of nested values)

26 December 2026 · Claude for Timothy Barbour · Brief [REP51](../TASK-LEAN-AFTER-726.md) · Base `1df24db1`, which contains REP37 (PR 709) and REP41 (PR 735) · Lean 4.36.0 · New modules `Cleap/Bridge/REP51Paths.lean`, `REP51Read.lean`, `REP51Bits.lean`, `REP51Search.lean` · Tests `Cleap/Tests/REP51Nested.lean` · Trace [REP51](../trace/REP51.md)

## 1. Answer

**A path of the runtime's search is a pattern of REP41.** The pattern is read off the path by following its entries from each unknown. Each place that the path leaves unread is a name. An equality entry is followed to its target, so two places that the path makes equal carry one name.

**An assignment satisfies the path exactly if its values agree with the pattern** (`sat_iff`). So three numbers are equal (`region_eq`): the assignments that satisfy the path, the values that agree with the pattern, and the product of the sizes of the unread places, which is the runtime's share.

**This holds at every depth.** The brief asks for one nested optional child. The proof didn't need that limit, neither for one path nor for the whole search.

**Empty types need no premise in the counts.** If an unread place has a type without values, all three numbers are 0. Inhabitation matters for another statement: that some assignment satisfies the path (`path_inhabited`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. What is observed, and what is assumed

The observation is a path: the list of decisions that an answer carries. An entry says that an ID has a constructor with a number of fields, or that it is equal to another ID.

| Assumption | Meaning | Where it is needed |
| --- | --- | --- |
| the unknowns are listed once | no place occurs twice in the world | `twice` counts 1 and 6 without it |
| `Linked W D` | each entry has a type, found by following the constructors on the path, and fits it | `absent_child`, `wrong_type`, `wrong_fields` |
| at most one entry for an ID, and a rank | two parts of the library's `WellScoped` | `cycle`: fits the types, has no pattern, 1 against 6 |

`Linked` is decidable. The other parts of `WellScoped` follow from it (`wellScoped_of_linked`).

## 3. The existing fragment

REP37's unknowns have constructors with bits. Each becomes a type of REP41 (`choiceTy`), and then

* the list of assignments is the same, in the same order (`all_nest`);
* a path that REP37 calls linked is linked here (`linked_nest`);
* **REP37's share is the count of the path's pattern** (`share_pattern`), and it is `share` of REP41 over the names that occur.

So the source's count of REP37 is a sum of counts of patterns, one for each answer (`ways_patterns`).

**A small gain.** REP37's product formula assumed that each unknown has a value. It holds without that (`region_share_any`).

## 4. Nested types

`Within W [] t` says that a term asks only for the unknowns of `W` and what is below them, at their types. It asks for a field only inside a match that took the constructor. For such terms:

* every path in the search fits the types (`linkedTree`). The hard case is an equality of two unknowns whose constructors are both known. The runtime then makes their fields equal one by one, and this can repeat at each level (`addAlias_type`);
* **the assignments under which the term means `v` are the shares of its answers `v`** (`searchAt_nested`), and each share is the count of a pattern (`answer_pattern`).

The other premises are REP37's: the term is `Good`, the node budget sufficed, and the answers are read correctly. For a guard of equalities `Good` only needs its IDs to be in scope (`guard_good`).

## 5. The examples

The main type is `Outer`: `none | some (c : Two)`, where `Two` is `none | two (a b : Bool)`. It has 1 + 5 = 6 values. The shares come from the search and are assignments by the theorem. The patterns are counted by listing. The last column uses ordinary Lean types only.

| Query for `true` | shares of the answers | patterns | plain Lean |
| --- | --- | --- | --- |
| `x` is `none` or `some (two _ _)` | 1 + 4 | 1 + 4 | 5 |
| `x` is `some c` and `c =:= y` (**a shared name**) | 5 of 30 | 5 | 5 |
| `x =:= y` after both are known to be `some`, then a bit of `x` | 2 of 36 | not listed | 2 |
| `clashT`: a guard asks for `two` where `none` is known | 6, from the other branch | 6 | 6 |

* **An inactive child.** On the path `some none` there is no bit to read, so the path stands for 1 and not for 4 (`inactive`).
* **A contradictory guard.** The path is refused, so there is no answer, and no assignment satisfies the entries together (`contradictory`).
* **An empty type.** For `none | some (e : Empty)` the search still has an answer for `some _`. Its share and its pattern's count are 0 (`nothing_inside`).
* **A generated query.** The search of an `@[logic]` query for the first row has the same paths, by evaluation (`generated`).

**Histories are another number.** If a program draws the tag, the inner tag and both bits first, the six values have 16 histories. The first query is `true` for 5 values and 12 histories, and `false` for 1 and 4, so no factor links the two (`histories`, `no_factor`).

## 6. Where it stops

* **The first failure: an answer isn't a witness.** With an empty type a path can fit, have an answer, and stand for no assignment. The counts are right, but a client that reads "there is an answer" as "there is a solution" is wrong there. `inhabited_needed` is the smallest case.
* **Recursive types** have no type here, since REP41's types are finite. An unread recursive value has no count.
* **Terms of `Bool` only.** `searchAt_nested` counts queries whose result is a bit, as REP37's language has them.
* **No source language for nested types.** `Within` and `Good` are proved by hand for each query. I haven't built a generator link beyond the one evaluated example. The generator still refuses `=:=` at such a type.
* **REP48** plays no part, as the brief says.
* **Trusted:** Lean's kernel, and `Val` as the meaning of a description `Ty`.

## 7. Recommendation

Use `sat_iff` when a later step has to say what an answer means: it gives each answer a pattern that can be read without IDs. A step that shows solutions to users should also check that the unread places have values. I propose no change to the library.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,413 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP51Nested
```

**Shared files changed:** none by hand. The five modules are registered as examples, by a file each in `Audit/examples/`, and the test module's one generated query and two types have their own pins in `Audit/pins/`. No production, CI, command or policy change.
