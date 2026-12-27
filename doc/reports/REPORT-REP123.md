# Report: step REP123 (overlapping lists of failed paths)

27 December 2026 · Claude for Timothy Barbour · Brief [REP123](../TASK-LEAN-AFTER-1147.md) (PRs 1201 and 1203) · Base `087b1f36` (PR 1199), which has [REP114](REPORT-REP114.md) (PR 1168) · Lean 4.36.0 · New module `Cleap/Bridge/REP123Paths.lean` · Tests `Cleap/Tests/REP123Queries.lean`, `Cleap/Tests/REP123Client.lean` · Trace [REP123](../trace/REP123.md)

## 1. Answer

**The failures of two lists can be counted from the paths alone, also where the lists overlap.** REP114 had to walk over all assignments for that. With the number from here its interval needs no walk. The test has a world of 2^28 assignments.

**The overlap of two paths** is found by the runtime itself. `meet` adds the entries of one path to the other with the runtime's `addBinds`. If they conflict, there is no result, and no assignment is in both. Otherwise the result is a path with exactly the assignments of both (`meet_sat`, `meet_none`). Its number is the known product over what is still unread, so the untouched unknowns count in full (`common_points`).

**Two counts of a union:**

* `union_two` is the formula for two lists: the two sums, less what the pairs have in common. It needs that each list is disjoint. That premise is decidable from the paths.
* **`cover` needs no such premise** (`cover_points`). It counts any list. For each path it takes off what the later ones share with it, and only paths that agree with it are looked at there. So nothing has to be made disjoint first.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. More precisely

* **The premise about a path** (`Fits`) is that each ID has one entry and that every entry fits the types. It is decidable, and all paths of a search have it (`fits_round`).
* **Equalities and nested types are covered.** Two paths can conflict although no label has two values in them: one says `x = y`, and the other gives `x` and `y` different constructors. A comparison of labels alone would miss that.
* **The order of the entries.** `posts` puts constructors first, from the top down, and equalities last. So an entry is added after all that it depends on (`posts_fit`).
* **The search's own failures** also hold assignments that a guard has refused, and these have no path. `mass_search_or` counts them together with a list, from the paths that the search left open.
* **`narrow`** is REP114's client for a number that comes with its proof. It says the same (`narrow_eq`).

## 3. The tests

A world of 8 assignments, with `x`, `y` and `z` as bits. Each row is also checked by a walk over the world.

| Paths | Alone | In both | In at least one |
| --- | --- | --- | --- |
| identical: `x = 0`, `x = 0` | 4, 4 | 4 | 4 |
| nested: `x = 0`, `x = 0, y = 0` | 4, 2 | 2 | 4 |
| in conflict: `x = 0`, `x = 1` | 4, 4 | 0 | 8 |
| independent: `x = 0`, `y = 0` | 4, 4 | 2 | 6 |
| one label shared: `x = 0, y = 0`, `y = 0, z = 1` | 2, 2 | 1 | 3 |

* **All 729 pairs** of the 27 paths over three bits agree with the walk (`all_pairs`).
* **Nested types** (`equalities`): five pairs in a world of 36 assignments, four with an equality, agree with the walk too.
* **`hopeless` of REP107** (`hopeless_joint`): 4 failures at fuel 0 and at fuel 1, as in REP114. At fuel 1 the plain sum would be 6.

**A large world** (`wide`): two cut matches can only fail, one if `a` is false, the other if `b` is. 24 more unknowns are never read.

| Failures used | Number | Interval for each value | Exact |
| --- | --- | --- | --- |
| the first list | 2^27 | 2^25 to 2^25 + 2^26 | no |
| both lists, joined | 3 · 2^26 | 2^25 to 2^25 | **yes** |
| the plain sum | 2^28 | 2^25 to 0, which is impossible | |

So the text gives each value 2^25 times (`wide_ways`). This is proved at fuel 0, with both matches cut. The whole test file is checked in about 7 seconds on this machine.

**Wrong ways that the tests rule out** (`wrong`, `premise_needed`, `cycle`, `unfit`):

* The plain sum gives 8 for identical paths, where 4 is right.
* The product rule for independent paths gives 1 for nested ones, where 2 is right.
* Two conflicting paths written one after the other have a product of 4, where 0 is right.
* The formula for two lists gives 8 if one list has a path twice, where 6 is right.
* A cycle of equalities has a product of 1, where 6 is right. `alone` gives 6.

## 4. What is not claimed

* **`cover` can take exponential time** in the number of paths, if many of them agree with each other. For a disjoint list the number of merges is quadratic at most.
* **That a path fails is still proved by hand**, as in REP107. Here only the number is computed.
* **`Dead.mass` itself still walks.** Who computes it instead of using the theorem gets the walk.
* **First unmet obligation:** a checker on the text that finds the dead branches and hands their paths to `failing`.
* **Trusted:** Lean's kernel, `source%` as the reader of the queries, and the meaning of the text.

I propose no change to the library.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,253 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 97,095 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP123Client
```

The three modules are registered as examples, by their own entry files. The generated query has pins of its own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
