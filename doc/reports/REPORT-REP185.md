# Report: step REP185 (the empty list and three absent ones)

30 December 2026 · Claude for Timothy Barbour · Brief REP185 in `doc/TASK-LEAN-AFTER-1508.md` (PR 1570) · Base `001d878051e87f7514eb0b44309bd2989dde4260` (#1569) · Lean 4.36.0 · Module `Cleap/Bridge/REP185Short.lean` · Test `Cleap/Tests/REP185Empty.lean` · Trace [REP185](../trace/REP185.md)

## 1. Answer

Step REP175A leaves three cases for 1,961 tails and seven fields. In the second one the extra lists are the empty one and three absent ones. **Of its 189 patterns 87 are left, and of its 58 classes 30** (`left`, `remains`). Three short arguments exclude the others, for every order of the fields in the lists.

The case isn't closed, and the bounds stay at 6,400 and 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The arguments

Leave out all tails with a field outside some set `ys`. The rest is a table for `ys`, whose extra lists are those with fields of `ys` only (step REP84). The empty list is always one of them.

1. **A list with three fields isn't alone among them** (`three`). Otherwise the table for these three fields has the empty list and this one as its extra lists. Step REP111 excludes that.
2. **Two absent lists don't have the same two fields** `x`, `y` (`same_two`). Without `x` both give `[y]`, and a table needs `[y]` once. So three tails would have to give `[y]`. Only `[y]`, `[x, y]` and `[y, x]` do, and one of them is absent.
3. **No list with two fields is in both others**, if these have three fields or more and one has four (`common_two`). Without either of the two fields only the empty list is left. So both faces have one of step REP111's arrangements, and the two have to agree on the other five fields. For each pair that agrees, there are two more fields `y`, `z` such that `y` is in the middle of both faces' tails. They can be chosen so that neither of the two other lists is within the four fields (`middles`, checked in the kernel for all pairs). Then the table for these four fields has one absent list with two fields, and step REP111 excludes that.

The first two hold for any number of fields.

Step REP149 is used in two places. It is already in the 189 patterns: a list that is alone in a face has five fields or more. It also gives a family by name, **`full_two`**: one absent list has every field and another one has two. The third list can be any with two fields or more, with any names and orders.

## 3. Counts

"Common" is the number of fields that all three lists have. A face without such a field has only the empty list left.

| After | Patterns | with 0, 1, 2, 3 common | Classes | with 0, 1, 2, 3 common | Lengths |
| --- | --- | --- | --- | --- | --- |
| step REP175 | 189 | 7, 36, 77, 69 | 58 | 3, 12, 22, 21 | 29 |
| `three` | 139 | 4, 23, 61, 51 | 44 | 2, 8, 17, 17 | 25 |
| `same_two` | 114 | 1, 17, 45, 51 | 35 | 1, 6, 11, 17 | 22 |
| `common_two` | 87 | 1, 17, 18, 51 | 30 | 1, 6, 6, 17 | 18 |

A pattern says which lists have which field, for lists in a fixed order. A class is a pattern for any order of the lists. Neither says anything of the order of the fields in a list, so these are no counts of ordered lists.

Lean's kernel computes the table (`counts`, `classes`, `triples_left`). The script `scripts/rep185/patterns.py` counts again from sets of fields, without Lean's definitions, and prints the 30 classes.

## 4. Checks and controls

* **Relabelling.** The conditions are stated on lists without any names (`Short`), and `tests_iff` says that the tests on patterns are the same in both directions. The order of the lists doesn't matter (`Short.perm`), and the 87 patterns are closed under all six orders (`turned`).
* **`needed`**: for each test a pattern that fails only this one.
* **`four_alone`**: a table for four fields whose absent list has all four and is alone. So `three` needs three fields.
* **`two_differ`**: a table for three fields with the absent lists `12` and `13`. So `same_two` needs the same two fields.

## 5. What is left

**First unmet obligation**: 30 classes. 17 of them have three common fields, and 13 have fewer. They are to be excluded in a second part, with searches on six fields. A search outside Lean suggests how:

* for the 17 classes with three common fields it found no table, already with the tails of up to six fields, for all orders of the lists;
* for the others it found none either, but for the larger classes only samples of the orders were tried.

Neither is a proof, and no theorem uses it.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP185Empty`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py`, `value_readers.py` and `python3 scripts/rep185/patterns.py`. The full build and the self-tests are left to CI. The test module takes about 62 seconds; its longest finite check (`middles`) takes about 21 of them in Lean.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
