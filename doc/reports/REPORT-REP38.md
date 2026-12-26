# Report: step REP38 (which four-field tests are necessary?)

26 December 2026 · Claude for Timothy Barbour · Brief [REP38](../TASK-LEAN-AFTER-654.md) · Base `790d90cb` · Lean 4.36.0 · New modules `Cleap/Bridge/REP38Parity.lean`, `REP38Model.lean`, `REP38Link.lean`, `REP38Need.lean` · Tests `Cleap/Tests/REP38Four.lean` · Trace [REP38](../trace/REP38.md)

## 1. Answer

**The 92 tests are not all needed. 84 are enough, and no fewer.** The question is settled: lower and upper bound meet, and every family that decides is known.

The setting is that of REP29 and REP32. A closed program gives four bits, in any nesting. Two pieces with these fields free give a bit `y`, and a client shares both. An *order* `(g, y, t)` is a client that asks for the fields `g`, then `y`, then the fields `t`. REP29 has 108 orders that decide every client, and REP32 left 92 of them. A family of orders *decides* if two pieces that agree in all of its orders, in any one environment, agree for every client.

| Family | Orders | Decides |
| --- | --- | --- |
| REP29, all | 108 | yes |
| REP32, `fewer` | 92 | yes |
| **`chosen`** | **84** | yes, and the only one of the least size |
| least within REP32's 92 | 86 | yes; there are 64 such families |
| in every deciding family | 80 | not alone |

* **Upper bound** (`parity_iff`). Let `n` be the number of fields that aren't in `g`. The orders with `n - 1`, `n - 3`, … fields after `y`, together with those that end in `y`, decide every client. This holds for any number of fields.
* **Lower bound** (`least`). A family of the 108 orders that decides has at least 84. If it has fewer than 86, it contains all of `chosen`.
* **The criterion** (`decides_iff`). A family of the 108 orders decides exactly if it has the 80 orders `needed`, and for any two fields `a` and `m` at least one of `(y, a)`, `(y, a, m)` and `(y, m, a)`.

```text
chosen, by the number of fields before and after y
  none before:   0, 1 or 3 after    1 + 4 + 24
  one before:    0 or 2 after       4 + 24
  two before:    0 or 1 after       6 + 12
  three before:  0 or 1 after       4 + 4
  four before:   0 after            1            84 in all; needed is all but the 4 orders (y, a)
```

**The surprise.** REP32 leaves out the orders with one field after `y`, and keeps those with two. It is better the other way round where no field comes first: the 4 orders `(y, a)` make the 12 orders `(y, a, b)` superfluous. Both reductions are right, and they can't be combined.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. Why 84 are enough

REP32 shows that after `y` there are two cases. Either the environment is in one state in both programs, and nothing can differ later. Or some field `m` is known in both, with the same value (`one_known`).

In the second case asking for `m` makes no choice. So `m` can be put into any later order, or taken out of it, and the comparison says the same (`Known.put`, `Known.take`). An order with `k` fields after `y` therefore follows from orders with other lengths:

* if `m` is one of the `k` fields, from the order without it, with `k - 1`;
* if not, from the order with `m` at the end, with `k + 1`.

So of any three neighbouring lengths the middle one can go. `n - 1` has to stay, since the order with all `n` fields isn't among the 108. For four fields and nothing before `y`, the lengths 0, 1 and 3 remain of 0 to 3.

`mixed` says what else may take the place of `(y, a)`. If `m` is the known field, `(y, a, m)` and `(y, m, a)` say the same as `(y, a)`, so one of the three is enough for each `m`.

## 3. Why no fewer are

For each of the 80 orders there are an environment and two pieces that agree in the other 107 orders and differ in this one (`only`). For any two fields `a` and `m` there are two pieces that differ in `(y, a)`, `(y, a, m)` and `(y, m, a)`, and agree in the other 105 (`one_or_two`).

**Ten witnesses are enough**, one for each number of fields before and after `y`, and one for `one_or_two`. All are real programs of C6's language with one common environment of four coins.

| Order | The four fields | The pieces |
| --- | --- | --- |
| `(y, a, b, c)` | `a`: waits for `s`, `u`. `b`: waits for `s`, then for `w, z, u` or `u, z, w`. `c`: waits for `u`, `w` and shows `z`. `d`: waits for `s` | ask for `d` and toss, or toss and ask for `d` |
| `(y, a)`, alone or with `m` | `a`: waits for `s`, then for `u` or for `u, w`. `m`: waits for `s`. The others wait for `u`, `w` | the same with `m` |
| fields before `y` | each waits for a coin of its own | the pieces for the remaining fields, hidden behind these |

The hiding is REP29's `first` and `last`. `hide_iff` proves it once for every environment in which the hidden field has a coin of its own. The two pieces agree in an order exactly if the field doesn't come before `y`, or the inner pieces agree. So the class with three fields before `y` costs no more to check than the one with none.

**The numbers.** The 80 orders and the four sets for `(a, b)`, `(b, c)`, `(c, d)`, `(d, a)` are disjoint, and a deciding family meets each: 84. Without `(y, a)` it needs one more for each of the pairs `{a, b}`, `{a, c}`, `{a, d}`, and three for the other three fields: 86.

### Symmetry and nesting

The brief allows symmetry only with a justified relabelling. There are three steps, each a theorem.

1. `same_iff`: agreement of the two programs in an order is an equality of two finite trees, which don't mention the nesting. This is where the witnesses become programs.
2. `obs_map`: renaming the fields in the environment, the pieces and the order leaves the trees as they are.
3. `Wit.move`: so any list of the four fields, in any nesting, gives a witness its names.

A renaming can change the order of the fields before `y`, which the 108 orders fix. The witnesses are therefore checked against all 189 orders over the labels, with the fields before `y` in every order. `shapes` proves that four bits have five nestings, and the counts are checked in each.

## 4. Controls

* **Recovered:** REP29's witness for `(y, x₂, x₁)` with three fields, written in the new form, differs in this one of the 26 orders (`three_recovered`). `chosen` gives REP32's 23 for three fields (`chosen_three`).
* **Dropped:** for three fields `(y, x₁)` follows from the 23 by the new argument as well (`three_dropped`).
* **Negative:** `chosen` without any one of its 84 orders doesn't decide.
* **First failure:** two fields left. Then `(y, a, b)` isn't among the orders, `(y, a)` has nothing longer to follow from, and REP27's pieces show that it is needed. The rule leaves nothing out there.
* **A second reading:** `scripts/rep38/orders.py` shares no code with Lean. It runs the witnesses for all lists of alternatives, with every naming where at most one field comes first, and with one naming otherwise. It finds the same differences. It then goes through all `2 ^ 16` families that the criterion leaves open and finds 84 once and 86 within the 92 orders 64 times. The number 64 comes from this program and the criterion, not from a theorem.

## 5. Recommendation

* **Keep the executable procedures as they are.** The three-field one is unchanged, as the brief says. Nothing here needs a new command.
* A proof by hand that two pieces agree beside four or more shared fields may use `parity_iff`. It asks for the fewest orders known: 397 of 552 for five fields, where REP32 leaves 497.
* **Use the model for further witnesses.** `same_iff` replaces the evaluation of the lifted programs, which took REP29 about 70 seconds. All ten witnesses take about 15 seconds in the kernel, against 189 orders each.

## 6. What is left

* **Five fields or more.** `parity_iff` is an upper bound there. That it is the least is not shown.
* **Orders outside of the 108.** The lower bound is about families of REP29's orders. A client that isn't one of these, for example one that asks for a field only if `y` is `true`, isn't considered.
* **Results of other types than a bit**, and clients that run the piece at each use.
* **Trust.** As in REP29 and REP32: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 7. Checks and reproduction

On the base above, and again after merging `main` at `33310d40` (PR 695), all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The four modules under `Cleap/Bridge` build in about three seconds together, and the tests in about 40 seconds.

```text
lake build Cleap.Tests.REP38Four
python3 scripts/rep38/orders.py
```

**Shared files changed:** none by hand. The five modules are registered as examples, each by a file of its own, so the change needs no line in `CleapTests.lean` or `Audit/Library.lean`. No declaration is generated, so there are no pins. No production, CI, command or policy change.
