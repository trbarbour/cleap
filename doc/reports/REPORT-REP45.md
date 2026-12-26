# Report: step REP45 (lower bounds for five shared fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP45](../TASK-LEAN-AFTER-692.md) · Base `718ec4e7` · Lean 4.36.0 · New modules `Cleap/Bridge/REP45Model.lean`, `REP45Link.lean`, `REP45Need.lean`, `REP45Mixed.lean` · Tests `Cleap/Tests/REP45Five.lean` · Trace [REP45](../trace/REP45.md)

## 1. Answer

**397 is the least number of tests for five shared fields, among the 552 of step REP29.** The upper bound of step REP38 is reached, and every family that decides is known. The least family isn't unique.

The setting is that of REP29 and REP38. A closed program gives five bits, in any nesting. Two pieces with these fields free give a bit `y`, and a client shares both. An *order* `(g, y, t)` is a client that asks for the fields `g`, then `y`, then the fields `t`. A family of orders *decides* if two pieces that agree in all of its orders, in any one environment, agree for every client.

| Family | Orders | Decides |
| --- | --- | --- |
| REP29, all | 552 | yes |
| REP38, `chosen` | **397** | yes (`parity_iff`) |
| any family of the 552 that decides | at least 397 | (`least`) |
| in every deciding family, `neededOf` | 357 | not alone |

**The count, with few fields left.** The brief asks for the actual parity predicate, also where one field or none is left. `chosen` keeps both orders of a last field, `(g, y)` and `(g, y, a)`, and the one order with all five fields first. Any family that decides has all of these eleven (`few_left`), so 397 counts them rightly.

```text
chosen, by the number of fields before and after y
  none before:   0, 2 or 4 after    1 + 20 + 120
  one before:    0, 1 or 3 after    5 + 20 + 120
  two before:    0 or 2 after       10 + 60
  three before:  0 or 1 after       10 + 20
  four before:   0 or 1 after       5 + 5
  five before:   0 after            1              397 in all
```

**The criterion** (`decides_iff`). A family of the 552 decides exactly if it has

1. the 357 orders with no field after `y`, or with all but one of the fields that are left, or with one field left;
2. for any two fields `a` and `m`, where at most one other field `g` comes first, one of `(g, y, a)`, `(g, y, a, m)` and `(g, y, m, a)`;
3. for any three fields `a`, `b` and `m`, one of `(y, a, b)`, `(y, a, b, m)`, `(y, a, m, b)` and `(y, m, a, b)`.

Part 2 is step REP38's condition. Part 3 is new, and appears first with five fields.

**What the brief allowed for did happen:** tests outside the upper bound can replace some of it. Number the fields. Take `(y, a, b)` only where the numbers go up, and add `(y, a, b, m)` where they go down. This family has 397 orders and decides, and ten of its orders aren't in `chosen` (`another_least`). By the count of `scripts/rep45/orders.py` there are 121 least families. That is `chosen` and, as far as the number tells, one for each of the 120 ways to number the fields. This count isn't a theorem.

**Limit: 397 isn't the least number of all tests.** It is the least within the 552 orders. REP29 leaves out the orders that ask for every field after `y` while two or more are left, because they aren't needed. They can replace others all the same. The review after #726 (`doc/REVIEW-LEAN-AFTER-726.md`, in `main` since `da85c38`) has a family of 226 orders that uses them, supported there by a finite check. Step REP46 is to prove that it decides. So the two numbers don't contradict each other, and nothing here uses the 226.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. Why the criterion is enough

By `one_known` (REP38) either nothing can differ after `y`, or some field `m` is known in both programs, and can then be put into a later order or taken out of it. With five fields left, an order with four fields after `y` contains or omits `m`; the ones that contain it show that both programs know the same value. Part 2 then gives `(y, a)` for each `a`, and part 3 gives `(y, a, b)` for each `a` and `b`, whichever field `m` is. This is `mixed_two`. The other lengths follow from `parity_iff`.

## 3. Why no fewer are

Each witness is one environment and two pieces that differ in the orders named, and in no others of the 552.

| Witnesses | They differ in | Number |
| --- | --- | --- |
| `rep` | one order, for each number of fields before and after `y` in part 1 | 11 |
| `one0`, `one1` | the three orders of part 2, with no field first or one | 2 |
| `two0` | the four orders of part 3 | 1 |

Most are those of step REP38 behind one more hidden field. **Two are new.** In both `s` is a coin, the last field `m` is `s`, and the pieces are "ask for `m` and toss" and "toss and ask for `m`".

| Order | Fields |
| --- | --- |
| `(y, a, b, c, d)`, six coins | `a`: waits for `s`, `u`. `b`: waits for `s`, then for `u, z, w` or `w, z, u`. `c`: waits for `s`, `u`, `w`, looks at `z`, then waits for `x, v` or `v, x`. `d`: waits for `s`, `u`, `w`, `z`, looks at `x`, then waits for `v`, and shows `x` |
| `(y, a, b)`, alone or with `m`, four coins | `a`: waits for `s`, `u`. `b`: for `s = 0` it looks at `w`, and then at `u` or at `u` and perhaps `v`; for `s = 1` the same with `u` and `w` exchanged. The others wait for all four |

In the second one `b` alone makes choices of the same shape for both values of `s`. After `a` the coin `u` is known, and the shapes differ. If a field other than `m` is asked for as well, it makes the remaining choices, and the shapes agree again.

**From labels to programs.** The witnesses are over five labels. `Wit.sees` turns one into real programs of C6's language, two pieces with one common environment, for any names of the labels in any nesting. It says exactly in which orders of that nesting they differ. `must` then gives one order out of each named set to every family that decides.

**The number** (`lower`). There are 397 disjoint sets that a deciding family must meet: the 357 single orders; for each first field four sets of part 2, going round the other fields; and for each `a` and `b` one set of part 3, with the third field `a + 3 (b - a)` modulo five.

### What is new in the method

* **Any number of coins.** REP38's model has four, and the first new witness needs six. `REP45Model` and `REP45Link` have `n`. The trees, the pieces and the facts about one run are REP38's own; its files are unchanged.
* **`swap_iff`.** For the pieces used in most witnesses, agreement reduces to one question: do the later fields look the same for both values of one coin? That brings the check of the largest witness from 55 to 15 seconds.
* **No list of nestings.** Five bits have 14 nestings. `orders_names` proves that the orders of any nesting are the orders over the labels with names, so a count over the labels holds for all.

## 4. Controls

* **Recovered:** the same definitions and theorems with four labels give step REP38's criterion for four fields (`four_recovered`).
* **Negative:** `chosen` without any one of its 397 orders doesn't decide (`one_less`).
* **Negative:** the witness for `(y, a)` is seen by `(y, a, m)` too, so it doesn't make `(y, a)` necessary alone.
* **First obstruction:** with four fields left the lengths 1 and 2 can be mixed, with five the lengths 2 and 3. From there on the least family isn't unique, and the lower bound is no longer a matter of single orders.
* **A second reading:** `scripts/rep45/orders.py` shares no code with Lean. It computes the trees of all witnesses in all 552 orders, with the hidden fields written out in the pieces, and finds the same differences. It checks one naming.

## 5. Recommendation

* **Use `parity_iff` for five fields as it is.** Within the known tests it can't be improved.
* No change to a procedure, command or default is proposed.
* **For the fewest tests of any kind look at step REP46**, which allows the orders that ask for every field. There are 872 orders for five fields then.

## 6. What is left

* **Six fields or more:** `parity_iff` gives 2,326 orders for six. That it is the least isn't shown.
* **Orders outside of the 552**, clients that choose their next question, results of other types, and pieces that run at each use.
* **Trust.** As in REP29 and REP38: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The four modules under `Cleap/Bridge` build in about three seconds together, and the tests in about 50 seconds.

```text
lake build Cleap.Tests.REP45Five
python3 scripts/rep45/orders.py
```

**Shared files changed:** none. The five modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
