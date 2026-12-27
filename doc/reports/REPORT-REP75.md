# Report: step REP75 (the gap for a tester that sees trees)

26 December 2026 · Claude for Timothy Barbour · Brief REP75 in `doc/TASK-LEAN-AFTER-867.md` (PR 928) · Base `a5558f9c` (#926), which contains REP66 · Lean 4.36.0 · New module `Cleap/Bridge/REP75Last.lean` · Tests `Cleap/Tests/REP75Gap.lean` · Search `scripts/rep75/search.py` · Trace [REP75](../trace/REP75.md)

## 1. Answer

[REP66](REPORT-REP66.md) left 16 to 57 orders for a tester that sees what the two pieces do, for four shared fields. Now:

| Result | Status | In Lean |
| --- | --- | --- |
| **At least 17 orders** in the worst case | proved | `seventeen` |
| **One order less than 57 for each field that shows one value only**, so at most 53 if all four do | proved | `thrifty`, `bounds` |
| The last-field lemma for programs of the source language | proved | `last_same` |
| A tester that knows the environment in advance needs at most one order for each set of fields, so 16 | conjecture, from a finite search with one to three fields | none |

**The worst case for all inputs is between 17 and 57.** The upper end doesn't move: if every field shows two values, the new tester still asks 57 orders. **I expect the true number to be close to 17** (section 5).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. A last field with one value

Let the client know all fields but `a`, and let `a` have one value in each state that can come up. It may toss any number of coins on the way. If two pieces agree before `a` is known, and once it is known, then they agree also for the client that asks for `a` after the result (`last_obs`).

REP66 had this in a small model of its own. Here it holds for the trees of [REP38](REPORT-REP38.md), and by `same_iff` for the programs `env F` and `Piece.tm` of the source language (`last_same`). It isn't proved for environments and pieces outside of REP38's model.

* **One value, several histories** (`histories`, `worst_one`): the field tosses one or two coins and has the same value in each of the three histories. The lemma applies, although its premises aren't trivial.
* **Two values** (`worst_two`): the lemma is false. One piece asks for the field and tosses a coin, the other one tosses first. Only the client that asks for the field after the result sees which coin was which.

## 3. At least 17

The idea is that a tester must choose an order before it knows what kind of field it meets.

* There are **two environments**. In both each field has a coin of its own. In the first one no field shows anything. In the second one the field `0` shows its coin.
* **One left piece** serves for both. It chooses by coins between 41 pieces, and a right piece changes one of them (`left`, `right`). `comps_only` checks by evaluation in which orders each pair differs.
* **First environment** (`need_first`): the tester needs an order for each set `g` of fields before the result. For each field `a` outside of `g` it needs one without `a`. So if it asks 16 orders only, nothing comes after the result in any of them (`all_empty`).
* **Until it asks for the field `0`, both environments look the same** (`same_look`, `Tester.first_common`). By the last point it first does so with an order that has `0` *before* the result.
* **Second environment** (`need_second`): for each of the eight sets without `0` it needs two orders, one with `0` after the result and one without. The order above isn't one of these 16. So there are 17.

Each family of lower bounds has one environment, as the brief asks. The two families are joined by the common beginning of the path.

## 4. A tester that saves orders

`frugal` first asks for all fields and then the result. It sees there which fields have one value only (`constant_iff`). For each of these it leaves out the order "all other fields, the result, this field", which every fixed family needs. The rest is REP58's family, up to the first difference.

It is right for all environments and pieces of the model. The bound counts whole orders, the first one included, and holds for all inputs. If the two trees differ at once, it stops after one order.

## 5. Where the number should be

`scripts/rep75/search.py` asks how many orders are needed if the environment is known. It builds all pieces up to depth 3 for an environment with one to three fields, with those from hidden fields. It then finds a least set of orders that tells all of them apart. The set is tried on every piece, so for these pieces the number is exact. Deeper pieces could need more.

| Environments | Orders needed |
| --- | --- |
| all fields only wait: one, two, three fields | 2, 4, 8 |
| two fields, one shows its coin | 4 |
| two fields, both show their coins | 2 |
| 300 with two random fields | at most 4 |
| 100 with a random field and one that waits | at most 4 |
| 40 with three fields of simple shapes | at most 8 |

So no environment needed more than one order for each set of fields. That suggests at most 16 for four fields and a known environment, and a few more to find out which environment it is.

**Limits of the search.** Deeper pieces may differ in more ways, so a number in the table can be too small. A piece in this model doesn't act on the value of a field. The trees are compared by hashes.

## 6. The first missing lemma

A better upper bound needs a saving for fields with **two** values. The lemma would be: if `a` shows two values once all other fields are known, and so does `b`, then the orders "all but `a`, the result, `a`" and "all but `b`, the result, `b`" aren't both needed. All searches agree with this, and I have no proof. The difficulty is that a field may show two values in some states and one in others, so a saving in one state may be lost in the next.

A better lower bound than 17 by the method of section 3 needs an environment in which more than 16 orders are needed. The search found none.

## 7. Limits

* **Four fields that are bits,** and a result that is a bit.
* **The environments and pieces of REP38's model.** A lower bound there holds for the source language as well. The upper bound of `thrifty` is about this model only.
* Orders of the 168 only, each asked as a whole.
* **Trust.** As in REP66: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,683 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP75Gap
python3 scripts/rep75/search.py
```

**Shared files changed:** none. The two modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
