# Report: step REP92 (a third environment doesn't force an eighteenth order)

27 December 2026 · Claude for Timothy Barbour · Brief REP92 in `doc/TASK-LEAN-AFTER-928.md` (PR 976) · Base `e5802be8` (#998), which contains REP75 (#942) · Lean 4.36.0 · New module `Cleap/Bridge/REP92Own.lean` · Tests `Cleap/Tests/REP92Third.lean` · Search `scripts/rep92/search.py` · Trace [REP92](../trace/REP92.md)

## 1. Answer

**No, not with environments of this kind.** [REP75](REPORT-REP75.md) forces a tester that sees trees to 17 orders, with two environments. In both each of the four fields has a coin of its own. In the first one no field shows its coin, in the second one the field `0` does. The family here has all 16 choices of fields that show their coins, so also every third environment with a second revealing field.

| Result | Status | In Lean |
| --- | --- | --- |
| If it is known which fields show their coins, **16 orders** tell all pieces apart | proved | `sixteen`, `sixteen_clients` |
| One order shows which of the 16 environments it is | proved | `first_shows` |
| So one adaptive tester asks **17 orders at most** and is right for the whole family | proved | `third_right`, `third_path` |
| **17 is the exact number for this family** | proved | `seventeen_exact` |
| The same 16 orders aren't always enough if fields share coins | checked example | `outside_fails` |

**This is a limit of the family, and no upper bound for all environments.** For these the bounds stay at 17 and 57.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Why the idea fails

The idea was that a third environment stays hidden until the tester has spent its orders on the first two. The order that asks for **all fields, and then the result** defeats this. A field that shows its coin has two values there, and a field that only waits has one. So the first answer shows all revealing fields together (`first_shows`), and it does so for any two pieces.

What it costs is one order. It would be free only if this order were needed anyway. That is so if no field shows its coin, and then 16 orders are enough in total. In the second environment of REP75 it isn't needed, and that is where 17 comes from.

## 3. The sixteen orders

For each set `X` of fields there is one order (`split`): the fields of `X` that wait come before the result, and those that show their coin come after it. The proof has three steps.

* **What a piece does in such an environment is a short form** (`form`): coins, and requests for fields that show their coin. A waiting field that isn't known is only a coin. What a client sees depends on the form (`read_form`).
* **The form is seen** by the client that asks for nothing after the result, together with those that ask for one shown field (`form_inj`). A request for a shown field is where its value becomes fixed. A coin of the piece leaves it open on both sides (`shows_both`).
* **Other orders add nothing.** A shown field before the result only removes its requests (`form_drop`). For a waiting field after the result one has to know on which paths the piece asked for it already. Two forms say this, one with the field known before the result and one without: where the tree has twice as many leaves, every path has asked (`full`, `form_last`).

So orders with at most one field after the result are enough (`own_all`). Of the 16 orders those with two or more shown fields aren't needed. For two shown fields 12 are left, for three 8, and for four 5. This counting isn't stated in Lean.

`sixteen` is about all pieces of [REP38](REPORT-REP38.md)'s model, not only the 41 components of REP75. By `sixteen_clients` it holds for all clients of the source language.

## 4. The lower end

`seventeen_exact` needs that a tester asks 17 orders even if it must be right for this family only. REP75 proves it for testers that are right for all environments. Its argument uses the two environments only, so it is repeated in the test file with the weaker premise (`JudgesOwn`). No new idea is in it.

## 5. Outside of the family

In `outside` the first two fields share two coins. Each looks at the second coin only after some values of the first one. Two pieces ask for these fields in different orders, with a toss between them. They agree in all 16 orders of `sixteen`, and in the first order. They differ for a client that asks for one of the fields before the result (`outside_fails`).

So the tester `third` isn't right for all environments. The search gives an idea of how common this is: with two fields over three coins, the orders were enough in 113 of 120 random environments. This is a finite search with 458 pieces, so some of the 113 may fail for deeper pieces.

This doesn't show that an eighteenth order can be forced. In `outside` other orders could do, and the search of REP75 found no known environment that needs more than one order for each set of fields.

## 6. What is open

**An eighteenth order needs one of two things.** Either a known environment in which more than 16 orders are needed, or environments that the order for all fields can't tell apart although their needs differ. Without both, the argument of section 2 gives 17 again. Fields that share coins are the place to look for both. The order for all fields doesn't always show who shares a coin with whom: if the field `0` looks at two coins, and the field `1` at one of them, then after `0` nothing is left to see of `1`.

## 7. Limits

* **Four fields that are bits, each with one coin of its own,** and a result that is a bit. `own_all` holds for any names of the fields, but the model has four coins.
* **A piece doesn't act on the value of a field.** This is the model of REP38.
* Orders of the 168 only, each asked as a whole.
* REP86 isn't used.

## 8. Checks and reproduction

On the submitted sources, all pass: `lake build --wfail` (2,849 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations, no violations), `lake exe coverage`, `lake exe inventory`, the seven `check-*.sh` scripts, `gen-e3-company.py --check` and `value_readers.py`. In a first run two modules of the base (`REP62Six`, `REP72Six`) ran out of memory side by side on a machine with 16 GB, and they passed one after the other. The self-tests of the checks are left to CI.

```text
lake build Cleap.Tests.REP92Third
python3 scripts/rep92/search.py       # ten seconds
```

**Shared files changed:** none. The two modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
