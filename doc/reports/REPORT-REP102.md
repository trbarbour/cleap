# Report: step REP102 (can both last orders be needed, in different states?)

27 December 2026 · Claude for Timothy Barbour · Brief REP102 in `doc/TASK-LEAN-AFTER-976.md` (PR 1017) · Base `b65696a30a0bd6de1b104052d7a73ca7a65e7917`, which contains REP86 (#991) · Lean 4.36.0 · New modules `Cleap/Bridge/REP102Mean.lean`, `Cleap/Bridge/REP102Last.lean` · Tests `Cleap/Tests/REP102One.lean` · Trace [REP102](../trace/REP102.md)

## 1. Answer

**No.** There is no known environment in which the last orders of two fields are both needed, whatever coins the fields share and however many states there are. The *last order* of a field asks for all other fields, the result, and then this field.

| Result | Status | In Lean |
| --- | --- | --- |
| For any two fields, one of the two last orders follows from the other orders. The environment alone says which one | proved, any number of fields | `one_goes` |
| So there are no two pairs of pieces, one told apart by the last order of `a` only, the other one by that of `b` only | proved for four fields | `never_both` |
| All last orders but one can go | proved | `one_left` |
| Each known environment needs **54** orders at most, not 57 | proved for four fields | `fifty_four` |
| The one that is left can be needed | checked example of step REP86 | `alone` |
| In REP86's control `apart` the last order of the field `0` is needed. That of the field `1` isn't | proved for the forms of the pieces | `apart_other` |

There is no restriction on the environment, the states or the pieces beyond the model. This settles the question that REP86 left open, so the brief's search for an example has no target.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Why it holds

All fields but `a` and `b` are known. A piece then tosses coins, asks for one of the two fields, tosses, asks for the other one, and tosses. Look at the value of `a`, and at the **mean number of coins until it is fixed**. The client that asks for both fields after the result sees this mean, since it sees the whole tree. A coin that is tossed before `a` is read makes the mean larger, if `a` is still open.

Compare two means in one state in which `a` still shows both values after some reading of `b`:

* `direct`: `a` is read at once;
* `after`: `b` is read first, and then `a`.

**If `direct` isn't larger, then the last order of `a` can go** (`first_goes`). Suppose two pieces agree in all other orders. Then they agree in what they do with `b` when `a` is known. If they differ in what they do with `a`, then at the first difference one of them reads `a` at once, and the other one tosses first or reads `b` first with a coin before `a`. The second one has a larger mean, so the client that asks for both fields sees the difference.

**If `direct` is larger, then the last order of `b` can go** (`second_goes`). Now the two pieces agree in what they do with `a` when `b` is known. At the first difference one of them reads `b` at once. The other one reads `a` first in some run, which makes its mean larger.

The two cases exclude each other, and they compare numbers that depend on the environment only. That is why one state is enough and the others don't matter.

**If `a` has one value after each reading of `b`,** then there is no such state. In this case the last order of `a` says no more than two orders that ask for nothing after the result (`closed_last`). The proof compares the mean length of whole runs.

The means are natural numbers, counted in units of a small power of one half. There are no fractions, and no classical axiom.

## 3. What it saves

A family of 57 orders that is right for all environments always has the four last orders and all orders that ask for nothing after the result. It also asks for each two fields together after the result. So three of the last orders can go and nothing has to be added.

The proof goes field by field. Of two fields one can go, the other one is compared with the next field, and one is left at the end.

* Four fields that show coins of their own need 53 at most (step REP86, `four_open`). There the last one can go too.
* If only one field shows a coin, its last order is needed (step REP86, `alone`).

54 is an upper bound for a **known** environment. I don't claim that it is the least number.

## 4. Which of the two

`turned` is an environment with four coins and two states in which the second case holds. The first field shows whether the coins `0` and `2` differ, and tosses the coin `1` between them. The second field waits for the coin `2`. It takes three coins until the value of the first field is fixed, and only two if the second field is read first. In the other state the second field is the one that shows a coin.

## 5. The control of step REP86

In `apart` each of two fields shows both values, but in different states. The last order of the field `0` is needed there. In the first state the value of this field is fixed after four coins, and after three if the field `1` is read first (`apart_facts`). By `second_goes` the last order of the field `1` isn't needed (`apart_other`). So the control agrees with the theorem.

`apart_forms` checks by evaluation that the two pieces of that control have the forms that the theorem speaks of, that these agree in both states, and that they differ for the field `0` only.

This control is in a copy of the model with more coins, which isn't linked to the source language. For the copy the theorem is proved for the forms, not for the pieces.

## 6. Limits

* **Fields that are bits,** and a result that is a bit. `one_goes` holds for any number of fields, `never_both` and `fifty_four` for four.
* **A piece doesn't act on the value of a field.** This is the model of step REP38. The client may act on the values, since they are in the trees. The proof uses this: how often a piece asks for `a` early must not depend on `b`.
* **A known environment.** The bounds 17 to 57 for a tester that doesn't know it stay as they are. The family of 57 for all environments needs its four last orders.
* I haven't looked for an environment within the four coins of the model that does what `apart` does.

## 7. Checks and reproduction

On the submitted sources, all pass: `lake build --wfail` (2,919 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations, no violations), `lake exe coverage`, `lake exe inventory`, the seven `check-*.sh` scripts, `gen-e3-company.py --check` and `value_readers.py`. The self-tests of the checks are left to CI.

```text
lake build Cleap.Tests.REP102One
```

**Shared files changed:** none. The three modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
