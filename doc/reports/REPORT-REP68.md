# Report: step REP68 (1,099 is the least number of tests for six shared fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP68](../TASK-LEAN-AFTER-811.md) · Base `dcb1d358` (`main` with #820, step REP53, and #835, step REP54) · Lean 4.36.0 · New module `Cleap/Bridge/REP68Any.lean` · Tests `Cleap/Tests/REP68Six.lean` · Trace [REP68](../trace/REP68.md)

## 1. Answer

**1,099 orders decide every client of six shared bits, and no fewer do.** One theorem, `six_least`, says all of it, for any nesting of the six bits:

1. There are 5,296 orders of the kind that REP54 considers, and the 1,099 of REP53 are among them, each once.
2. They decide every client that shares the result of a piece.
3. **Any** list of orders that decides has at least 1,099.

An *order* is a client that asks for some fields, then the result, then more fields.

**Point 3 says more than REP54.** There the first fields had to be in the order of the environment, and no field could come twice. Here an order is any two lists of fields. So the bound can't be avoided by odd tests.

**Seven fields need at least 6,396 orders** (`seven_lower`), by the same bound. Whether so few are enough isn't said here. The review has a finite search (`doc/NOTE-SEVEN-FIELDS.md` in #867) that suggests they aren't. It isn't used.

**Axioms.** `propext` and `Quot.sound` at most, pinned for ten theorems.

## 2. Orders of any kind

Each order says the same as a *tidy* one (`tidy_iff`):

* the first fields in the order of the environment, each once;
* after the result, only the fields that weren't asked for before, each once.

For example `x₂, x₁, x₂, y, x₁, x₃, x₃` says the same as `x₁, x₂, y, x₃` (`doubled`).

**Why.** That the order of the first fields doesn't matter is REP29's theorem `before`. The new part is that asking for a bit again tells nothing (`again_run`). The run with the second question is the run without it, with a known value put into the list of values at a known place. So one agrees exactly if the other does.

**What follows**, for any number of fields:

* A family of any orders decides exactly if its tidy orders meet REP46's condition (`decides_any`).
* The bound holds for it (`least_any`), and for the number of tidy orders (`least_same`).
* A family of the least size has no two orders that say the same (`least_nodup`).

`least_by` gives a bound for families from bounds for the tables, one for each number of fields that are left. So a better bound for seven fields left gives a better one for families at once.

## 3. Controls

* **An order twice** (`repeated`): a list of 1,099 orders with one twice, or with two that say the same, doesn't decide.
* **An order left out** (`one_less`): the family fails without any one of its orders.
* **The first fields in another order** (`reversed`): `x₂, x₁, y` isn't among the 5,296 orders. It isn't wrong either: it says the same as `x₁, x₂, y`. A family may be changed in this way everywhere and decides as before (`changed`).
* **A field on the wrong side of the result** (`moved`, `moved_example`): with `y, x₁` in place of `x₁, y` the family of 1,099 doesn't decide.

## 4. First obstruction

There was none to the join. REP54's theorem asks that the orders are of its kind. REP53 had proved that the 1,099 orders decide, but not that. It follows from one check, that no tail has a field twice (`candidate_nodup`).

## 5. Recommendation

* Use `Decides` with `decides_any` and `least_any` for statements about families from here on. They need no condition on the orders.
* No change to a procedure, command or default is proposed.

## 6. What is left

* **Seven fields:** the least number lies at 6,396 or above. No landed theorem gives an upper bound near it.
* **Clients that choose** the next field by what they have seen aren't orders. Whether they need fewer questions is REP66.
* **Tests that ask for the result twice**, or not at all, aren't orders here.
* **Trust.** As in REP29 to REP54: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The bridge module builds in about a second and the tests in eight.

```text
lake build Cleap.Tests.REP68Six
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
