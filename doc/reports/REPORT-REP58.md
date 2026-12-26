# Report: step REP58 (57 is the least number of tests for four shared fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP58](../TASK-LEAN-AFTER-754.md) · Base `8605b85b` (with REP46, PR 766, and REP47, PR 771) · Lean 4.36.0 · Tests `Cleap/Tests/REP58Join.lean` · Trace [REP58](../trace/REP58.md)

## 1. Answer

**57 is the least number of tests for four shared fields, and it is known exactly which families of tests are enough.**

The setting is that of REP46 and REP47. A closed program gives four bits, the *fields*, in any nesting. An *order* `(g, y, t)` is a client that asks for the fields `g`, then for the result `y`, then for the fields `t`, its *tail*. There are 168 orders with `g` in one fixed order and any tail of new fields. A family of orders *decides* if two pieces that agree in all of them agree for every client. REP47's *groups* are sets of orders with the same `g` whose tails are the same up to one field.

| Result | In Lean |
| --- | --- |
| A family of the 168 orders decides exactly if it has an order of each of the 140 groups | `decides_iff` |
| Some 57 of the orders decide, and no fewer do | `minimum` |
| 20 orders are in every deciding family. For each of the other 148 there is a deciding family without it | `forced_iff`, `forced_count` |
| REP46's condition says the same as "an order of each group", for any number of fields | `meets_iff` |

**So for four fields REP46's condition is needed as well as enough** (`decides_iff_meets`). The review asked for this. For five fields and more that is open.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The translation

REP46 states its condition for each tail that is wanted and each field `m`: some tested tail is the same up to `m`, and if the wanted tail has `m`, some tested tail has it. REP47 states one demand for each word that remains.

* **From the groups to the condition** (`hits_meets`). A wanted tail without `m` is a word, so its group has an order. If the word is empty, the test with an empty tail serves. For the second half take another field `m'` that is left. The group of the word `m` up to `m'` has an order, and that has `m`. If no other field is left, the group of the single field serves. This holds for every family, whatever else it has.
* **From the condition to the groups** (`meets_iff`). A word over the fields other than `m` is itself a wanted tail. With one field left the condition only says that some tested tail has this field. That it is this field *alone* needs that tails ask for new fields, each once (`Fresh`). Without this the two conditions differ (`twice`): the tail `x, x` satisfies REP46 and is in no group.

Neither direction uses the number of fields. The number four comes in only through REP47's witnesses.

## 3. The 20 forced orders

REP47 found 20 orders that every deciding family has: `(g, y)` for each `g`, and `(g, y, a)` where `a` is the one field left. **There are no others.** Each of these is a group by itself. Every other group has at least two orders, a word with and without its field `m` (`spare`). So if any other order is left out of the 168, each group still has an order, and the remaining 167 decide.

Within REP29's 108 orders 80 were forced one by one (REP38). With complete tails there are 20.

## 4. Orders outside of the 168

* **The fields before `y` in another order, or more than once.** Such an order says the same as the one of the 168 with the same fields before `y` (`same_canon`, from REP29). `decides_iff_any` gives the criterion and the bound of 57 for families of these too. The step to the 168 is needed: `other_order` decides, and as it stands it has no order of one group.
* **Orders written more than once** change nothing (`repeated`). They count in the length, so the bound holds.
* **Tails with a known field, or with a field twice,** aren't covered by the lower bound. They are harmless in a family that decides already.

## 5. Controls

* **The single field is missing** (`without_single`): without `(g, y, a)` for the one field left no family decides, even all the other 167 orders.
* `other_order` and `twice` are the two places where a hypothesis is needed, each with an example computed by the kernel.

## 6. What is left

* **Five fields.** `meets_iff` holds there. So if every group has a witness there, 226 is the least number. That is REP54's question. If some group has none, a smaller family may do.
* **Not covered:** clients that choose the next field by what they have seen, results of other types than a bit, and clients that run the piece at each use.
* **Trust.** As in REP29, REP38, REP46 and REP47: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The module builds in about 40 seconds.

```text
lake build Cleap.Tests.REP58Join
```

**Shared files changed:** none. The module is registered as an example by a file of its own. No declaration is generated. No production, CI, command or policy change.
