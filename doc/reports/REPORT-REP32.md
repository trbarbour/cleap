# Report: step REP32 (can three tests be dropped?)

25 December 2026 · Claude for Timothy Barbour · Brief [REP32](../TASK-LEAN-AFTER-625.md) · Base `c353322b` · Lean 4.36.0 · New modules `Cleap/Bridge/REP32Cost.lean`, `REP32Inside.lean`, `REP32Fields.lean` · Tests `Cleap/Tests/REP32Three.lean` · Trace [REP32](../trace/REP32.md)

## 1. Answer

**Yes.** The argument of [REPORT-REP29 §4](REPORT-REP29.md) holds, and is now proved in Lean. The setting is REP29's: a closed program gives three bits `(x₁, (x₂, x₃))`, two pieces with these fields free give a bit `y`, and a client shares both. An *order* is a client that asks for some of the four bits, one after another.

* **The three open orders follow from the other 23** (`open_follow`): `(y, x₁)`, `(y, x₂)` and `(y, x₃)`.
* **So 23 orders decide every client** (`three_iff`).
* **These 23 are the least family** (`least`): a part of the 26 orders decides every client exactly if it has all 23. This joins the theorem with REP29's 23 pairs of pieces.

```text
three_iff : (∀ o ∈ needed_orders, e and e' agree in the order o, in the environment d)
  ↔ ∀ t, Agree (let p := d; let y := e; t) (let p := d; let y := e'; t)
```

**The proof doesn't use that there are three fields.** `fewer_iff` holds for bits in any nesting. An order with exactly one field after `y` needs no test if three or more fields don't come before `y`. For four fields 92 orders remain of 108. That each of the 92 is needed is not shown.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

**No counterexample exists**, so an independent search for one (REP33) can only confirm this or point to an error in the statement.

## 2. The proof

Two pieces `e` and `e'` start from one state of the environment. A map says what has been decided.

1. **Side by side** (`follow`). While both wait for the same choice of the environment, or both for a choice of their own, the environment stays in one state in both.
2. **They part.** Now one of them, say `e`, waits for a choice of the environment and `e'` for another choice. A piece gets at its environment only by asking for fields. So `e` is inside a field `m`, and `m` is known at the end of each of its runs from here (`piece_inside`).
3. **The restriction** (`pace_fix`). The order `(m, y)` agrees from the start. It still agrees from the two maps at which the pieces part.
4. **The average** (`parted`). Count the choices from this point on, over all lists of alternatives.

   | | in `e` | in `e'` |
   | --- | --- | --- |
   | `y` | A | A, since `y` agrees |
   | `m`, then `y` | A, since `m` adds nothing after `y` | A, since `(m, y)` agrees |

   So `m` adds nothing on average after `y` in `e'` either. No list has the weight zero, so it adds nothing on any run: **`m` is known after `y` in both programs.**
5. **The test** (`one_left`). After `y`, either the environment is in one state in both, and `(y, a)` agrees; or some field `m` is known in both. If `m` isn't `a`, the order `(y, m, a)` says what `(y, a)` does. If `m` is `a`, asking for it makes no choice, and `(y, a, b)` says that the values agree.

### The step that the review doubted

The [review](../REVIEW-LEAN-AFTER-625.md) asks whether agreement on whole runs may be restricted to the runs through one point, since `m` may ask early for a choice that `y` made on the way there. **It may, if one restricts to decisions and not to a beginning of the list.** `pace_fix` fixes one decision, the next one of `y`. There are three cases.

* `m` doesn't ask for it. Then `y` asks for it right after `m`, in both programs.
* `m` asks for it. Then it is a choice of the environment, and so the same choice in both programs. `m` runs alike in both, since the environment is in one state. So the choice has one position in both runs.
* It is a choice of the pieces' own, one in each. `m` never asks for these, so the first case applies.

In each case the same position of the list is fixed in both programs, and the runs that remain still go together. Before the pieces part, each decision on the way is of this kind.

### Weights

`cost o n D` is the number of choices that a reading `o` makes from the map `D`, summed over all `2 ^ n` lists of `n` alternatives. The number of lists is the common denominator, so no fractions are needed, and branches may have any depth up to `n`. `cost_first` says that a choice without which `o` can't end may be made first. `cost_again` follows: **from every map, the same demands in two orders cost the same on average.**

## 3. Controls

* **Two fields** (`two_fields_need`). REP27's pieces for `(y, x₁)` agree in the other seven orders and differ in this one. Step 5 fails there: when `x₁` is known in both, no order with a further field compares its values. With a third field that is always `true`, the same pieces differ in `(y, x₁)` and in five of the 23.
* **Unequal depths.** The first field makes one choice, and a second one if that gives `true`. The piece tosses and then asks for the field. For the list `true, false, false` the order `(x₁, y)` takes three alternatives and `(y, x₁)` takes two. Over all eight lists both take 20.
* **A prefix read in another order.** Once the toss of that piece has given `true`, both orders cost 1.5 more on average. On the lists that begin with `true` they don't: `(x₁, y)` takes three alternatives on each of the four, and `(y, x₁)` takes two on two of them. In `(x₁, y)` the first alternative is the field's. So cancelling a common beginning of the list would be wrong.

## 4. Recommendation

* **Keep the 26-order decision procedure** `everywhere`, as the brief says. It is exact, and three orders more cost little: they are read together with the others.
* A hand-written proof that two pieces agree may use `three_iff`, with 23 orders.
* `cost_again` and `cost_le` don't mention fields. They fit any demands of a lifted value.

## 5. What is left

* **Which orders are needed for four fields or more.**
* **Results of other types than a bit**, and clients that run the piece at each use.
* **Trust.** As in REP29: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6). Recursion, unknowns, failure and a demand for a constructor alone are outside of the language.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The four new modules build in about four seconds together.

```text
lake build Cleap.Tests.REP32Three
```

**Shared files changed, all by additions:** `Audit/Library.lean` (three modules), one import in `CleapTests.lean` and one in `Cleap/Bridge/E9Tests.lean`, and the generated lists. No declaration is generated, so there are no pins. No production, CI, command or policy change.
