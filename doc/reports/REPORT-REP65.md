# Report: step REP65 (a normal form that follows every renaming)

26 December 2026 · Claude for Timothy Barbour · Brief REP65 in `doc/TASK-LEAN-AFTER-811.md` (PR 867) · Base `01be3ec8` (#863), which contains REP57 (PR 817) · Lean 4.36.0 · New modules `Cleap/Bridge/REP65Classes.lean`, `REP65Rename.lean` · Tests `Cleap/Tests/REP65Forms.lean` · Trace [REP65](../trace/REP65.md)

## 1. Answer

**Yes: if a free class is held as a set, the normal form follows every renaming** (`form_ren`). Renaming the constraints and renaming the form give the same result, and nothing is chosen again. [REP57](REPORT-REP57.md) proved that no form with place names can do that.

**It is still a normal form.** Two lists of constraints have equal forms exactly if they have the same solutions, contradictions included (`form_iff`). A list has no form exactly if nothing satisfies it (`form_none_iff`).

**An order is needed at one step only**: when the form is written as an ordered pattern (`toPat_rename`). There the names must be chosen again, unless the first place of each class stays the first (`toPat_commutes_iff`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The form

For each unknown the form says what is known. A bit is given, or it is free, and then the form has a test: which places belong to its class? An unknown `none | two _ _` is open, `none`, or `two` with this knowledge for each bit.

* No place stands for the class, and no order of the places is in the form. `form` reads the test off REP48's pattern without looking for a first place. Whichever name the pattern has, the test is the same (`ofPat_tidy`).
* An inactive field has no slot at all, by the type of a cell. So no convention is needed for it.
* Membership is a function to `Bool`, so it can be run.

**What a client observes** are three questions: the shape of an unknown, the forced bit of a place, and whether a place is in the class of another one. **Two forms with the same answers are equal** (`eq_of_agree`). There are finitely many questions, so `same` tests equality (`same_iff`).

## 3. To the ordered form and back

| Map | What it does | Law |
| --- | --- | --- |
| `ofPat` | a name becomes the test for the places that have it | `toPat_ofPat`: `toPat` undoes it, for solved patterns with least names |
| `toPat` | a class gets the name of its first place | `ofPat_toPat`: `ofPat` undoes it, for valid forms |

Both run. The form of a list and its REP57 normal form determine each other (`form_normal`, `normal_form`).

`Valid` says that each place is in its class, and that all places of a class have that class. Every form of a pattern is valid (`ofPat_valid`), and a renaming keeps it so (`rename_valid`). **A valid form is determined by its solutions** (`valid_unique`).

## 4. Renamings

A renaming is REP57's: unknowns move to unknowns of the same kind, and the two bits of an unknown may change places.

* A place is in the renamed class if its origin was in the class. So `rename` needs the inverse of the renaming (`inv`).
* The laws hold as equations: identity, composition, and the inverse on either side (`rename_ident`, `rename_comp`, `rename_inv`, `inv_rename`).
* The three questions follow the renaming (`shape_rename`, `forced_rename`, `joined_rename`), and so do the solutions (`holds_rename`).

## 5. The examples

The unknowns are a bit `b`, `t : none | two _ _`, a bit `c`, and `u` like `t`.

| Case | Result | Test |
| --- | --- | --- |
| `u.2 = c`, `c = t.2`, in two orders | the class `t.2, c, u.2` at each of its places, one form | `late_view`, `late_same` |
| `b = t.1`, `t.1 = true`, `u` is `none` | `b` and `t.1` have `true`, the bits of `u` say nothing | `forced_view` |
| nothing known against `none` | no places in either, different shapes | `open_none` |
| contradictions | no form | `contradictions` |
| **two equal bits change places** | the form stays, and REP57's renamed pattern is wrong | `swap` |
| `b` and `c`, `t` and `u`, and the bits of `t` change places | equal by evaluation too; undone by the inverse | `mix_form'`, `mix_back`, `mix_twice` |

**A finite check beside the proofs.** For one unknown there are 111 lists of at most two constraints. They have 13 tables of solutions and 13 forms. The exchange of the two bits commutes with the form for all 111, and with REP57's normal form for 93 (`all_small`). The kernel evaluates this without the theorems.

## 6. Broken controls

| Broken | What happens | Test |
| --- | --- | --- |
| Write a class as the ordered list of its places | no place is chosen, but after a renaming the list needs sorting again | `listed_fails` |
| Keep the names after a renaming | another pattern than the right one | `mix_pattern` |
| Ask for the image of a place instead of its origin | with three bits in a cycle the class `y, z` comes out as `x, z` | `wrong_way` |
| A form that isn't valid | it has the solutions of another form and differs from it | `oneway_same`, `oneway_invalid` |

## 7. Where it stops

* **The first obstruction is at any printed or stored form.** Text and lists have an order, so they need sorting after each renaming. This step has no such encoding beyond `toPat`.
* **Equality of functions.** `eq_of_agree` uses function extensionality, which Lean derives from `Quot.sound`. A client that wants less can use `Agree`.
* **Cost.** A membership question may look at the pattern again, renamings pile up inside the test, and `same` asks about each pair of places. Going to the ordered pattern once removes the pile. Nothing was timed.
* **REP48's limits stay:** no equalities between two whole unknowns of the larger type, and one level of bits.
* **No runtime path** appears here.
* **Trusted:** Lean's kernel, and REP48's `sat` as the meaning of a constraint.

## 8. Recommendation

Use the form of classes for statements about renaming, and REP57's ordered pattern for storage and display. `toPat_rename` joins the two. I propose no change to the library.

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,569 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP65Forms
```

**Shared files changed:** none. The three modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
