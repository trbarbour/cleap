# Report: step REP57 (a normal form for equal bits that a client can compare)

26 December 2026 · Claude for Timothy Barbour · Brief REP57 in `doc/TASK-LEAN-AFTER-754.md` (PR 811) · Base `ebae4568`, which contains REP48 (PR 764) · Lean 4.36.0 · New modules `Cleap/Bridge/REP57Normal.lean`, `REP57Rename.lean` · Tests `Cleap/Tests/REP57Forms.lean` · Trace [REP57](../trace/REP57.md)

## 1. Answer

**Proved: two lists of constraints have the same normal form exactly if they have the same solutions** (`normal_iff`). Two lists that something satisfies are the case that the brief asks about (`normal_some_iff`). A list has no normal form exactly if nothing satisfies it (`normal_none_iff`), so the statement holds for contradictions too.

**Renaming: the brief's suspicion is right, and it can't be avoided.**

* If the unknowns are renamed, the normal form follows once the names are chosen again (`normal_ren`).
* Without choosing again, it follows for every list exactly if the renaming keeps the order of the places (`commutes_all_iff`).
* **No other choice of the names does better** (`no_equivariant`). Take any function that depends on the solutions alone and gives a solved pattern for them. Some renaming breaks it. The example has one unknown with two equal bits, which change places: the solutions stay the same, but the name has to move.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The normal form

REP48 turns constraints on the unknowns of REP37 into one pattern. Each free class of equal bits is named by one of its places, and which one depends on the order of the constraints. Here the order of the places is fixed: by unknown, and the first bit of an unknown before the second (`Pos.idx`, `places`). Then

* `tidy` replaces each name by the first place that has it, and `normal cs` is the tidied pattern of `cs`;
* `names`, `members` and `opens` read off the free classes, the places of a class and the open unknowns, each in order. The list of a class begins with its name (`members_head`);
* the number of solutions is `2 ^ names * 5 ^ open unknowns` (`count_names`).

Only the places that the pattern has are candidates for a name. A bit below `none`, or in an open unknown, is no such place.

**Why it is unique.** The solutions decide the shape of each entry, which places have a literal, and which places have the same term. So a class has the same places in both patterns, and its first place is the same (`solved_unique`).

## 3. Hypotheses

| Hypothesis | Where it is needed |
| --- | --- |
| both lists speak about the same typed unknowns | in the types of all statements |
| the pattern is solved: a name stands at its own place | `loose`: a pattern that isn't solved has least names and the solutions of another one (`loose_same`, `loose_differs`) |
| names are the first places of their classes | `before`: REP48's own patterns differ for the same solutions |
| a constraint on a bit that isn't there doesn't hold | REP48's reading, unchanged |

`normal` establishes the second and third itself, so `normal_iff` has no premise.

## 4. What a client gets

`sameSolutions cs cs'` compares two normal forms and says whether the solutions are the same (`sameSolutions_iff`). The test module imports it and shows that it decides the same as a comparison over the list of all inputs (`client`). Order and repetition of the constraints don't matter (`normal_mem`).

## 5. The examples

The unknowns are a bit `b`, `t : none | two _ _`, a bit `c`, and `u` like `t`.

| Case | Result | Test |
| --- | --- | --- |
| reordered equalities `b = c = t.1 = t.2` | one normal form, two patterns of REP48 | `chain_same`, `before` |
| `u.2 = c`, `c = t.2` | the class is `t.2, c, u.2`, named by `t.2` | `late_read` |
| `t` is `none` | its bits name nothing | `inactive` |
| a literal twice, or through an equality | one normal form | `literals` |
| `t.1 = t.1` | the same as "`t` is `two`" | `reflexive` |
| `b = true` against `b = c` | the same number of solutions, other normal forms | `same_count` |
| contradictions | none | `contradictions` |
| `b` and `c`, `t` and `u`, and the bits of `t` change places | the renamed form of `late` names a place that isn't the first; with new names it is right | `mix_fails`, `mix_names`, `mix_holds` |
| the bit moves behind the other unknown | another name | `later_name` |

**A finite check beside the proofs.** For one unknown there are 111 lists of at most two constraints. They have 13 different tables of solutions and 13 different normal forms, with one contradiction among them. REP48's patterns are 14 (`all_small`). The kernel evaluates this without the theorems. It is an experiment at one small size, and the theorems cover the rest.

## 6. Where it stops

* **The first obstruction is `no_equivariant`.** If a client needs a form that no renaming disturbs, a pattern with places as names can't be it. A form that lists each class as a set of places could be, but it isn't built here.
* **A renaming that keeps the order moves nothing.** It maps the places one to one, so by counting it leaves every place where it was. In practice each proper renaming needs the names chosen again. This remark isn't proved in Lean.
* **REP48's limits stay:** no equalities between two whole unknowns of the larger type, one level of bits, two types.
* **Cost.** `tidy` looks through all places for each name. Nothing was timed.
* **No runtime path** appears in the step, as the brief asks, and nothing here uses REP51.
* **Trusted:** Lean's kernel, and REP48's `sat` as the meaning of a constraint.

## 7. Recommendation

Compare constraints by `normal`, and choose the names again after each renaming. Don't store a normal form under names that can change. I propose no change to the library.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,469 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP57Forms
```

**Shared files changed:** none. The three modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
