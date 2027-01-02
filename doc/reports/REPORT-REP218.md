# Report: step REP218 (complete permutations for class G)

2 January 2027 · Claude for Timothy Barbour · Brief REP218 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `ab819a023895d5cc5451345a831ba019b23b910b` (`main` with #1761), which has [REP150](REPORT-REP150.md), [REP191](REPORT-REP191.md) and [REP194](REPORT-REP194.md) · Lean 4.36.0 · Module `Cleap/Bridge/REP218Whole.lean` · Test `Cleap/Tests/REP218Seven.lean` · Program `scripts/rep218/unions.py` · Trace [REP218](../trace/REP218.md)

## 1. Answer

**None of the 16 proposed unions can be completed.** Class `G` is a pattern of absent lists for seven fields: `0, 1, 2`, two lists with these three fields and two others each, and one with the four others. The plan's note joins six-field tables for it and gets 16 unions, which are everything a table could have below seven fields.

* **The 16 are one union** in other names and read backwards.
* **Two demands refute it.** Nothing else of its 1,342 tails is needed but seven that are there and two that aren't.

| | Status |
| --- | --- |
| The criterion for tails with all fields | proved, for any number of fields |
| Each of the 16 unions meets all its demands with at most five fields | proved, with a kernel evaluation |
| No tails with seven fields complete any of them | proved, with a kernel evaluation |
| There are no other unions for class `G` | **not proved**; two programs agree on it (section 5) |

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The criterion

A table for `n` fields lacks some lists, each with at most `n - 2` fields. Its *proper part* `P` has the tails with fewer than `n` fields.

```lean
theorem complete_iff (hx : xs ≠ []) (hg : Low gone xs) (h : Proper P gone xs) (ha : ∀ f ∈ F, f.length = xs.length) :
    Lacks (P ++ F) gone xs ↔ Covers P F xs
```

* `Proper P gone xs`: each demand with at most `n - 2` fields has its exact number of tails in `P`. A tail with all fields serves no such demand, so this can't be mended later.
* `Covers P F xs`: each word with `n - 1` fields is either itself in `P`, or comes from just one tail of `F`, never both.
* `parts`: each table splits into two such parts.
* `of_faces`: if `P` without any one field is a table for the other fields, it is a proper part. So a union of six-field tables that agree with each other is one.
* `never_two`: `P` alone never has two tails for a demand with `n - 1` fields. So there is no surplus with six fields, for any union, and nothing has to be checked for this.

## 3. The union

`base` has 1,342 tails: 1, 0, 21, 36, 176, 401 and 707 with none to six fields. It lacks `012`, `3465`, `01243` and `01256`. `base_proper`: the kernel checks its demands. `unions_proper` carries this over to the 16 with `Proper.map` and `Proper.mirror`. The eight changes of names keep the pairs `3, 4` and `5, 6` or exchange them, and each is used forwards and backwards. `sizes`: the 16 lack 16 different lists of lists.

## 4. Why nothing completes it

A word with six fields that isn't a tail must come from a tail with seven. By the criterion, two tails with seven fields never give the same word with six, and none gives a word that is a tail.

1. `541602` isn't a tail. Field 3 can go to seven places. Six of them give a word that is a tail, such as `534102`. So `3541602` must be a tail.
2. `341605` isn't a tail either. Field 2 can go to seven places. Five give a word that is a tail, and the last two, `3416025` and `3416052`, give `341602`, which `3541602` gives too. Nothing is left.

`core` states this for any table that lacks the four lists: it can't have the seven tails in `there` without the two in `missing`. So it also serves a later step that knows only these nine. `refutes` checks such certificates, and `refutes_sound` proves them right.

## 5. What is open

**First unmet obligation: that the proper part of each table of class `G` is one of the 16.** `class_g` has this as an explicit premise and concludes that there is no table of class `G`.

`scripts/rep218/unions.py` looks for these proper parts in another way than the plan's note. It joins no six-field tables. It asks a SAT solver about all seven fields at once, for each of the 400 classes of orders that step REP194 leaves. It finds one proper part, and its 16 images are just the note's 16 unions. This is evidence from a program, not a proof. The solver needed 3.87 million conflicts in all, about 9,700 for each class. REP207's certificates had 2.1 million steps. So a direct proof may be within reach, though I haven't tried one, and conflicts aren't steps of our certificates. The other way is to join the exact faces, for which REP219 proves the two sides.

## 6. Controls

| Theorem | What it shows |
| --- | --- |
| `six_completes`, `split` | A table for six fields that lacks `012` and `345`: its 101 tails with six fields complete the others. |
| `one_left_out` | If the six demands of one of these tails are left out of the check, the other 100 tails pass, though they aren't enough. |
| `twice_refused` | A tail chosen twice is refused, by `Covers.distinct`. |
| `each_needed` | Without any one of its nine tails the certificate is refused. |
| `spoiled` | A union without one tail, with a tail twice, or for another absent list, is refused. |

## 7. Costs

| | |
| --- | --- |
| Both modules | 45 s on one core, with 32 s in the kernel |
| Longest theorem | 9 s (`demands₂`) |
| Peak memory | 3.5 GB, mostly the imported modules of REP150 |
| Search program | 2 minutes on three cores |

**Second kernel.** The weekly job's second kernel isn't installed here, so I haven't measured it. Each theorem is under the limit of 20 seconds in Lean's kernel.

## 8. Checks

Full build (4,570 jobs), `lake test` (125,010 declarations), coverage, inventory and the check scripts pass on the base.

```
lake build Cleap.Tests.REP218Seven
python3 scripts/rep218/unions.py        # needs python-sat; parts: 0 3, 1 3, 2 3
```

No command, setting, guide or CI file changed.
