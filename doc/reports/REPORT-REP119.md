# Report: step REP119 (where two extra lists can share fields)

27 December 2026 · Claude for Timothy Barbour · Brief [REP119](../TASK-LEAN-AFTER-1147.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` (#1199) · Lean 4.36.0 · Module `Cleap/Bridge/REP119Cut.lean` · Tests `Cleap/Tests/REP119Places.lean` · Script `scripts/rep119/places.py` · Trace [REP119](../trace/REP119.md)

## 1. Answer

**The filter is settled: it leaves 620 of 1,470 placements, and the tests with five fields exclude none.** List the seven fields in the order of their pairs. The tables of the tight parts fit together if and only if all common fields of the two extra lists are in one of these runs (`fits_iff`):

* the first three places,
* the second to the fifth,
* the third to the sixth,
* the last three.

Nothing else counts: not the lengths of the two lists, and not the places of their other fields.

| Fields of `p` | Of `q` | Common | Placements | Left |
| --- | --- | --- | --- | --- |
| 4 | 4 | 1 | 70 | 70 |
| 4 | 4 | 2 | 315 | 195 |
| 4 | 4 | 3 | 210 | 54 |
| 5 | 4 | 2 | 210 | 130 |
| 5 | 4 | 3 | 420 | 108 |
| 5 | 5 | 3 | 105 | 27 |
| 6 | 4 | 3 | 140 | 36 |

These numbers are in Lean too (`placed`). If `p` and `q` have one length, only one of the two orders counts. By common fields alone, 7 of 7 sets are left with one, 13 of 21 with two and 9 of 35 with three (`left`).

**So no size is excluded.** With one common field the filter does nothing. The review hoped for more from the nine five-field tests of the size 4, 4, 1. They can all be met at once.

This is a necessary condition only. That the parts fit doesn't give a table, and it doesn't change the bounds, 6,398 and 6,433.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. What is assumed

* **`Cut`**: the tails over a part of the fields are a tight table, unless the part has all of `p` or all of `q`. The brief allows this as a hypothesis. That a table with two extra lists has it is REP118's subject.
* **The order**: each pair of fields runs forwards.

Nothing is assumed about sizes, about absence, or about other exclusions. No module of REP117 or REP118 is imported.

`Cut` speaks of every part. `cut_of` proves that the greatest ones are enough: those without one common field, and those without one field of `p` and one other field of `q`.

## 3. Why eight pairs of places are impossible

Two faces are the tails without one common field each. A demand that has neither of these fields must have the same tail in both. For seven of the pairs one demand is enough. No matter which of the six normal tables the faces are, its tails differ (`parted_ok`, fields named by place from 0):

| Common places | Known field | Other fields | Tail without the first | Tail without the second |
| --- | --- | --- | --- | --- |
| 0, 3 | 1 | 2456 | 12456 | 21456 |
| 0, 4 | 1 | 2356 | 12356 | 21356 |
| 0, 5 | 1 | 3246 | 32461 or 32146 | 31246 |
| 0, 6 | 1 | 2453 | 12453 | 2453 or 24531 |
| 1, 6 | 0 | 2453 | 02453 | 2453, 24530 or 20453 |
| 2, 6 | 0 | 1345 | 13450 or 10345 | 01345 |
| 3, 6 | 0 | 1245 | 12450 or 10245 | 01245 |

The pair 1, 5 needs two demands. That REP62's six tables are all there are is proved in REP94 (`complete`). `in_run` gives the result for any seven fields with a given order.

## 4. Why all others fit

For each run there is one set of tails (`pieces`), two with 934 tails and two with 1,035. In it the face without each field of the run is tight, **and so are all 21 parts with five fields** (`fits_run`). So whatever `p` and `q` are, no part with five fields can object. The kernel compares each of the 32 pieces with its table.

The runs with four places are the two kinds of REP94. With REP112 there are at most three common fields.

## 5. The count without Lean

`scripts/rep119/places.py` tries every choice of a normal table for every greatest part, and asks only that two parts have the same tails over the fields that both have. The tables come from the search of REP74: 6 with six fields and 21 with five. The names are the places, so nothing is renamed after that.

| Size | Six-field choices that agree | Of them with five-field choices | All choices |
| --- | --- | --- | --- |
| 4, 4, 1 | 420 | 420 | 15,118,352,144 |
| 4, 4, 2 | 1,920 | 1,766 | 6,939,100 |
| 4, 4, 3 | 660 | 604 | 5,970 |
| 5, 4, 2 | 1,280 | 1,128 | 123,378,778 |
| 5, 4, 3 | 1,320 | 1,096 | 71,710 |
| 5, 5, 3 | 330 | 234 | 530,148 |
| 6, 4, 3 | 440 | 328 | 100,798 |

The placements that are left are the same as in Lean. The five-field parts do exclude some choices of six-field tables, though no placement. These choices are counted by the program only.

**The filter loses nothing with four fields.** A search that knows nothing of parts finds every table for four fields whose surplus is two absent lists of three or four fields: 5,976 with the empty tail. 196 of them are in normal order, and each passes. For each placement there is a table.

## 6. Controls

* **A longer run** (`no_longer`): each further field makes a bad pair.
* **Both demands are needed** for the places 1 and 5 (`needs_both`).
* **A good pair stays** (`good_stays`): none of the demands used refuses the places 0 and 1.
* **A wrong table** (`wrong_table`) **and a missing tail** (`missing_tail`) are found by the check of the pieces.

## 7. What is left

The first obligation that isn't met is a table, or its exclusion, for any of the seven sizes. This filter can't give more, since it is an equivalence. What could still exclude something is outside the tight parts: the demands on tails that have all of `p` or `q`. REP112 did that by weights for four common fields. With three, only 9 sets of places have to be looked at now. With one, all 7 remain, so the size 4, 4, 1 gets no help from here.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP119Places       # about one minute, 4.6 GB
python3 scripts/rep119/places.py          # about five minutes, needs numpy
python3 scripts/rep119/places.py --small  # seconds
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated. No production, CI, command or policy change.
