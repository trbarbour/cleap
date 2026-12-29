# Report: step REP162 (common arrangements and the join to 6,400)

29 December 2026 · Claude for Timothy Barbour · Brief REP162 in `doc/TASK-LEAN-AFTER-1379.md` (PR 1440) · Base `5b5eaf5445c25f97a5a68997c05fb7dcab1bb72f` (step REP158, PR 1445, on `main` with #1437) · Lean 4.36.0 · New module `Cleap/Tests/REP162Join.lean` · Trace [REP162](../trace/REP162.md)

## 1. Answer

**With two exclusions on six fields, seven fields need at least 6,400 orders** (`next_bound`). The exclusions are premises here, so **the proved bounds are still 6,399 and 6,427**.

| Premise | Extra lists, besides the empty one | Arrangements | Owner |
| --- | --- | ---: | --- |
| `REP158.Excluded` | `0 1 2` and `2 1 0`, both absent | 1 | step REP160 |
| `REP159.Excluded` | `0 1 2 3 4`, absent | 106 | step REP161 |

Both are stated with predicates that `main` already has (`With₀` of step REP141, `Exact` of step REP149), so no step has to import another one that is still open. The owner of steps REP160 and REP161 agreed to these statements before the work began.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The parts

* The three compatible arrangements for the common fields are `arranged` of step REP158: twelve joint arrangements. **`one_middle`** adds that in each of them exactly one of three fields is in the middle, for all 34 sets of three fields other than `0 1 2`.
* `none_left`: step REP158 closes the shape with the same three fields, and step REP159 the one with five fields each.
* `no_kind`: with step REP151B's `kinds`, no table for seven fields has three extra lists of any kind of step REP140. `next_bound` is then step REP151B's.

## 3. Controls

* `shapes`: both shapes meet step REP151B's definition, and no pair of lists has both. So neither premise makes the other one superfluous here.
* `real_kept`: the arrangement of an ordinary table for six fields is not among the 107.

## 4. What is left

When steps REP160 and REP161 are in `main`, one short step applies `next_bound` to them. The two sides write the words of an arrangement with their own definitions, and a finite check compares these. Only then is the lower bound 6,400.
