# Report: step REP188 (search the second large region)

30 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1508.md](../TASK-LEAN-AFTER-1508.md), REP188 (PR 1570) · Base `001d878051e87f7514eb0b44309bd2989dde4260`, with step REP187 (PR 1587) · Lean 4.36.0 · Modules `Cleap/Tests/REP188Shared.lean`, `REP188Weights.lean`, `REP188First.lean`, `REP188Rest.lean`, `REP188Region.lean` · Trace [REP188](../trace/REP188.md)

## 1. Answer

Step REP142's list has 1,988 tails. In the second region of step REP163, 605 of them stay and 1,383 may be exchanged.

* **Proved in Lean: the region needs 1,366 tails** (`region_bound`: 1,971 for the whole list). Step REP163's program had said 1,365, without a proof in Lean.
* **By the program: it needs 1,368.** All 120 cases of its tree were solved twice, with whole numbers. Nothing in it relies on the unproved 1,059 of the first region.
* **No shorter list was found.** Four searches with 1,085 steps moved 61 times to other completions with 1,383 tails, and never to fewer.
* **Not settled.** The gap from 1,368 to 1,383 is still 15. This says nothing about lists that change some of the 605 tails. The bounds stay at 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
theorem region_bound {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) : 1971 ≤ ws.length
theorem shorter (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) (short : ws.length < 1988) :
    1971 ≤ ws.length ∧ (∃ w ∈ Stay.stay, w ∉ ws) ∧ 14 ≤ (gone (plain tails) (plain ws)).length
theorem shared_least (walked : pass usual 7 [] (start N fields) (masks frozen noise named) = all + 1) … : n + 1 ≤ ws.length
```

## 3. The proof

Four tails are there or not, one after the other. That makes five cases, and each has its own weights:

| Case | There | Missing | Tails for the region |
| --- | --- | --- | ---: |
| 0 | | `543` | 1,368.158 |
| 1 | `543` | `53126` | 1,367.180 |
| 2 | `543`, `53126` | `327654` | 1,365.819 |
| 3 | `543`, `53126`, `327654` | `427653` | 1,366.220 |
| 4 | all four | | 1,365.084 |

Tails are written with the fields 1 to 7 here, and with 0 to 6 in Lean. One walk checks all five cases, with a lane for each (step REP187). `shared_least` is step REP187's `lane_least` for any region, so the first region or the third could use it too.

## 4. The program

`scripts/rep188/second.py` takes nothing from the scripts of steps REP163 and REP176: tails, demands, the region and the programs are written again. The plan was committed before its first run.

| Step | Result |
| --- | --- |
| `region` | 1,383 tails, 605 stay, 9,464 open demands, all 56 protected tails in the region, bound 1,364.443, so 1,365: as before |
| the same, CONDITIONAL on the unproved 1,059 | one of 422 tails has to be missing: 1,364.443 again. So this gives no pruning, and nothing else uses it |
| `branch`, 18 minutes | one protected tail missing, those before it there: 1,365.887, so **1,366**. Two of the 56 cases have 1,383 and eleven have more, so nothing shorter is there |
| `deep`, its full hour | 1,367.573, so **1,368**: 184 cases, 120 of them not split, 107 open. It ended by its time |
| `check` | all 120 were solved again and have 1,368 or more; the cases cover everything |
| `walk`, four runs of 15 minutes | 1,085 steps, 3 of them unfinished, 61 moves to other completions with 1,383 tails, none shorter |

In `branch` the last cases have 1,384 to 1,385: with the other protected tails there, leaving out one costs one or two tails.

The bound grew by 1.7 in an hour, by 0.9 in the first ten minutes and by 0.8 in the other fifty. A program of this region takes about 37 s beside three others, three splits are tried for each case, and the first region needed 1,060 cases for a gap of five. I don't expect this method to close a gap of 15.

## 5. Cost in Lean

| Item | Value |
| --- | --- |
| `REP188Weights` | 2 s, 338 KB of source |
| `REP188First`, `REP188Rest` | 73 s and 55 s, 4.8 GB, seven proofs of about 20 s or less |
| `REP188Region` | 23 s |

## 6. Controls

* `wrong_weight`: with 3 more on one weight of the second case, the tail `0123` has 65,536 instead of 65,535 at most, and the walk refuses.
* `left_out`: step REP142's list has all four tails, so it is in the last case only. Without that case the join fails.
* The script checks each list against all demands, and that the tree of cases covers everything.

## 7. Commands

```
lake build --wfail Cleap.Tests.REP188Region
python3 scripts/rep188/second.py region LIST OTHER FIRST
python3 scripts/rep188/second.py lean LIST OTHER 1366 543 53126 327654 427653
```

The other commands are at the top of the script. The lists come from steps REP142 and REP153.

## 8. First unmet obligation

A bound of 1,383 for the region, or a completion with 1,382 tails. Odd sets of demands added only 0.08 in the first region (step REP176), so stronger conditions of another kind are needed, or the symmetry of the tails.
