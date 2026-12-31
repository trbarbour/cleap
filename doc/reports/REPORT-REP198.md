# Report: step REP198 (a lower bound from three tight faces)

31 December 2026 · Claude for Timothy Barbour · Brief: `doc/TASK-LEAN-AFTER-1570.md`, REP198 (PR 1635) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Lean 4.36.0 · Modules `Cleap/Tests/REP198Weights.lean`, `Cleap/Tests/REP198Three.lean` · Trace [REP198](../trace/REP198.md)

## 1. Answer

**Three tight faces don't give a uniform improvement.** The weakest of the 85 arrangements gives 1,957 tails, which every list for seven fields has anyway. So nothing follows for all of them from this argument, and the bounds stay at 6,400 to 6,427 orders.

**Some arrangements need many more.** 39 of the 85 need more than 1,961 tails: 19 of the 59 whose pairs of fields are in one order, and 20 of the 26 with a cycle. The strongest one in one order needs 1,966, and **this is proved in Lean** (`kind_least`), whatever the names of the fields. So no table with 1,961 tails has these three faces (`no_table`). The strongest one with a cycle needs 1,970, which is more than four tight faces need (1,969, step REP183). The other 38 are computed in whole numbers by the script, not by the kernel.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
def kind : Kind := [(2, 5), (3, 0), (4, 3)]           -- the missing fields, with the numbers of their tables (step REP74)
theorem kind_least (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (P : Passes ws (wanted xs) xs) (hn : ∀ w ∈ ws, w.Nodup)
    (inj : ∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) (tails : ∀ b ∈ kind, ∀ w ∈ face b.1 b.2, w.map g ∈ ws) : 1966 ≤ ws.length
theorem no_table (W : More 4 ws xs) (inj : …) : ¬ ∀ b ∈ kind, ∀ w ∈ face b.1 b.2, w.map g ∈ ws
```

No premise says that the list has nothing else without these fields, or that the pairs of the list are in one order.

## 3. The bounds

Step REP120 counts the arrangements up to names and direction, and its program lists them. A bound is a whole number of tails for a list that has the 799 tails of the three faces.

| At least | In one order | With a cycle |
| --- | --- | --- |
| 1,957 | 3 | 0 |
| 1,958 | 14 | 0 |
| 1,959 | 7 | 1 |
| 1,960 | 8 | 3 |
| 1,961 | 8 | 2 |
| 1,962 | 8 | 4 |
| 1,963 | 6 | 0 |
| 1,964 | 1 | 0 |
| 1,965 | 2 | 3 |
| 1,966 | 2 | 2 |
| 1,967 | 0 | 6 |
| 1,968 | 0 | 3 |
| 1,969 | 0 | 1 |
| 1,970 | 0 | 1 |
| All | 59 | 26 |

Those in one order that need more than 1,961 tails. `2:5` says that the field 2 is missing and its face has the table 5 of step REP74. The other direction of each is not listed.

| Faces | Sum of the weights | At least |
| --- | --- | --- |
| 2:5, 3:0, 4:3 | 1,965.903 | 1,966 |
| 2:5, 3:3, 4:0 | 1,965.477 | 1,966 |
| 2:3, 3:5, 4:0 | 1,964.424 | 1,965 |
| 2:3, 3:0, 4:5 | 1,964.224 | 1,965 |
| 2:4, 3:0, 4:3 | 1,963.515 | 1,964 |
| 2:3, 3:0, 4:4 | 1,962.761 | 1,963 |
| 2:4, 3:5, 4:0 | 1,962.759 | 1,963 |
| 2:5, 3:4, 4:0 | 1,962.689 | 1,963 |
| 2:4, 3:3, 4:0 | 1,962.396 | 1,963 |
| 2:0, 3:3, 4:0 | 1,962.384 | 1,963 |
| 2:3, 3:0, 4:3 | 1,962.228 | 1,963 |
| 2:5, 3:5, 4:0 | 1,961.607 | 1,962 |
| 2:4, 3:0, 4:4 | 1,961.506 | 1,962 |
| 2:3, 3:4, 4:0 | 1,961.500 | 1,962 |
| 2:5, 3:4, 4:3 | 1,961.458 | 1,962 |
| 2:3, 3:5, 4:3 | 1,961.261 | 1,962 |
| 2:5, 3:3, 4:3 | 1,961.210 | 1,962 |
| 2:5, 3:3, 4:4 | 1,961.119 | 1,962 |
| 2:0, 3:4, 4:0 | 1,961.013 | 1,962 |

The three weakest have the same table in all faces, without the last three fields: `4:1, 5:1, 6:1`, `4:4, 5:4, 6:4` and `4:5, 5:5, 6:5`. The whole list comes from `bounds.py all`.

## 4. The proof

* **What is fixed.** The 799 tails serve 5,593 of the 13,699 demands. The other 8,106 are left, for each arrangement.
* **Which tails matter.** The linear program has only the 8,742 tails with all three missing fields. A tail without one of them asks for at most one demand that is still open, since the face without this field serves the others. So it carries no more than one weight.
* **The certificate.** Each open demand gets a whole number under 65,536. No tail carries more than 65,535, and all weights are 76,470,057, which is 1,166.858 times as much. With the 799 tails that is more than 1,965. Step REP184's parts of the walk check this over all 13,700 tails.
* **Any fields.** The names get numbers (`numbers`), and then step REP183's `good_map` applies.

## 5. The plan, and what came of it

The plan was written after a first look at 10 of the 85 arrangements, with bounds from 1,957.6 to 1,969.2, and before the others and any proof.

| Planned | Result |
| --- | --- |
| Baseline 1,961 tails, and 1,969 for four tight faces | kept |
| A bound for each of the 85; a program that doesn't end is reported as open | all 85 ended |
| No other tail lacks one of the three fields | not needed: the bounds hold with any other tails |
| In Lean one arrangement above 1,961 or more, for any fields | 1,966, any fields |
| At most 20 seconds in the kernel for each theorem | under 6 s for each part of the walk |
| Weights of one arrangement stored at most | one, 67 KB with its proofs |
| Controls: a weight too large, a tail that isn't there, a compatible arrangement | section 7 |

## 6. Cost

| Item | Value |
| --- | --- |
| `bounds.py all`, 85 linear programs with 3 workers | about 12 min |
| `bounds.py lean` | 40 s |
| `REP198Weights` | 32 s, 2.4 GB |
| `REP198Three` | 8 s |

## 7. Controls

* **`possible`: the arrangement is compatible.** There are tails that serve all demands and have these three tight faces: the 799 and all that have the three fields. So the premises of the theorem can be met, and the bound isn't one for something impossible.
* `wrong_weight`: with two more on one demand of the tail `01234`, which carries 65,534, the walk refuses.
* `wrong_tail`: a tail that isn't in the arrangement is refused as a fixed one.
* `other_kind`: the same weights are refused for another compatible arrangement, `2:0, 3:0, 4:0`, whose bound is only 1,958.
* The bounds are what this method gives at most, up to rounding. Whether a list with so few tails exists isn't known for any of them, and a small bound is no sign that one does.

## 8. Commands

```
lake build --wfail Cleap.Tests.REP198Three
python3 scripts/rep198/bounds.py lean         # writes REP198Weights.lean; needs highspy
python3 scripts/rep198/bounds.py all 4        # the 85 bounds
```

## 9. First unmet obligation

46 arrangements don't pass 1,961, 40 of them in one order. For a uniform bound these need more than the three faces, such as what is known of the absent lists. The other 38 above 1,961 have no kernel proof. `bounds.py` can write the weights of one by a change of its line `KIND`, if a later step needs it; those with a cycle also need a form for faces in other orders.
