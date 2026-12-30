# Report: step REP183 (complete the four tight faces)

30 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1508.md](../TASK-LEAN-AFTER-1508.md), REP183 (PR 1570) · Base `001d878051e87f7514eb0b44309bd2989dde4260`, with step REP181 (PR 1572) · Lean 4.36.0 · Modules `Cleap/Tests/REP183Weights.lean`, `Cleap/Tests/REP183Faces.lean` · Trace [REP183](../trace/REP183.md)

## 1. Answer

**Four tight faces can't be completed to 1,961 tails. They need 1,969** (`four_faces`). This holds for all tails for seven fields that meet the condition, whatever the names of the fields and whatever else is known of them. So the case of four different masks is closed for all eight lists of sizes at once, not only for 6667 (`different`): there the spare words are what is left of four global words.

It also says more about the other cases. Fewer than 1,969 tails have three tight faces at most (`three_faces`). So in a table with 1,961 tails at least four presences vary, unless some field is in no spare word (`four_vary`). Step REP169 had three.

Step REP175A's case `broken` is therefore left for repeated masks only, once step REP180 has proved that masks and marks exist. That is the subject of steps REP182 and REP184. The other two cases aren't touched. The bounds stay at 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
theorem four_faces (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (P : Passes ws (wanted xs) xs) (hn : ∀ w ∈ ws, w.Nodup)
    (hd : ms.Nodup) (h₄ : ms.length = 4) (h : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) : 1969 ≤ ws.length
theorem different (W : More 4 ws xs) (M : Masks (spare ws xs) xs ms) (hd : ms.Nodup) (K : ∀ q, ∃ rs, Marks (spare ws xs) xs ms q rs) :
    ∃ rs, Glues (spare ws xs) xs rs
```

## 3. The proof

* **What is fixed.** By step REP94, tails with four tight faces contain one of two arrangements of 973 tails, `early` or `late`.
* **What is left.** A demand is a field `m` and a tail `u` without it; some tail has to be `u` once `m` is taken out. The 973 tails leave 6,888 of the 13,699 demands. A linear program says that they need 995.054 more tails. Then 973 + 995.054 is more than 1,968.
* **The certificate.** Each demand gets a weight, a whole number under 65,536. No tail outside of the 973 carries more than 65,535, and all weights are 65,208,376, which is 995.016 times as much. Step REP176's `walk` checks this over all 13,700 tails in the kernel (`done`).
* **The late arrangement** is the early one read backwards with the fields in the other order (step REP94's `mirror`), and reading backwards keeps all demands served (`Good.flip`). So one certificate is enough.

The plan of the brief, to fix the orders on the other three faces with step REP128, isn't needed. No surplus order was looked at.

## 4. Cost

| Item | Value |
| --- | --- |
| The linear program and the whole numbers | 16 s |
| `REP183Weights` | 39 s, 6.2 GB, 67 KB of source |
| `REP183Faces` | 25 s, most of it for the controls |

## 5. Controls

* `wrong_weight`: with four more on one demand of the tail `01234` the walk refuses.
* `wrong_tail`: a tail that isn't in the arrangement is refused as a fixed one.
* The number 1,969 is what this method gives at most: the program's value with the 973 tails is 1,968.054. Whether 1,969 is reached isn't known.

## 6. Commands

```
lake build --wfail Cleap.Tests.REP183Faces
python3 scripts/rep183/faces.py show EARLY        # EARLY: the 973 tails, see the script
```

## 7. First unmet obligation

`Masks` and `Marks` for an actual table are premises here. Step REP180 proves them. Then step REP182's repeated masks are all that is left of `broken`.
