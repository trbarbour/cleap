# Report: step REP189 (can a balanced tree be held?)

30 December 2026 · Claude for Timothy Barbour · Brief REP189 of the work packages after #1508 (`TASK-LEAN-AFTER-1508.md`, #1570) · Base `001d878051e87f7514eb0b44309bd2989dde4260` (`main` with #1569), which has [REP164](REPORT-REP164.md), [REP165](REPORT-REP165.md) and [REP177](REPORT-REP177.md) · Lean 4.36.0 · New modules `Cleap/Bridge/REP189Order.lean`, `REP189Balance.lean`, `REP189Held.lean`, `REP189Level.lean` · Tests `Cleap/Tests/REP189Client.lean` · Search `scripts/rep189/one.py` · Trace [REP189](../trace/REP189.md)

## 1. Answer

**Not in the family that this step excludes. In general it is still open.** Step REP177 has weights that refute a tree, unless its two sides are equal for all weights (the tree is *balanced*). This step proves two facts about balanced trees.

1. **Each run of `x₂` that waits takes both sides of its choices twice or more** (`Balanced.turns`). This needs no `Held`, and any number of runs may wait. The ten-run tree of step REP177 has exactly two of each, so the bound is sharp.
2. **If one run of `x₂` waits, a tree of one piece behind a single run isn't balanced** (`alone_unbalanced`), whichever run it is. Nor is it behind a longer part of `x₂` whose first or last run is the one that waits (`edge_unbalanced`).

By the first fact no tree at all is balanced in the 40 environments with six and seven runs that steps REP165 and REP177 name (`shallow_all`). By the second one 298 held trees of 20 of them aren't (`held_differ`).

**What this is good for.** For such a tree the counts differ for some weights. It isn't yet a proof that nine tests are enough, because step REP177 needs one side to be the smaller one and these results only say that they differ.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The identity

`K` is the weight of the runs of `x₂`, `n` that of the tree that goes on, `B` that of the start. For a tree `q` that waits, `κ` is the weight of the runs that leave it and `c` that of the ends that show it. `Balanced` says `κ (n - 1) = c (K - n)` for each `q` and all weights. The sum over all `q` gives (`balance_square`)

> `(B - K) (B - 1) = (B - n)²`.

This was a calculation by hand in step REP177, and is now a theorem.

**Two facts from one square.** Let the side 1 weigh `M` and the side 0 weigh `x`. Without `M` only the first way through each tree is left.

* The identity then has three powers of `x`, and it can only hold if `B` and `K` have the same one. So the first run of `x₂` doesn't wait. The right side has no term with a single `M`, so no run with a single side 1 waits either. The same holds for the side 0.
* If only one run waits, `κ (B - 1) = c² (q - 1)`, with `κ` a single term. The lowest power of `M` gives `x^i (x^β - 1) = P² (x^θ - 1)`, where `θ` and `β` are the lengths of the first ways through `q` and through the whole tree. **Then `θ = β`** (`square_powers`): a square that begins with 1 has an even factor at its next power, and the other side has the factor 1 there.

## 3. What `Held` adds

A held tree is that of one piece behind a part `t` of `x₂`. Each way through the whole tree passes a run of `t`, then the piece's own choices, then what the run leaves. So the first way has the length (`common_rim`)

> `β = (first way of t) + (first way of the own tree) + (first way of what this run leaves)`.

If the first run of `t` is the one that waits, the last part is `θ`, so the other two are 0. Then `t` is a single run and the piece has no choice of its own. So it ends there, or it asks for `x₁` and no end waits, and neither is balanced. The same holds for the last run.

## 4. Controls

| Theorem | What it shows |
| --- | --- |
| `ten_all` | Step REP177's tree is balanced for **all** weights. That step checked 36 pairs. |
| `ten_sharp` | Its run takes both sides twice and not three times. |
| `ten_rim` | Both first ways have the length 2, and both last ways. |
| `ten_not_held` | One run waits there, and the tree isn't `Held`. **So `Held` can't be left out.** |
| `held_differ`, `first_four` | Genuine held trees. The importing client takes the one with four ends, where `x₂` has seven runs. |
| `middle` | A held tree outside the second result: the run that waits is neither the first nor the last one of the part. |

`balanced_of` and `fair_of` decide equality for all weights: two lists of terms have the same members.

**Both pieces end at the start.** This case stays apart from the one above, with its own count (`twin_crowd`) and its own condition (`Crowd`). But the two inequalities are equivalent: `κ (K - 1) < (c + κ) (K - n)` exactly if `κ (n - 1) < c (K - n)` (`twin_less`), and equality likewise (`twin_same`). So a balanced tree defeats both conditions, and the results here hold for both.

## 5. What is open

**First unmet obligation:** a held tree behind several runs, where the one that waits is in the middle, or where several runs wait. By section 2 such a run takes both sides twice or more.

With one run that waits, `c = a k`, where `a` is the weight of the piece's own ends that stop and `k` that of the run in `t`. By hand and not in Lean, balance then determines what the run leaves:

> `(q - 1) ((a / m)² - s k) = s |t| - 1`

with `s` for the piece's own tree and `m` for its lowest term in `a`. `one.py 7 7` tries all own trees with up to seven ends and all parts with up to seven runs, up to equal terms: 228,725 cases pass the test of the numbers of ends, **and none gives a tree**. This isn't a proof, and the program has no counterexample to show that it would find one.

I propose no change to the library, and there is no decision for Tim.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,048 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 116,848 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```sh
lake build Cleap.Tests.REP189Client      # half a minute after its imports
python3 scripts/rep189/one.py 7 7        # 75 seconds
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
