# Report: step F1 (fairness and cost)

16 December 2026 · brief: `doc/TASK-F1.md` (written with design advice from Fable) · code: `KicsLean/Fair.lean`, `FairSound.lean`, `Levels.lean`, `FairDiscovery.lean`, `Cost.lean`, `DepthFirst.lean`; tests `Cleap/Tests/Fairness.lean`, `Cleap/Tests/Cost.lean`

Parts F1.0–F1.5 are done; F1.6 is done except the timing measurement (§4). The headline result:

> **Fair discovery** (`Refining.searchFair_discovers`). For a good refining program whose choices have at most `A` branches, every derivation of depth `d` at fuel `n` is covered by every fair run from stage `n + width A d` on, where stage `j` has fuel `2^j` and nodes `base * 2^j`. The constant-budget search provably never covers `behind2`'s answer at any `k` (`behind2_never`); the fair search covers it from stage 3 on (`behind2_discovered`).

All headline theorems depend on at most `propext` and `Quot.sound`.

## 1. Status

| Criterion | Status |
| --- | --- |
| `lake build --wfail` and every check pass | Met |
| T0–T10 for the parts done, axioms pinned | T0–T9 met; T10 met for the pure measures (`perRound`, `totalNodes`), timing not run (§4) |
| `doc/TRACE.md` §19; DESIGN D23, Q18, L19, L7 updated | Met; Q20 added for the remaining hypotheses |
| This report | This file |

| Test | Theorem | Axioms |
| --- | --- | --- |
| T0 | `t0`; `searchRounds_eq_searchStages` | ∅ |
| T1 | `t1`: the 2×2 resource test on `sumTo 3` | ∅ |
| T2 | `t2`: at 13 nodes, `lose` finds `1` at fuel 0 and not at fuel 1; the accumulated result keeps it | ∅ |
| T3 | `behind2_never` (every `k`, budget 16), `behind2_answers`, `branch2_fits`, `behind2_fair` | pQ, pQ, ∅, ∅ |
| T4 | `conj_fair`: `1` found from stage 2 on, no stage up to 6 exhaustive | `propext` |
| T5 | `Refining.searchOver_complete`, `searchOver_covers_iff`, `searchOver_not_answers_of_empty`; `sumTo_covers_iff_fair` | pQ |
| T6 | `Refining.searchOver_discovers`, `searchFair_discovers`, `answers_discovered`; `behind2_discovered` | pQ |
| T7 | `wide_missed` | ∅ |
| T8 | `addT_fst`, `addT_snd`, `add.L_ofNat`, `add.L_need`, `add.L_hole_iff`, `need_le_inspections`, `Refining.searchFair_totalNodes_le`; `ground_nodes`, `sumTo_nodes`, `sumTo3_replay` | pQ; `propext` for the twin; ∅ for the runs |
| T9 | `dfs_contrast_bfs`, `dfs_contrast_misses`, `dfs_contrast_finds` | ∅ |

## 2. What was built

* **Stages** (`KicsLean/Fair.lean`): `Stage := {fuel, nodes}` with the componentwise order; `searchStages` generalises `searchRounds` to a budget per stage; `Refining.searchFair` runs `fairStages base k`. `Refining.search` is unchanged.
* **Soundness and E2 over stages** (`FairSound.lean`), by the same proofs as for `Refining.search`, with each stage's own budget.
* **Level-order search** (`Levels.lean`): `levels t d` lists the nodes at depth `d`; `bfs_front` shows that the two-list queue processes a whole level before the next; `bfs_levels` that a budget of `levelCount t d` reports every derivation up to depth `d`; `levelCount_le_width` bounds that by `1 + A + … + A^d` under bounded branching.
* **Discovery** (`FairDiscovery.lean`): a derivation persists at more fuel (`Derivation.mono`: a `cut` node has no children, and more fuel changes only `cut` nodes); a stage list either reaches the right stage or stops earlier at an exhaustive stage that covers the derivation by E2.
* **Cost** (`Cost.lean`): a ticked twin of addition, and the exact fuel need of `add.L` in both modes.
* **Depth-first** (`DepthFirst.lean`): test-only, for T9.

## 3. Findings

**3.1 Fuel is not work.** Ground addition inspects its first argument `a + 1` times (`addT_snd`) and needs **no** fuel (`add.L_ofNat`); with a hole meaning `a`, it needs **exactly** `a + 1` (`add.L_hole_iff`, whose necessity half `add.L_need` is new). The search visits one node for the ground sum at every fuel (`ground_nodes`). Fuel measures narrowing depth, nodes measure probes, and neither counts logical steps.

**3.2 A single round is not monotone in fuel at fixed nodes** (`t2`): more fuel turns `cut` nodes into choices whose children use the budget first. Only the accumulated result is monotone (`searchStages_prefix`), which is why K7 makes coverage of the accumulated result the preserved observation.

**3.3 An empty stage list reports "exhaustive".** The initial accumulator's flags are `Flags.none`, which say exhaustive with no answers, so E2 over stages needs a nonempty list. `Refining.search` was never affected (`rounds k` is never empty). Recorded as a hypothesis (`hne`) rather than changing the initial flags, which would change `Refining.search`'s pins.

**3.4 Bounded branching is a real hypothesis.** `Good` does not bound the arity of a choice, and a program whose arity grows with the fuel defeats the coupled schedule (`wide_missed`). Generated code has bounded arity (the largest number of constructors, and 2 for `<|>`), but no lemma states it yet (Q20).

**3.5 The denotational corollary needs finite rounds.** A value of the denotation is a derivation when some budget leaves no budget cut at its fuel (`derivation_of_sem`). Unconditional termination of the path `Completes.simulate` follows is open (Q20).

**3.6 Pull-tabbing makes the conjunction easy for breadth-first search** (`conj_fair`): there is no goal order, so the immediate right success is found at once whatever the left solution's right search does. The same example defeats depth-first search with a small base (`dfs_contrast_misses`).

**3.7 Lean.** `List.pairwise_lt_range` brings in `Classical.choice` (A1's lesson again); sortedness of `List.range` is proved by induction here. `decide +kernel` on a fair run up to fuel 128 ran out of memory; the tests stop at stage 5.

## 4. Not done

* **Timing and peak memory** (`lake exe bench`, T10): not run. The pure measures (`perRound`, `totalNodes`, the replay bound) are pinned; allocations are not observable in pure Lean.
* **"For every stage" for T7 and T9**: observed for the stages tested, not proved (K10).
* **Making the fair schedule the default** of `Refining.search` (K4): a separate change, since pins move.

## 5. Next

C1 (CLP, capsules and optimisations). For later source slices: a generated branching lemma per function and termination of `simulate` paths would remove both hypotheses of the discovery theorem (Q20).
