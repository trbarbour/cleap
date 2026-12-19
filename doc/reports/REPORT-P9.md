# Report: step P9 (the source rule for a pair with shared and private bindings, by hand)

19 December 2026 · brief: `doc/TASK-P9.md` · design: `doc/DESIGN.md` D34, D41, L15, L17, Q24 · code: `Cleap/Bridge/PairFrame.lean`, `Cleap/Bridge/PairEnv.lean`, `Cleap/Bridge/PairOutside.lean` (all new) · tests: `Cleap/Bridge/PairEnvTests.lean`, `Cleap/Bridge/PairFrameTests.lean` (new) · trace: `doc/TRACE.md` §83 · review during the step: none needed (no ruling was asked of Fable; nothing surprising enough to stop for)

**Status: complete, P9.1 to P9.5.**

- New modules only. `SourceLevel`, `Glue`, `SourceLevel.pair_of_joint`, `pair_indep`, `pair_share` and every statement of step P7 are unchanged; `pair_indep` and `pair_share` are re-derived beside them with the same statements (`pair_indep_env`, `pair_share_env`), and `nestQ_source` as `nestQ_source_env`.
- No generator, `Cleap/Meta` module or class was touched. No `@[logic]` declaration was added, so the generated-code audit's pinned counts don't move.
- Every headline theorem depends on `propext` at most, or `propext` and `Quot.sound`; none on `Classical.choice` (`lake test`: R9 0). Pinned in each module.

> **A pair whose fields share bindings pairs with its source by one rule over a realisation of the shared bindings, from statements about one field at a time.** Fix the shared environment once, let each field extend it with its private choices only, merge the two extensions by roots, and hide the environment after pairing. The old lemmas, `nestQ`, and the tests C1 to C3 and C5 are all instances; the rule's three ways to extend (`extSame`, `extAgree X`, `extAny`) are where they differ.
>
> - **Read sets are sets of roots, each with its whole subtree** (J2, J4). Holes, choices, guards' IDs and alias targets count.
> - **The merge takes whole subtrees** (J3). It is coherent and well-typed whenever its inputs are, and on valuations built from roots it is the valuation of the merged root assignment.
> - **Fuel is raised at the original valuation** (J1), and a counterexample shows the alternative claims a false joint answer.
> - **`Glue` is a property of the answer relation** (G1). It holds for two copies of one field that reads a bit.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| G1 (P9.1) | Done, pinned (no axioms). The instance: `bc` reads the branch root `[0]` and returns `false` either way; `glue_bit` (two copies glue); `bc_reads_root` (every read set of it contains `[0]`) | `glue_const` (`PairFrame.lean`); `PairFrameTests.lean` |
| G2 (P9.1) | Done. Locality: `Reads S K a` (J2), `reads_N`, `reads_B` (from the supports `Supp`, `BSupp`), `reads_TN` (the generated Peano numbers), `reads_mk` (a pair term). Merging: `merge`, `merge_ok`, `merge_left`, `merge_right`, `merge_val` (J3) | `PairFrame.lean` |
| G3 (P9.2) | Done. `MergeOn` (`Glue` relative to a shared part `X`), `MergeOn.of_reads` (J1, J3, J4), `MergeOn.glue`, `glue_of_disjoint` | `PairFrame.lean` |
| C5 | Done. `c5_refused`: two projections of one pair root always have overlapping read sets, so G3's hypothesis refuses them; `c5_source`: the environment rule pairs them with `let z := free; (fst z, snd z)` | `PairFrameTests.lean` |
| G4 (P9.3) | Done. `SourceLevel.env_rule`, for a telescope `Binds Γ` of shared bindings (`lets`, `DerivesB`, `obs_lets_pair_iff`) and an extension relation `Ext`; `MergeExt` and its three instances `merge_of_mergeOn`, `merge_same`, `merge_of_glue` | `PairEnv.lean` |
| G5 | Done. `pair_indep_env` (statement of `pair_indep`, from G4 with `extAny` and `Glue`; G3 gives `Glue`), `pair_share_env` (statement of `pair_share`, from G4 with `extSame`), `nestQ_source_env` (statement of `nestQ_source`, by `nest_rule`, an instance of G4; no joint relation by hand) | `PairEnv.lean`; `PairEnvTests.lean` |
| C1 | Done. `c1_four`: exactly the four triples with equal first two positions. `c1_not_indep` names `(false, (true, false))`; `c1_not_conflated` shows `(false, (false, true))` is an answer | `PairEnvTests.lean` |
| C2 | Done. `c2_eight`: a private unknown inside the first field only gives eight, C1's four times two for that field. The first field extends the realisation at its private root `[2]`; merged by `MergeOn.of_reads` | `PairEnvTests.lean` |
| C3 | Done. `c3_source`: `let z := failed; (0, 1)` pairs, the binding realised by `⊥`. `c3_no_total`: a rule asking a total value of every shared binding would refuse it (J6) | `PairEnvTests.lean` |
| G6 (P9.4) | Done. `SourceLevel.choice_rule` (a choice at a branch root between two pair programs, neither reading the root), `SourceLevel.guard_rule` (a binding guard on roots disjoint from the pair's), `SourceLevel.of_shift` with `answers_shift`, and `cutP_source` (cut at fuel 0, present from fuel 1) | `PairOutside.lean` |
| C4 | Done. `c4_two`: two observations. `c4_distributed_refused`: distributing the choice into the fields at two roots answers `(false, true)`, which the source doesn't observe, so `SourceLevel` fails. Also `c4_shared_source`: distributed at one shared root, it pairs (F8) | `PairOutside.lean` |
| C6 | Done. Every theorem of G2 to G6 and the tests pinned with `#guard_msgs in #print axioms` | each module's last lines |
| P9.5, discriminators | Done, as theorems: `bc_reads_root` with `glue_bit` (G1), `c1_not_indep`, `c1_not_conflated`, `c3_no_total`, `c5_refused`, `c4_distributed_refused`, `j1_counterexample` (F1) | tests |
| Checks | `lake build --wfail`, `lake test` (R9: 0 need `Classical.choice`), `check-forbidden`, `check-classical`, `check-compat`, `check-source-deps`, `check-owner-imports`, `test-checks` pass | local; CI |
| TRACE | §83 added | `doc/TRACE.md` |

## 2. Design findings

**F1. J1 was needed as stated: raising fuel by choosing a new valuation claims a false answer (`j1_counterexample`).** One number root `x`. The first field is `0` when `x` is zero at fuel 0, and `0` when `x` is a successor from fuel 1. The second is cut at fuel 0 and `x` from fuel 1. Under the **same** valuation `x = 0`, the first answers `0` at fuel 0 and the second answers `0` at fuel 1. The first answers `0` at every fuel, under some valuation. A merge that raised the first field to fuel 1 "by its answers" would take `x = 1` and conclude the joint answer `(0, 0)`. There is none: at fuel 1 the first field needs `x ≥ 1`, and the second then returns `x ≥ 1`. The first field is monotone in its answers but not at its valuation (`¬ Mono`), so `MergeOn.of_reads` correctly refuses it. The hypothesis a generator must supply is `Mono` (J1), not monotonicity of `answers`. This is the form `CmpF.mono` already has for refining families (`Refines T` gives `pval` monotone at each valuation).

**F2. What a read set had to include (J2).** Holes, choice IDs, and for a guard both the IDs and the alias targets of its bindings (`csupp`). That is the existing `Supp`, unchanged, with a new `BSupp` for bits. Atom guards need nothing under the binding meaning `Semantics.sem`, because an atom gate cuts under every valuation. Under the joint meaning (`JointSem`, step C3d) their IDs would count, and `Supp` already includes them. A field's read set is not the roots it allocates. In C2 the first field allocates `[2]` but also reads `[0]`, which it imports from the shared binding. The shared roots are part of both fields' read sets, and J4's overlap is exactly the shared part.

**F3. Root granularity was enough, provided a root means its whole subtree (J3, J4; disagreement with J3's wording, recorded).** J3 says to merge by root assignments and rebuild descendants from the roots. For valuations built from roots that is what `merge` does (`merge_val`). For an arbitrary coherent valuation, which is what `answers` and `Glue` quantify over, rebuilding from roots loses information. Coherence fixes a child only within its parent's arity, so `hole (arg 0 p)` under a root `p` whose value has arity 0 reads an ID that the root's value does not determine. A locality theorem over roots must then compare whole subtrees (`AgreeRoots K σ₁ σ₂`: agreement at every ID whose root is in `K`), and the merge must take whole subtrees from one side (`merge K σ₁ σ₂`). That merge is coherent and well-typed whenever both inputs are (`merge_ok`), because a child and its parent share a root. It never separates them, which was J3's concern. Pointwise choice between arbitrary IDs is not used. Root granularity also decides C5: two projections of one root are one read, so G3 refuses them and the environment rule is needed. That rule pairs them without looking below the root.

**F4. `Glue` is a property of the answer relation (G1).** `glue_const` holds without axioms for any field whose value is determined. `glue_bit` is two copies of a field that reads the branch root `[0]`, and `bc_reads_root` shows every read set of that field contains `[0]`. So the fields share a root and still glue. `Glue` stays the right hypothesis for `pair_indep` (it is what completeness needs), but it is not evidence of independence. G3 is one sufficient way to get it: disjoint read sets and `Mono`.

**F5. The environment rule needs the extension as a parameter (against D34 and J5's wording).** J5 reads as one rule: fields extend the realisation by private choices and agree on the shared part. Three kinds of extension occur:
- `extSame`: the field adds nothing. Used by `pair_share`, `nestQ`, C1, C3 and C5.
- `extAgree X`: only roots outside `X` change. Used by C2. Through `MergeOn.of_reads` it needs read sets and `Mono`.
- `extAny`: the fields share nothing, and `Glue` merges them. Used by `pair_indep`.

`pair_share`'s statement can't go through `extAgree`. It assumes neither locality nor monotonicity of `T`, and two witnesses of `T` at different fuels can't be merged without `Mono`. With `extSame` both fields keep the realisation's fuel and valuation, so no merge is needed. Keeping `Ext` abstract, with `MergeExt` as the merge obligation, lets the three old shapes and the new one be one theorem. Proposal 1.

**F6. J6 needed more than "partial values are allowed".** The realisation obligation (`hbc`) is asked only for environments that a derivation of the **pair** uses. If it were asked for every environment the shared bindings derive, `pair_share` would fail in general. A binding like `pair 0 failed` derives `pair(0, ⊥)`, which has no total completion, so no runtime witness realises it, although no observation of the pair uses it. With the restriction, C3's failing, unused binding is realised by `⊥` and the pair `(0, 1)` pairs (`c3_source`). A rule asking a total value of each binding refuses it (`c3_no_total`).

**F7. How G4's environment relates to `Snd` and `CmpF`.** For numbers, the realisation is PairComplete's `envOf σ τ`: the approximate values `pval σ t` of the bound target terms `τ`. The soundness obligation `sA` at a field is `Snd σ (envOf σ τ) e t` (`Derives ρ e (pval σ t)`), read at a total value. The completeness obligation `cA` with `extAgree R` is `CmpF` with footprint `R`. `CmpF` starts from a root assignment whose environment covers the derivation's, and returns a fuel and an assignment that agrees on `R`. `agreeRoots_val` is where the two vocabularies meet: `PairComplete.AgreeOn` on root assignments gives `AgreeRoots` on their valuations. Step V8 is asked to use these names. Its agreement "at `i`" (`csel_agree`) is `AgreeOn` on the scrutinee's support, which is a read set in this report's sense. The difference is that `Cmp`/`CmpF` work on valuations built from roots, where root agreement suffices, while `Reads` and `merge` work on any coherent valuation and so need subtrees (F3).

**F8. Distributing a choice into the fields is sound only at a shared root (C4).** A choice between `(0, 0)` and `(1, 1)` distributed into the fields at two roots has four answers and fails, with `(false, true)` named. At one shared root it has two and pairs (`c4_shared_source`), which is KiCS2's sharing of choice IDs. This is not what J7 asks: the choice rule (G6) keeps the choice above the pair and needs only that neither side reads the choice root. The finding is that a generator that pushes choices into fields must keep their IDs shared.

**F9. The guard rule covers a condition on its own roots only.** `SourceLevel.guard_rule` asks that the guard's roots be disjoint from the pair's read set. Then the witness of the condition and the witness of the pair merge by roots, like G3. A guard on the pair's own unknowns, as in `x =:= 0 &> (x, y)`, is a shared binding read by the guard and by a field. It needs the environment rule with the guard as a third reader. Not done (out of the brief's shapes); proposal 3.

**F10. What a generator would have in hand, for each hypothesis.**
- *Read sets*: syntactic. Supports `Supp`/`BSupp` on concrete root lists are decided by `decide`. Allocation by `Supply.idAt` makes private roots fresh, and the shared roots are the bindings'.
- *`Mono`*: trivial for fields constant in fuel (`Mono.const`; every field here). A recursive field needs `Refines` of its family, which gives `Mono` through `pval_mono`, and that is V8's business.
- *Realisation `env`*: the shared terms' values (`valOf`, or `envOf` for numbers). *`hbs`*: each binding derives its own value (`Snd` of the binding). *`hbc`*: for free unknowns, numerals above approximate values (`le_encN`, `le_bitOf`, `le_pbits`); for other bindings, `CmpF` of the binding.
- *`Ext`*: `extSame` for a field with no private unknown, `extAgree X` otherwise.
- *Field obligations*: `sA` is the field's `Snd`, and `cA` its `CmpF`, with the footprint set to the shared roots.

The generator would emit `env_rule` with these, as `nest_rule` does by hand.

## 3. Proposals (for `doc/DESIGN.md`; not edited)

1. **D34 / Q24: the pair rule is `SourceLevel.env_rule` with an extension relation.** Record G4 as the source rule for pair results, with `MergeExt` as the merge obligation and `extSame`, `extAgree X`, `extAny` as the standard extensions (F5). `pair_indep`, `pair_share`, `pair_of_joint` stay as convenient forms.
2. **L17 / D41: a read set is a set of roots, each with its whole subtree.** State locality as `Reads` over `AgreeRoots`, and the merge as subtree-wise (`merge`). Rebuilding from roots (`ofRoots`) is the special case for valuations built from roots (F3). Record `Mono` (per valuation), not monotonicity of `answers`, as the fuel hypothesis, with `j1_counterexample` as the reason (F1).
3. **J7 follow-up: a guard on shared unknowns.** Extend the environment rule with a guard over the shared environment as a third reader of the realisation, so that `x =:= 0 &> (x, y)` pairs. Today's `guard_rule` covers only disjoint roots (F9).
4. **Generator (later step): emit `env_rule` instances.** The obligations map one-to-one onto existing per-field evidence (`Snd`, `CmpF`, `Supp`, `Refines`; F10). The first target is a pair of scalar fields over let-bound unknowns, which is `nest_rule`'s shape.
5. **Choices pushed into fields keep one ID** (F8): if a generator or optimisation distributes a choice over a pair, the two copies must share the choice root.
