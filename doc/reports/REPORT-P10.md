# Report: step P10 (a demand bound for pairs; generated evidence for a pair result)

19 December 2026 · brief: `doc/TASK-P10.md` · design: `doc/DESIGN.md` D36, D41, D42, L17, L19, Q24 · code: `KicsLean/DemandScoped.lean` (new), `Cleap/Std/ProdDemand.lean` (new), `Cleap/Std/ProdGen.lean` (new), `Cleap/Std/Prod.lean`, `Cleap/Meta/Connect.lean`, `Cleap/Meta/Goodness.lean`, `Cleap/Meta/Alts.lean`, `Cleap/Meta/Evidence.lean`, `Cleap/Meta/Keys.lean`, `scripts/check-owner-imports.sh`, the inventory · tests: `Cleap/Bridge/PairRunP8Source.lean`, `Cleap/Bridge/P10Tests.lean` (new), `Cleap/Bridge/ClaimsTypingTests.lean`, `Cleap/Bridge/AuditAll.lean` · trace: `doc/TRACE.md` §90 · review during the step: Fable (one ruling, F1)

**Status: complete for P10.1 to P10.5.**

> **A pair-valued query needs no proof by hand.** For `pairG3` (`x ≤ 3 &> (x, x)` over a free number `x`) the generator now emits goodness, the branching bound, the order `R`, typing and key consistency, by the walks that serve a scalar result, and `Certified` is assembled from the generated goodness and typing. Step P8's constrained pair gets its derivation from `derivation_of_semA` through the owner's new `DemandBound`; the hand derivation is kept and shown to agree.

`DemandBound`'s fields, `derivation_of_semA`, every claim statement and `KicsLean/Legal.lean`, `Cleap/Meta/Legal.lean` (S10's) are unchanged. No `LegalProbe` or `LegalShape` for pairs. Nothing renamed.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| G1 (P10.1) | Done. `instDemandBound : DemandBound (Prod.L α β)` and `instDemandScoped : DemandBound.Scoped (Prod.L α β)`, generic in the fields, from the fields' two instances. `roots` per J1, `posts` per J2, `posts_mem` by the probe's cases in J3's order | `ProdDemand.lean` |
| I3 | Done. `bprobe_mk_post`: a post or clash of `mk x y` is the left field's, or the right field's when the left is a value | `ProdDemand.lean` |
| G2 (P10.2) | Done. `cp_keyCons`, `cp_rootRefs` from `cp_posts`; `cp_derivation_semA` from `derivation_of_semA`; `cp_covered_semA`, `cp_correct_semA`; `cp_derivations_agree` (the hand derivation and the theorem's have the same conclusion). `cp_derivation`, `cp_covered`, `cp_correct` kept as regressions | `PairRunP8Source.lean` |
| G3 (P10.3, P10.4) | Done. `pairG3.good` (generated), `pairG3.alts`, `pairG3.bbranching`, `pairG3.R`, `pairG3.typed`, `pairG3.L.keys`, `pairG3.keyCons`; `certified` derived by `Certified.of_good_typed` from the generated `good` and `typed` | `P10Tests.lean` |
| I1 | Done. The records of `#logic_capabilities`, `#logic_alts`, `#logic_keys`, `#logic_typing`, `#logic_claims` for `pairG3`, pinned: every dependency generated, no hand goodness | `P10Tests.lean` |
| I2 | Done. `hPairRes_good` is the generated walk lemma `hPairRes.L.good` through the owner's `good_of_sw`; the claim `hPairRes_cert` is unchanged (F5) | `ClaimsTypingTests.lean` |
| G4 (P10.5) | Done. `g4T`: a choice on `bI` above a pair whose two alternatives post `ge1 x` and `ge2 x` under the one key `gA`. `g4_posts`: at a valuation, the posts are the selected alternative's atom only; `g4_keyCons` at every valuation | `P10Tests.lean` |
| G5 | Done, pinned. `unionPosts` (the union over both alternatives, a definition beside): `g5_clash` names the two payloads under `gA` and refutes key consistency | `P10Tests.lean` |
| I4 | Step P8's tests unchanged. Changed pins, each listed in F6 | build |
| I5 | Done. The new instances are in the owner's modules (`ProdDemand`, `ProdGen` added to the product's `liftOwners` entry, CO1's owner set and the inventory as generator modules; `DemandScoped` as runtime). `pairG3`'s claims pass the owner check of the selected instances. `AuditAll` imports `P10Tests`; its pin is re-taken (F6) | `check-owner-imports.sh`, inventory, `AuditAll.lean` |
| Checks | `lake build --wfail`, `lake test`, `lake exe inventory`, `lake exe coverage`, `check-forbidden`, `check-classical`, `check-compat`, `check-source-deps`, `check-owner-imports`, `test-checks` | CI |

## 2. Design findings

**F1. `posts_mem` was needed at every scope; this is M1 again (Fable's ruling 1).** `DemandBound.posts_mem` is stated at `Good []`. A pair's proof goes into the fields below a choice, where the field is good only at a non-empty scope, so the fields' closed `posts_mem` can't be applied (as `erase_good` in step P8, REPORT-P8 F1). Ruling: a Prop mixin `DemandBound.Scoped` with `posts_mem` at every scope, in a new runtime module `KicsLean/DemandScoped.lean` (`Derive.lean` unedited: a deviation from the brief's file list, approved). The number and Boolean instances come from their existing scoped lemmas; generated lifts get it by transport (`DemandBound.Scoped.ofRef`, emitted by `Connect`); the pair gets both classes from its fields', so pairs nest. **This is not "roots and posts want two classes"**: neither field's meaning had to change; only the scope of one law.

**F2. Roots and posts: one class served (the brief's question).** `roots` (J1) is a union of the fields' roots and the pair's own choice and binding roots, an overestimate that costs only size. `posts` (J2) follows selection at the valuation. With J2, both live in the one class without trouble; the control (G4, G5) shows what would go wrong if `posts` were a union over alternatives. Kept apart in meaning, not in classes.

**F3. What J3's order cost.** One stated overestimate: `posts σ (mk x y) = posts σ x ++ posts σ y`, so the right field's σ-path posts are listed even when the left's σ-path fails or still asks. It is the same path, so J2 holds and key consistency is not weakened. `posts_mem` follows the probe: a post of the pair is the left field's, or the right field's once the left is a value (`bprobe_mk_post`). No legal term was rejected (J4): no case arose.

**F4. What the goodness walk shares with the scalar walk.** All of it. The walk's result predicate accepts a pair (`Prod.L.SW GuardOK`), and the existing constructor lemma `Prod.L.mk_good` closes it. The only new step is at the claim: the owner's `good_of_sw` turns `Prod.L.SW GuardOK []` into `Simulates.Good []` field by field, given each field type's `toRef_sw` and its reference type's `good_iff` (the same two lemmas the scalar claim composes). Likewise the bound (`Prod.L.AW`, the owner's `LawfulAlts`), the order (`Prod.L.Approx`) and typing (`TypedShape (Prod.L α β)`, new in `ProdGen`) reuse the scalar walks unchanged except for accepting the pair as a result.

**F5. A query without a supply still has no `good` capability.** `hPairRes` takes fuel only. As for a scalar query without a supply (`hOff`), no `good` capability is emitted; the walk lemma `hPairRes.L.good` is. I2 composes it with `good_of_sw` in the test (three lines, no case analysis). Generating `good` for fuel-only queries is a scalar question too, left as a proposal.

**F6. Changed pins (I4).** Every change comes from the new generated evidence for pair-valued declarations (walk lemmas for pair results now emitted wherever the owner's facts are imported) and from the new runtime module:
- Audit summaries, generated proofs only (declarations unchanged): `Cleap/Tests/SumTo.lean`, `Cleap/Tests/SortedAnswers.lean`, `Cleap/Bridge/AxiomsOpen.lean`, `Cleap/Bridge/PairSourceNest.lean`, `Cleap/Bridge/PairSourceGen.lean`, `Cleap/Bridge/AtomPairedGen.lean` (each connected type also records its generated `instDemandScoped`, Codex on PR 192), and the global `Cleap/Bridge/AuditAll.lean` (with `P10Tests` added to its imports; on the base with V9, V10, NEG2, E5 and S10 merged, 6525 → 6741 proofs and 2053 → 2056 declarations; the new declarations come from `P10Tests`, the only module added to the job). `lake exe coverage`: every generated name visited.
- `Cleap/Bridge/E4Boundary.lean` (C8, the walk before and after E4): visited counts grow with the new names (on the merged base, old 10857 → 11224, new 13700 → 14074); still no well-founded recursion.
- `Cleap/Bridge/PairRouteClient.lean`: the route closure's module count (136 → 137 on the merged base) and its list gain `KicsLean.DemandScoped` (imported by `Connect`).
- Step E5's owner scan (`Cleap/Bridge/E5OwnerScan.lean`, `Cleap/Bridge/E5Registration.lean`, `Cleap/Tests/E5RogueInstance.lean`): more instances on owned lifts (the owner's new `DemandBound`, `DemandBound.Scoped`, `TypedShape`, `KeyShape` for `Prod.L`), still none outside the owner; the registration list of a derived type gains `instDemandScoped`.
- `Cleap/Bridge/PairTypingTests.lean`: `pairOut` (a free pair as result) was refused the bound and the order; it is now `bounded: pairOut.alts` and monotone.
- `Cleap/Bridge/ClaimsTypingTests.lean`: `hPairRes_good` (I2).
No scalar record other than these audit counts changed.

**F7. Key consistency for a pair through a second shape.** `KeyS` reads `KeyShape.posts`; the derivation reads `DemandBound.posts`. For generated scalar types they agree by `rfl`. For the pair, the owner gives `KeyShape (Prod.L α β)` from the fields' key shapes and `posts_eq`: the two agree when the fields' do. `mk_keys` composes the fields with disjoint regions (as `ensure.L_keys`); `cleap_keys` uses it unchanged.

**F8. One file beyond the brief's list.** The order for a pair result is emitted by `Cleap/Meta/Evidence.lean` (`monoStmt`), not one of the four generator files the brief names; its refusal of pair results is lifted when the owner's order applies. Recorded as a deviation.

**F9. What P11 still has to generate.** Legality for a pair program (J7: still by hand, `preparePost_of_refsOK`), after S10's per-reference rule; `source` registration for a pair (the constructor check, REPORT-P7 F5); coverage at the default schedule from the generated pieces (`#logic_derive_claims` for a pair query: `RootRefs` and the rest of the derivation's premises); a projection of an unopened pair (J8).

## 3. Proposals (for the next design round; `doc/DESIGN.md` not edited)

1. **Q24:** restate `DemandBound.posts_mem` at every scope (retiring the mixin `DemandBound.Scoped`), as `BranchTerm`'s laws were in P8 (F1).
2. **D42:** the product owner's modules now include `Cleap.Std.ProdDemand` and `Cleap.Std.ProdGen` (the generator's facts: `TypedShape`, `good_of_sw`, `KeyShape`, `mk_keys`, `posts_eq`).
3. **Q24:** record that `posts` follows selection (J2) with the one overestimate of F3, and that the union over alternatives breaks key consistency (G5).
4. **Generator:** emit `good` for a query without a supply, scalar or pair (F5).
5. **P11:** generate legality and coverage for a pair query (F9).
