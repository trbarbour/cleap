# Report: step P13 (key consistency by its sufficient condition; a shared guard)

19 December 2026 · brief: `doc/TASK-P13.md` · design: `doc/DESIGN.md` Q24, L19 · code: `Cleap/Std/ProdDemand.lean`, `Cleap/Std/ProdGen.lean`, `Cleap/Meta/Keys.lean` · tests: `Cleap/Bridge/P12Tests.lean` (section "Step P13") · trace: `doc/TRACE.md` §110 · review during the step: Fable (ruling 1, `/mnt/project-files/p13/fable-ruling.md`, no escalation)

**Status: P13.1 to P13.3 complete.**

> **Key consistency of a pair is stated by its sufficient (and necessary) condition, with two proved sources; the lifter invariant is not claimed.** K3's shared-guard query needed one lemma the generator lacked (`mk_keys_self`); it now gets generated `l3.keyCons`. The nearest variants, a guarded value passed into a call, still get no generated keys, for scalar results too (F1).

No P12 statement changed. Nothing renamed. `doc/DESIGN.md` not edited.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| L1 (K1) | Done, as an equivalence: `KeyCons σ (mk x y) ↔ KeyCons σ x ∧ KeyCons σ y ∧ PostsAgree (posts σ x) (posts σ y)` at a fixed valuation. `keyCons_mk` is the direction proofs use. In the frame: `mk_keys_agree` (the constructor with an agreement premise in place of `Disj`) | `Cleap.Std.ProdDemand.keyCons_mk_iff`, `keyCons_mk`, `PostsAgree`; `Cleap.Std.ProdGen.mk_keys_agree` |
| L2 (K2) | Done: fields key-consistent in the empty frame in the regions of two distinct sites `n ≠ m` of one supply post under no common key (from `Disj.sites`) | `Cleap.Std.ProdGen.noCommonKey_sites` |
| L3 (K3) | Done for `l3 := let x : N := free; let g : N := atom!(1 ≤ x) &> x; (g, g)`, the brief's form as written. Generated `l3.L.keys` and `l3.keyCons`. The term lemmas: `keyCons_mk_self` (DemandBound), `mk_keys_self` (frame, used by the walk) | `P12Tests.l3`, pinned `#logic_keys l3` |
| K4 | Recorded as open, here (§2, F2) and in the owner's module doc. Not claimed anywhere | `Cleap/Std/ProdDemand.lean` module doc |
| K5 (P13.2) | Done. The doc comments of the owner's `posts_mem` and of `probe_mem_kposts` list the premises used (`ScopeSat σ Γ`, a valid branch, a holding valuation; for the agreement lemma also the fields' posts agreement) and say the converse isn't claimed. No statement changed. The owner's module doc no longer says that generated pairs never share a key (K3 is a counterexample to that sentence) | `Cleap/Std/ProdDemand.lean`, `Cleap/Std/ProdGen.lean` |
| K6 | `LegalHole` unchanged, separate | — |
| K7 (P13.3) | Done, with no change to the tactic: `cleap_legal` already closes a narrowing whose continuation is a literal lambda (F3). T4 pins it, by the tactic and by hand, and pins that a constant continuation is not unfolded | `t4_tactic`, `t4_hand`, the `k3c` refusal pin |
| T1 | Done. At `σ3` (`x = 0`) the guard's atom is false: the left field's σ-path ends at its guard, the probe posts the left atom on the root branch and never reaches the right; the list holds both fields' posts, same key, same atom; key consistency by K1 (`keyCons_mk_self`) | `t1_shared`, `#guard`s |
| T2 | Done: `post1` at sites 2 and 3, any fuel, supply, valuation and holes: key-consistent by K1 + K2 | `t2_sites` |
| T3 | Done: P12's raw term still refused (`t2_not_keyCons`, unchanged); its opened pair fails K1's condition | `t3_disagree` |
| T4 | Done | see K7 |
| Acceptance 1 | No P12 statement changed | — |
| Acceptance 2 | Owner scan and contract check pass: `lake exe coverage` reports 64 instances on owned lifts, none outside its owner; `lake test` no violations; `lake build --wfail` passes | the build |

## 2. Findings

**F1. A guarded value passed into a call has no generated keys (unproved capability, not a rejection).** `let g := atom!(1 ≤ x) &> x; post1 g` (scalar) and `(g, post1 g)` (pair) get no key consistency: a call's key lemma `f.L.keys` asks its argument to be in the frame (`KeyS σ K Region.bot a`), and the walk never applies `KicsLean.KeyS.bind`, which would put the argument's posts in the frame. This isn't pair-specific and predates P13; nothing pinned it. Both are now pinned as "no keys" (a `run_cmd` check over the keys extension, so a fix shows as a failing pin). The header of `Cleap/Meta/Keys.lean` says "a call can share a value by `KeyS.bind`"; no walk applies it (recorded, not edited: Keys.lean is in the brief's list, but the fix belongs to a follow-up, Fable's ruling 1). Proposal 1.

**F2. K4's invariant: neither a proof nor a counterexample.** Every generated program I tried either has generated key consistency or (F1) fails to get it for want of a walk rule; none has false key consistency. A sketch of why the invariant should hold: guard keys are supply sites of the program (`Supply.site n s`), distinct call sites get disjoint regions (`Disj.sites`, L2), and two posts under one key come from one syntactic guard; after the lift inlines `let`, one guard posts one atom whatever the valuation, since the atom's operands are the same terms. So two posts under one key carry one atom unless one guard's atom depends on something that differs between its occurrences, which in the lift's output it doesn't. Turning this into a theorem needs a statement over the lifter's output (each key determines its guard term), which is the out-of-scope invariant.

**F3. REPORT-P12 F6 was inaccurate: the walk already handles a literal continuation.** `Prod.L.narrow_lg`'s continuation premise is `∀ x, LG … x → LegalS … (k x)`; when `k` is instantiated by a literal lambda, `instantiateMVars` beta-reduces `k x`, so the walk sees the body. `t4_tactic` closes with no manual step. What P12 saw fail was the constant continuation `k3c` (not unfolded, by design) and its own `unfold`s. So K7 needed no change; the bound is the walk's existing depth (400) and there is no unfolding of a lift. The brief names `Cleap/Meta/Legal.lean` for the tactic, but `cleap_legal` is defined in `Cleap/Meta/MonoTac.lean`; since nothing needed changing, neither file was touched for K7 (Fable's ruling 1 had said: if a change is needed, edit MonoTac minimally, gated on legality mode).

**F4. L1 is an equivalence.** The condition is necessary as well as sufficient for a pair of fields at one valuation, so T3's refusal and T1's acceptance are the two directions of one theorem.

**F5. `mk_keys_self` applies only to syntactically identical fields** (after the lift's inlining), tried by the walk after `mk_keys`. It costs nothing on passing proofs (`mk_keys` is tried first and wins when regions are disjoint).

**F6. Changed pins.** Generated declarations for `l3`, `l3b`, `l3c`: `AuditAll` +9 declarations, +32 proofs (on the base before S12, E7, G2: 2158 → 2167, 7440 → 7472; after merging them: 2197 → 2206, 7564 → 7596). Five per-module audit summaries (`SumTo`, `SortedAnswers`, `AxiomsOpen`, `AtomPairedGen`, `PairSourceNest`) gain two generated proofs each (+2 propext + Quot.sound), declarations unchanged. `E4Boundary`: +47 old, +44 new visited, +3 dropped (after merging S12, E7, G2: old 12404, new 15276; main 12357, 15232). Coverage after the merges: 2206/2206 declarations, 7596/7596 proofs, all met.

## 3. Proposals for the design

1. **Q24 / L19 follow-up step:** the keys walk applies `KeyS.bind` when a call's argument isn't in the frame, with `Disj` from the site literals, so a guarded value passed into a call gets generated keys (F1). The two pins in `P12Tests` flip when it lands.
2. **L19:** record K1 as the stated condition (`keyCons_mk_iff`), with K2 and K3 as its known sources, and K4 as open (F2), replacing P12's proposal 4.
3. **Brief hygiene:** `cleap_legal` lives in `Cleap/Meta/MonoTac.lean` (F3).
