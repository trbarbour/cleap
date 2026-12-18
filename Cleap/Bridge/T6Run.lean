import Cleap.Bridge.T6Joint
import KicsLean.Derive
import KicsLean.StoreBuilt

/-!
# Cleap.Bridge.T6Run: Q26 for `t6` (step S4, Q2: E10, E11)

doc/TASK-S4.md Q2. From a source observation of `t6`'s pair-valued reading (`t6pS`, P1.4) to a run
of the reference schedule, with every premise discharged and nothing taken from a search (T9):

1. **The valuation, from the source side**: the pairing `t6_joint_paired` (completeness: a source
   observation `(a, b)` gives fuel, a coherent well-typed valuation `σ` with `x ↦ a`, and `t6`'s
   joint meaning `b` under `σ`). `t6`'s meaning does not depend on the fuel (`t6_semA`), so the
   same `σ` gives `b` at fuel 0.
2. **The path, by T8** (`derivation_of_semA`, E9): goodness and typing generated (`t6.good`,
   `t6.typed`); key consistency and root references from the syntactic form
   (`N.L.keyCons_of_guards`, `N.L.rootRefs_of_guards`), checked by evaluation on the generated
   term at fuel 0 (`t6_keysOK`, `t6_rootOK`). `DemandBound` for the lifted type by transport
   (`instDemandBound`, by hand: the generator does not emit it yet).
3. **The run**: `run_witnessed_any` with the generated bound `t6.bbranching` (E10), and
   `run_stream_stop_any` for stopping on (E11). The log premise is gone (T11 covers the empty log).

`t6_q26` (E10) states the coverage with the observed first coordinate explicit (T10): the
candidate's branch holds under `σ`, `σ` decodes `x` to `a`, and the candidate's value has `b` as an
instance under `σ`. Nothing says the witness's model is `(a, b)`.
-/

namespace Cleap.Bridge.T6Run

open KicsLean (Valuation Coherent ID Branch JDerivation Instance roundI refSchedule DemandBound
  KeyCons RootRefs KeysOK)
open Cleap.Bridge.PairUnifyGen
open Cleap.Bridge.T6Joint
open Cleap.Bridge.AtomPairedGen (s₀)

/-- **`DemandBound` for the lifted number type**, by transport (the probe and goodness are the
reference's by definition). -/
instance instDemandBound : DemandBound Cleap.Tests.N.L (β := Cleap.Tests.N) :=
  DemandBound.ofRef Cleap.Tests.N.L.toRef Cleap.Tests.N.L.ofRef (fun _ _ => rfl) id

/-- `t6`'s guards at fuel 0 reuse no key with another payload. -/
theorem t6_keysOK : KeysOK (KicsLean.N.L.guards (t6.L 0 s₀).toRef) = true := by
  decide +kernel

/-- `t6`'s guards at fuel 0 refer only to number roots. -/
theorem t6_rootOK :
    (KicsLean.N.L.guards (t6.L 0 s₀).toRef).all (fun e => e.2.rootOK t6.ctx) = true := by
  decide +kernel

theorem t6_keyCons (σ : Valuation) : KeyCons (β := Cleap.Tests.N) σ (t6.L 0 s₀) :=
  KicsLean.N.L.keyCons_of_guards (σ := σ) t6_keysOK

theorem t6_rootRefs (σ : Valuation) : RootRefs (β := Cleap.Tests.N) t6.ctx σ (t6.L 0 s₀) :=
  KicsLean.N.L.rootRefs_of_guards (σ := σ) t6_rootOK

/-- **From the source to a derivation** (Q2, steps 1 and 2): an observation `(a, b)` of the
pair-valued source gives a coherent well-typed `σ` with `x ↦ a` and a joint derivation of `t6` at
fuel 0 under `σ` whose value has `b` as an instance. -/
theorem t6_derivation {a b : Nat} (h : Cleap.Source.Obs t6pS (P a b)) :
    ∃ σ, Coherent σ ∧ KicsLean.N.L.decode (σ xId) = some a ∧
      ∃ d br v, JDerivation t6.ctx (t6.R.run 0 KicsLean.Supply.root) σ d br v ∧
        Instance σ v (Cleap.Tests.N.L.ofVal b) := by
  obtain ⟨n, σ, hc, hw, hs, ha⟩ := (t6_joint_paired a b).mpr h
  have h0 : KicsLean.N.L.semA σ (t6.L 0 s₀).toRef = .value b :=
    (t6_semA hc 0 b).mpr ((t6_semA hc n b).mp hs)
  have hv : KicsLean.BranchTerm.semA σ (t6.L 0 s₀) = .value (Cleap.Tests.N.L.ofVal b) := by
    show (KicsLean.BranchTerm.semA σ (t6.L 0 s₀).toRef).map _ = _
    have h0' : KicsLean.BranchTerm.semA σ (t6.L 0 s₀).toRef = .value b := h0
    rw [h0']
    rfl
  obtain ⟨d, br, v, hD, hI⟩ := KicsLean.derivation_of_semA (t6.good 0) (t6.typed 0)
    (t6_keyCons σ) (t6_rootRefs σ) hc hw hv
  exact ⟨σ, hc, ha, d, br, v, hD, hI⟩

/-- **E10, Q26 for `t6`.** For each observation `(a, b)` of the pair-valued source (exactly
`(1, 0)` and `(2, 1)`, `t6p_obs`): there are a valuation `σ` decoding `x` to `a` and a stage from
which every round of the reference schedule has a witnessed candidate whose branch holds under
`σ` and whose value has `b` as an instance under `σ`. No hypothesis but the observation. -/
theorem t6_q26 {a b : Nat} (h : Cleap.Source.Obs t6pS (P a b)) :
    ∃ σ, KicsLean.N.L.decode (σ xId) = some a ∧ ∃ J, ∀ j, J ≤ j →
      ∃ c ∈ (roundI t6.ctx 5 (refSchedule fun _ => none) t6.R.run j).candidates,
        (∃ m, c.label = .witnessed m) ∧ c.answer.branch.Holds t6.ctx σ ∧
          Instance σ c.answer.value (Cleap.Tests.N.L.ofVal b) := by
  obtain ⟨σ, _, ha, d, br, v, hD, hI⟩ := t6_derivation h
  obtain ⟨J, hJ⟩ := KicsLean.run_witnessed_any (β := Cleap.Tests.N) t6.ctx (fun _ => none) 5 t6.R
    (n := 0) (fun m _ => t6.bbranching m) hD
  refine ⟨σ, ha, J, fun j hj => ?_⟩
  obtain ⟨m, hm, hH⟩ := hJ j hj
  exact ⟨_, hm, ⟨m, rfl⟩, hH, hI⟩

theorem t6_q26_10 : ∃ σ, KicsLean.N.L.decode (σ xId) = some 1 ∧ ∃ J, ∀ j, J ≤ j →
    ∃ c ∈ (roundI t6.ctx 5 (refSchedule fun _ => none) t6.R.run j).candidates,
      (∃ m, c.label = .witnessed m) ∧ c.answer.branch.Holds t6.ctx σ ∧
        Instance σ c.answer.value (Cleap.Tests.N.L.ofVal 0) :=
  t6_q26 ((t6p_obs _).mpr (.inl rfl))

theorem t6_q26_21 : ∃ σ, KicsLean.N.L.decode (σ xId) = some 2 ∧ ∃ J, ∀ j, J ≤ j →
    ∃ c ∈ (roundI t6.ctx 5 (refSchedule fun _ => none) t6.R.run j).candidates,
      (∃ m, c.label = .witnessed m) ∧ c.answer.branch.Holds t6.ctx σ ∧
        Instance σ c.answer.value (Cleap.Tests.N.L.ofVal 1) :=
  t6_q26 ((t6p_obs _).mpr (.inr rfl))

/-- **E11, stopping on.** From some index, every run of the reference schedule with stopping on
either has the derivation's witnessed candidate in its stream, or ends at an exhaustive snapshot
with a witnessed candidate that holds under `σ` and has `b` as an instance. -/
theorem t6_q26_stop {a b : Nat} (h : Cleap.Source.Obs t6pS (P a b)) :
    ∃ σ, KicsLean.N.L.decode (σ xId) = some a ∧ ∃ J, ∀ k, J ≤ k →
      let R := KicsLean.searchIStages t6.ctx 5 (refSchedule fun _ => none) true t6.R.run
        (List.range (k + 1)) KicsLean.IRounds.start
      (∃ j c, J ≤ j ∧ j ≤ k ∧ (j, 2 ^ j, c) ∈ R.witnesses ∧ (∃ m, c.label = .witnessed m) ∧
        c.answer.branch.Holds t6.ctx σ ∧ Instance σ c.answer.value (Cleap.Tests.N.L.ofVal b)) ∨
      (R.last.exhaustive = true ∧ ∃ c ∈ R.last.candidates, c.answer.branch.Holds t6.ctx σ ∧
        Instance σ c.answer.value (Cleap.Tests.N.L.ofVal b) ∧ ∃ m, c.label = .witnessed m) := by
  obtain ⟨σ, _, ha, d, br, v, hD, hI⟩ := t6_derivation h
  obtain ⟨J, hJ⟩ := KicsLean.run_stream_stop_any (β := Cleap.Tests.N) t6.ctx (fun _ => none) 5 t6.R
    t6.good t6.typed (n := 0) (fun m _ => t6.bbranching m) hD
  refine ⟨σ, ha, J, fun k hk => ?_⟩
  rcases hJ k hk with ⟨j, m, hj, hjk, hw⟩ | ⟨hx, hc⟩
  · exact .inl ⟨j, _, hj, hjk, hw, ⟨m, rfl⟩, hD.1.holds_end, hI⟩
  · exact .inr ⟨hx, hc _ hI⟩

/-! ## K5: the rounds, and the mutant -/

/-- **K5, `t6` under the reference schedule**, stages 0 to 9: one candidate from stage 2, unresolved
until the radius and credit reach its store at stage 8, then witnessed with the model `[1, 0, 0]`
on the store's columns `x`, `x.0`, `y`; exhaustive from stage 8. -/
theorem t6_stages : (List.range 10).map (fun j =>
    let r := roundI t6.ctx 5 (refSchedule fun _ => none) t6.R.run j
    (r.exhaustive, r.nodes, r.candidates.map fun c =>
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [(false, 1, []), (false, 2, []), (false, 3, [none]), (false, 3, [none]), (false, 3, [none]),
     (false, 3, [none]), (false, 3, [none]), (false, 3, [none]), (true, 3, [some [1, 0, 0]]),
     (true, 3, [some [1, 0, 0]])] := by
  decide +kernel

/-- **K5, the mutant is not covered at `(1, 0)`**: at no stage does a candidate of `t6M2` hold under
a valuation that decodes `x` to `1` and give `0` as an instance (soundness of the search and
`t6M2`'s joint relation, `(2, 0)` and `(1, 1)`). -/
theorem t6M2_not_covered (j : Nat) {σ : Valuation} (hx : KicsLean.N.L.decode (σ xId) = some 1)
    {c : KicsLean.Candidate Cleap.Tests.N.L}
    (hc : c ∈ (roundI t6M2.ctx 5 (refSchedule fun _ => none) t6M2.R.run j).candidates)
    (hH : c.answer.branch.Holds t6M2.ctx σ) :
    ¬ Instance σ c.answer.value (Cleap.Tests.N.L.ofVal 0) := by
  intro hI
  have hs := KicsLean.searchP_sound (β := Cleap.Tests.N) _ (t6M2.good _) (t6M2.typed _) hc hH hI
  change (KicsLean.BranchTerm.semA σ (t6M2.L _ s₀).toRef).map _ = _ at hs
  obtain ⟨w, hw, he⟩ := KicsLean.Transport.Sem.map_eq_value hs
  have h0 : w = 0 := by
    have := congrArg Cleap.Tests.N.L.valIso.bwd he
    rw [Cleap.Tests.N.L.valIso.bwd_fwd] at this
    rw [this]; rfl
  subst h0
  rcases (t6M2_joint 1 0).mp ⟨_, σ, hH.coherent, hH.wellTyped, hw, hx⟩ with ⟨h, _⟩ | ⟨_, h⟩ <;>
    cases h

/-! ## K6: the returned model and the certificate -/

open KicsLean.Linear in
/-- The store of K5's candidate, on the columns `x`, `x.0`, `y`, with its log. -/
def t6Leaf : List (List Atom) :=
  ((roundI t6.ctx 5 (refSchedule fun _ => none) t6.R.run 8).candidates.filterMap fun c =>
    (KicsLean.Linear.exactStore t6.ctx c.answer.branch.map c.answer.branch.log.cols).map fun E =>
      E.atoms ++ c.answer.branch.log.toAtoms)

open KicsLean.Linear in
/-- **K6.** The returned model `[1, 0, 0]` certifies the pair `(1, 0)`; the same candidate's store
also admits `(2, 1)` (`[2, 1, 1]`: a test that looked only at the returned model would reject this
correct residual answer); and the numbers `(2, 0)` are rejected (`x = 2`, `y = 0`, with `x.0` either
`0` or `1`), the pair the mutant `t6M2` gives, which a test of the projections on `y` alone would
accept. -/
theorem t6_cert : t6Leaf.map (fun Γ =>
    [[1, 0, 0], [2, 1, 1], [2, 0, 0], [2, 1, 0]].map fun m => checkModel Γ m) =
    [[true, true, false, false]] := by
  decide +kernel

/-- **E13 on `t6`**: every stream entry carries one valuation that holds for the branch, gives
the instance, and certifies the returned model on the log's columns (the empty log with `[]`). -/
theorem t6_streamCert (k : Nat) {j n : Nat} {c : KicsLean.Candidate Cleap.Tests.N.L} {m : List Int}
    (h : (j, n, c) ∈ (KicsLean.searchIStages t6.ctx 5 (refSchedule fun _ => none) false t6.R.run
      (List.range k) KicsLean.IRounds.start).witnesses) (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : Cleap.Tests.N), c.answer.branch.Holds t6.ctx σ ∧
      Instance σ c.answer.value v ∧ KicsLean.BranchTerm.semA σ (t6.R.run n KicsLean.Supply.root) = .value v ∧
      KicsLean.ModelCert σ c.answer.branch.log.cols m ∧ (c.answer.branch.log.isEmpty = true → m = []) :=
  KicsLean.searchIStages_cert t6.ctx 5 _ false t6.R.run t6.good t6.typed _ h hl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.T6Run.t6_q26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_q26
/-- info: 'Cleap.Bridge.T6Run.t6_q26_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_q26_stop
/-- info: 'Cleap.Bridge.T6Run.t6M2_not_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6M2_not_covered

end Cleap.Bridge.T6Run
