import Cleap.Bridge.T6Joint
import Cleap.Bridge.PairRoute
import KicsLean.Derive
import KicsLean.StoreBuilt
import Cleap.Bridge.OpenPaired
import Cleap.Meta.Capability

/-!
# Cleap.Bridge.T6Run: Q26 for `t6` (step S4, Q2: E10, E11)

doc/TASK-S4.md Q2. From a source observation of `t6`'s pair-valued reading (`t6pS`, P1.4) to a run
of the reference schedule, with every premise discharged and nothing taken from a search (T9):

1. **The valuation, from the source side**: the pairing `t6_joint_paired` (completeness: a source
   observation `(a, b)` gives fuel, a coherent well-typed valuation `σ` with `x ↦ a`, and `t6`'s
   joint meaning `b` under `σ`). `t6`'s meaning does not depend on the fuel (`t6_semA`), so the
   same `σ` gives `b` at fuel 0.
2. **The path, by T8** (`derivation_of_semA`, E9): goodness and typing generated (`t6.good`,
   `t6.typed`); pathwise key consistency generated at every fuel (`t6.keyCons`, step S5.2, C3;
   `t6_keysOK` stays as a sufficient check, unused); references from the generated legality
   `t6.legal` (`derivation_of_semA_legal`, `LegalS.refsLegal`), which covers `=:=` by the
   bind-guard rule since step S7.3 (Z7); the fuel-0 check `t6_rootOK` of step S4 is gone.
   `DemandBound` for the lifted type emitted
   by transport (`Cleap.Tests.N.L.instDemandBound`, step S5.3).
3. **The run**: `run_witnessed_any` with the generated bound `t6.bbranching` (E10), and
   `run_stream_stop_any` for stopping on (E11). The log premise is gone (T11 covers the empty log).

`t6_q26` (E10) states the coverage with the observed first coordinate explicit (T10): the
candidate's branch holds under `σ`, `σ` decodes `x` to `a`, and the candidate's value has `b` as an
instance under `σ`. Nothing says the witness's model is `(a, b)`.
-/

namespace Cleap.Bridge.T6Run

open Cleap.Bridge.PairRoute (enc_ofVal)

open KicsLean (Valuation Coherent ID Branch JDerivation Instance roundI refSchedule DemandBound
  KeyCons KeysOK)
open Cleap.Bridge.PairUnifyGen
open Cleap.Bridge.T6Joint
open Cleap.Bridge.AtomPairedGen (s₀)

/-- `t6`'s guards at fuel 0 reuse no key with another payload (a sufficient check, kept; the run
theorems use the generated `t6.keyCons`). -/
theorem t6_keysOK : KeysOK (KicsLean.N.L.guards (t6.L 0 s₀).toRef) = true := by
  decide +kernel

theorem t6_keyCons (σ : Valuation) : KeyCons (β := Cleap.Tests.N) σ (t6.L 0 s₀) :=
  t6.keyCons 0 σ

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
  obtain ⟨d, br, v, hD, hI⟩ := KicsLean.derivation_of_semA_legal (t6.good 0)
    (t6.typed 0) (t6_keyCons σ) (KicsLean.LegalS.refsLegal (t6.legal 0)) hc hw hv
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
    (KicsLean.Linear.exactStore t6.ctx c.answer.branch.map c.answer.branch.clog.cols).map fun E =>
      E.atoms ++ c.answer.branch.clog.toAtoms)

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

/-! ## Step B3: the two claims of `t6`, registered (M1, M2), and the direct exclusion (M4)

doc/TASK-B3.md. **M1**: certification, from the generated goodness and typing, through the
universal theorem `Cleap.Bridge.Certified.of_good_typed`. **M2**: coverage of every observation of
the supplied specification `t6pS` (a pair: `x` and the answer, N4), viewed by `t6View`, which reads
`x` off the valuation and the answer off the instance. Its evidence is S4's hand evidence
(`t6_derivation`, the joint pairing, the key and root checks, `DemandBound` by transport) beside
the generated goodness, typing and branching bound. **M4**: the pair `(2, 0)` is shown by no
candidate at any stage of any schedule. -/

/-- **The view of `t6pS`** (N4): an instance `w` of the answer, under `σ`, is the observation
`(σ x, w)`. -/
def t6View (σ : Valuation) (w : Cleap.Tests.N) : Option (Cleap.Source.Val (.pair .nat .nat)) :=
  (KicsLean.N.L.decode (σ xId)).map fun a => .pair (Cleap.Source.Val.ofNat a) (Cleap.Bridge.Faithful.enc w)

/-! ## Step B4: the laws of `t6View` (T6), source soundness (T2), and two bad views (T7)

doc/TASK-B4.md B4.4. `t6View` reads the answer off the instance and `x` off the valuation; its laws
(Z6, Z7) are stated about `t6`'s program, so a view that reads another root fails a theorem. -/

/-- The answer coordinate of an observation of `t6pS`. -/
def t6Out : Cleap.Source.Val (.pair .nat .nat) → Cleap.Source.Val .nat
  | .pair _ y => y
  | .bot => .bot

/-- A joint value of `t6`'s lifted run is the numeral of its reference run. -/
theorem t6_value {σ : Valuation} {n : Nat} {w : Cleap.Tests.N}
    (h : KicsLean.BranchTerm.semA σ (t6.L n s₀) = .value w) :
    ∃ b, KicsLean.N.L.semA σ (t6.L n s₀).toRef = .value b ∧ w = Cleap.Tests.N.L.ofVal b := by
  change (KicsLean.BranchTerm.semA σ (t6.L _ s₀).toRef).map _ = _ at h
  obtain ⟨b, hb, he⟩ := KicsLean.Transport.Sem.map_eq_value h
  exact ⟨b, hb, he.symm⟩

/-- **T6, the laws of `t6View`** against `t6pS` and `source% t6`: projection on the answer,
anchoring by `t6`'s joint relation (`t6_joint_paired`), and correspondence (`t6p_obs`, `t6_obs`). -/
@[logic_view t6]
theorem t6_viewLaws : Cleap.Bridge.ViewLaws t6.ctx t6.L t6View t6pS (source% t6) t6Out where
  projection σ w v h := by
    simp only [t6View] at h
    cases hx : KicsLean.N.L.decode (σ xId) with
    | none => simp [hx] at h
    | some a => simp only [hx, Option.map_some, Option.some.injEq] at h; subst h; rfl
  anchored n σ w v hc hwt h hv := by
    obtain ⟨b, hb, rfl⟩ := t6_value h
    simp only [t6View] at hv
    cases hx : KicsLean.N.L.decode (σ xId) with
    | none => simp [hx] at hv
    | some a =>
      simp only [hx, Option.map_some, Option.some.injEq] at hv
      subst hv
      rw [enc_ofVal]
      exact (t6_joint_paired a b).mp ⟨n, σ, hc, hwt, hb, hx⟩
  project v hv := by
    rcases (t6p_obs v).mp hv with rfl | rfl
    · exact t6_obs (b := 0) (by decide)
    · exact t6_obs (b := 1) (by decide)

/-- **T6, `t6pS` is a lossless enrichment**: every observation of `source% t6` is the answer of
one of `t6pS`. -/
@[logic_view t6]
theorem t6_lossless : Cleap.Bridge.Lossless t6pS (source% t6) t6Out := by
  intro w hw
  obtain ⟨b, rfl⟩ := hw.1.exists_ofNat
  have hb := t6_obs_le hw
  refine ⟨P (b + 1) b, (t6p_obs _).mpr ?_, rfl⟩
  match b, hb with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl

/-- **T2, source soundness of `t6`**: from the view's laws, with the generated goodness and typing
(soundness of the search). -/
@[logic_capability t6 sound]
theorem t6_sound : Cleap.Bridge.SourceSound t6.ctx t6pS t6View t6.L :=
  t6_viewLaws.sourceSound t6.good t6.typed

/-- **T7, a degenerate view**: the constant `(1, 0)` fails projection. -/
theorem constView_not_projection :
    ¬ ∀ (σ : Valuation) (w : Cleap.Tests.N) (v : Cleap.Source.Val (.pair .nat .nat)),
      (fun (_ : Valuation) (_ : Cleap.Tests.N) => some (P 1 0)) σ w = some v →
        t6Out v = Cleap.Bridge.Faithful.enc w := by
  intro h
  have := h (σxy 1 0) (Cleap.Tests.N.L.ofVal 1) (P 1 0) rfl
  rw [enc_ofVal] at this
  exact absurd (Cleap.Source.Val.ofNat_injective this) (by decide)

/-- A root `t6` never allocates. -/
abbrev spareId : ID := Cleap.Supply.idAt 7 s₀

/-- A view that reads `x`'s coordinate off a spare root. -/
def spareView (σ : Valuation) (w : Cleap.Tests.N) : Option (Cleap.Source.Val (.pair .nat .nat)) :=
  (KicsLean.N.L.decode (σ spareId)).map fun a => .pair (Cleap.Source.Val.ofNat a) (Cleap.Bridge.Faithful.enc w)

/-- **T7, a view that reads a spare root** fails anchoring: under `x = 1`, `y = 0` (spare root 0),
`t6` gives `0`, and the view reads `(0, 0)`, which `t6pS` doesn't observe. -/
theorem spareView_not_anchored :
    ¬ ∀ n σ (w : Cleap.Tests.N) v, Coherent σ → KicsLean.WellTypedValuation t6.ctx σ →
      KicsLean.BranchTerm.semA σ (t6.L n KicsLean.Supply.root) = .value w → spareView σ w = some v →
        Cleap.Source.Obs t6pS v := by
  intro h
  have hs : KicsLean.N.L.semA (σxy 1 0) (t6.L 0 s₀).toRef = .value 0 :=
    (t6_semA (σxy_coherent 1 0) 0 0).mpr ⟨rfl, decode_numG 0, by decide⟩
  have hv : KicsLean.BranchTerm.semA (σxy 1 0) (t6.L 0 KicsLean.Supply.root) =
      .value (Cleap.Tests.N.L.ofVal 0) := by
    show (KicsLean.BranchTerm.semA (σxy 1 0) (t6.L 0 s₀).toRef).map _ = _
    have h' : KicsLean.BranchTerm.semA (σxy 1 0) (t6.L 0 s₀).toRef = .value 0 := hs
    rw [h']; rfl
  have ho := h 0 (σxy 1 0) _ (P 0 0) (σxy_coherent 1 0) (σxy_wellTyped t6_ctx_nat 1 0) hv rfl
  rcases (t6p_obs _).mp ho with e | e <;> simp only [P, Cleap.Source.Val.pair.injEq] at e
  · exact absurd (Cleap.Source.Val.ofNat_injective e.1) (by decide : (0 : Nat) ≠ 1)
  · exact absurd (Cleap.Source.Val.ofNat_injective e.2) (by decide : (0 : Nat) ≠ 1)

/-- **M1, `t6` certified**: from the generated `t6.good` and `t6.typed`. -/
@[logic_capability t6 certified]
theorem t6_certified : Cleap.Bridge.Certified t6.ctx t6.L :=
  Cleap.Bridge.Certified.of_good_typed t6.good t6.typed

/-- **M2, `t6` covered for every observation of `t6pS`**, at the default schedule: S4's route
(`t6_derivation`) through `Cleap.Bridge.coversObs_of_derivation`. -/
@[logic_capability t6 covered]
theorem t6_covered : Cleap.Bridge.Covered t6.ctx Cleap.Bridge.defaultSchedule t6pS t6View t6.L := by
  intro v hv
  have hv' := hv
  rcases (t6p_obs v).mp hv with rfl | rfl <;>
  · obtain ⟨σ, _, ha, d, br, t, hD, hI⟩ := t6_derivation hv'
    exact Cleap.Bridge.coversObs_of_derivation (β := Cleap.Tests.N) t6.ctx KicsLean.Linear.intervalCloser t6.R
      t6.good t6.typed (fun m _ => t6.bbranching m) hD hI
      (by simp only [t6View, ha, Option.map_some, enc_ofVal])

/-! ## Step B5: `t6View` is defined (H4), and `t6` is correct for the reader's relation (H5)

doc/TASK-B5.md B5.1. The view reads `x` off the valuation; a successful joint value of `t6` makes
`x` the successor of `y`'s numeral (`t6_semA`), so decoding the number root succeeds. -/

/-- **H4, `t6View` is defined**: decoding the typed number root `x`. -/
theorem t6_defined : Cleap.Bridge.ViewDefined t6.ctx t6.L t6View := by
  intro n σ w hc _ h
  obtain ⟨b, hb, rfl⟩ := t6_value h
  obtain ⟨hx, hy, _⟩ := (t6_semA hc n b).mp hb
  have hd : KicsLean.N.L.decode (σ xId) = some (b + 1) := by
    rw [hx]
    show (KicsLean.N.L.decode (σ yId)).map (· + 1) = _
    rw [hy]; rfl
  exact ⟨_, by simp only [t6View, hd, Option.map_some]; rfl⟩

attribute [logic_view t6] t6_defined

/-- **Y4, `t6pS` is inhabited**: both of its observations, listed. -/
@[logic_view t6]
theorem t6_spec_positives : Cleap.Bridge.SpecPositives t6pS [P 1 0, P 2 1] := by
  refine ⟨by simp, fun v hv => (t6p_obs v).mpr ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
  exact hv

/-- **H5, `t6` correct for the reader's relation**: its supplied claims (M1, T2, M2) through the two
transfers (H2 with `t6_lossless`, H3 with `t6_defined`). -/
theorem t6_correct_reader : Cleap.Bridge.Correct t6.ctx Cleap.Bridge.defaultSchedule (source% t6)
    Cleap.Bridge.scalarView t6.L :=
  (Cleap.Bridge.Correct.of_claims t6_certified t6_sound t6_covered).toReader t6_viewLaws t6_lossless
    t6_defined t6.good t6.typed

/-- **M4, the direct exclusion**: no candidate of `t6`, at any index of any schedule and any fee
slice, holds under a valuation that decodes `x` to `2` and has `0` as an instance (soundness of
the search and `t6_joint`: `t6`'s joint relation is `(1, 0)` and `(2, 1)`). -/
theorem t6_not_covered_20 (slice : Nat) (sch : KicsLean.ISchedule) (j : Nat) {σ : Valuation}
    (hx : KicsLean.N.L.decode (σ xId) = some 2) {c : KicsLean.Candidate Cleap.Tests.N.L}
    (hc : c ∈ (roundI t6.ctx slice sch t6.R.run j).candidates)
    (hH : c.answer.branch.Holds t6.ctx σ) :
    ¬ Instance σ c.answer.value (Cleap.Tests.N.L.ofVal 0) := by
  intro hI
  have hs := KicsLean.searchP_sound (β := Cleap.Tests.N) _ (t6.good _) (t6.typed _) hc hH hI
  change (KicsLean.BranchTerm.semA σ (t6.L _ s₀).toRef).map _ = _ at hs
  obtain ⟨w, hw, he⟩ := KicsLean.Transport.Sem.map_eq_value hs
  have h0 : w = 0 := by
    have := congrArg Cleap.Tests.N.L.valIso.bwd he
    rw [Cleap.Tests.N.L.valIso.bwd_fwd] at this
    rw [this]; rfl
  subst h0
  rcases (t6_joint 2 0).mp ⟨_, σ, hH.coherent, hH.wellTyped, hw, hx⟩ with ⟨h, _⟩ | ⟨_, h⟩ <;>
    cases h

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.T6Run.t6_q26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_q26
/-- info: 'Cleap.Bridge.T6Run.t6_q26_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_q26_stop
/-- info: 'Cleap.Bridge.T6Run.t6M2_not_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6M2_not_covered
/-- info: 'Cleap.Bridge.T6Run.t6_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_certified
/-- info: 'Cleap.Bridge.T6Run.t6_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_covered
/-- info: 'Cleap.Bridge.T6Run.t6_not_covered_20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_not_covered_20
/-- info: 'Cleap.Bridge.T6Run.t6_viewLaws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_viewLaws
/-- info: 'Cleap.Bridge.T6Run.t6_lossless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_lossless
/-- info: 'Cleap.Bridge.T6Run.t6_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_sound
/-- info: 'Cleap.Bridge.T6Run.constView_not_projection' depends on axioms: [propext] -/
#guard_msgs in #print axioms constView_not_projection
/-- info: 'Cleap.Bridge.T6Run.spareView_not_anchored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spareView_not_anchored
/-- info: 'Cleap.Bridge.T6Run.t6_defined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_defined
/-- info: 'Cleap.Bridge.T6Run.t6_correct_reader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_correct_reader

/--
info: Cleap.Bridge.PairUnifyGen.t6: program Cleap.Bridge.PairUnifyGen.t6.L; typing context: generated (Cleap.Bridge.PairUnifyGen.t6.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): joint (`Cleap.Bridge.PairUnifyGen.t6.L` may post an atom)
  certified: Cleap.Bridge.T6Run.t6_certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.PairUnifyGen.t6.typed`, generated); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.T6Run.t6_certified]; generated: [Cleap.Bridge.PairUnifyGen.t6.good, Cleap.Bridge.PairUnifyGen.t6.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.PairUnifyGen.t6.good`, `Cleap.Bridge.PairUnifyGen.t6.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.PairUnifyGen.t6.typed`): propext + Quot.sound
  covered: Cleap.Bridge.T6Run.t6_covered; specification: supplied: t6pS, viewed by t6View; the reader's term beside it: Source.Tm.free.let_ (Source.Tm.free.let_ (((Source.Tm.var Source.Var.here.there).eq (Source.Tm.var Source.Var.here).succ).guard ((Source.Tm.atom Source.Rel.le [(Int.ofNat 1, Source.Var.here.there)] (Int.negSucc 1)).guard (Source.Tm.var Source.Var.here)))); view laws: Cleap.Bridge.T6Run.t6_viewLaws (projection, anchoring, correspondence); observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.T6Run.t6_covered, Cleap.Bridge.T6Joint.t6p_obs, Cleap.Bridge.T6Run.t6_derivation, Cleap.Bridge.T6Joint.t6_joint_paired, Cleap.Bridge.T6Joint.t6_semA, Cleap.Bridge.T6Run.t6_keyCons, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.T6Run.t6_viewLaws, Cleap.Bridge.T6Run.t6_value, Cleap.Bridge.PairUnifyGen.t6_obs]; generated: [Cleap.Bridge.PairUnifyGen.t6.R, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Bridge.PairUnifyGen.t6.good, Cleap.Bridge.PairUnifyGen.t6.typed, Cleap.Bridge.PairUnifyGen.t6.bbranching, Cleap.Tests.N.L.instLegalProbe, Cleap.Bridge.PairUnifyGen.t6.legal, Cleap.Bridge.PairUnifyGen.t6.keyCons]; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 8, reusable 1, by hand for the query 8 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.T6Run.t6_sound; specification: supplied: t6pS, viewed by t6View; the reader's term beside it: Source.Tm.free.let_ (Source.Tm.free.let_ (((Source.Tm.var Source.Var.here.there).eq (Source.Tm.var Source.Var.here).succ).guard ((Source.Tm.atom Source.Rel.le [(Int.ofNat 1, Source.Var.here.there)] (Int.negSucc 1)).guard (Source.Tm.var Source.Var.here)))); view laws: Cleap.Bridge.T6Run.t6_viewLaws (projection, anchoring, correspondence); candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.T6Run.t6_sound, Cleap.Bridge.T6Run.t6_viewLaws, Cleap.Bridge.T6Run.t6_value, Cleap.Bridge.T6Joint.t6_joint_paired, Cleap.Bridge.T6Joint.t6p_obs, Cleap.Bridge.PairUnifyGen.t6_obs, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.PairUnifyGen.t6.good, Cleap.Bridge.PairUnifyGen.t6.typed]; kind: an instance of the universal theorem `Cleap.Bridge.ViewLaws.sourceSound` at `Cleap.Bridge.T6Run.t6_viewLaws`, `Cleap.Bridge.PairUnifyGen.t6.good`, `Cleap.Bridge.PairUnifyGen.t6.typed`; direct premises (one application of `Cleap.Bridge.ViewLaws.sourceSound`): generated 2, schedule evidence 0, by hand 1; transitive: generated 2, reusable 1, by hand for the query 5 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  supplied specification: t6pS, viewed by t6View; output projection: t6Out; specification: inhabited: the observations [P 1 0, P 2 1] (`Cleap.Bridge.T6Run.t6_spec_positives`); projection: lossless: the converse (`Cleap.Bridge.T6Run.t6_lossless`); domain: total on represented instances (`Cleap.Bridge.T6Run.t6_defined`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.PairUnifyGen.t6` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.toReader (Cleap.Bridge.Correct.of_claims Cleap.Bridge.T6Run.t6_certified Cleap.Bridge.T6Run.t6_sound Cleap.Bridge.T6Run.t6_covered) Cleap.Bridge.T6Run.t6_viewLaws Cleap.Bridge.T6Run.t6_lossless Cleap.Bridge.T6Run.t6_defined Cleap.Bridge.PairUnifyGen.t6.good Cleap.Bridge.PairUnifyGen.t6.typed; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record t6
/--
info: Cleap.Bridge.PairUnifyGen.t6:
  certified: proved by Cleap.Bridge.T6Run.t6_certified (registered); typed certification: the conjunction with typing (`Cleap.Bridge.PairUnifyGen.t6.typed`, generated)
  covered: proved by Cleap.Bridge.T6Run.t6_covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: supplied; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: proved by Cleap.Bridge.T6Run.t6_sound (registered); every schedule; specification: supplied
  supplied specification: t6pS, viewed by t6View; output projection: t6Out; specification: inhabited: the observations [P 1 0, P 2 1] (`Cleap.Bridge.T6Run.t6_spec_positives`); projection: lossless: the converse (`Cleap.Bridge.T6Run.t6_lossless`); domain: total on represented instances (`Cleap.Bridge.T6Run.t6_defined`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
  correct: correct for the reader's relation (`source% Cleap.Bridge.PairUnifyGen.t6` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule
-/
#guard_msgs in
#logic_claims t6

/-- A converse registered after the claims: since step B6 (Y7) the claims don't copy the converse,
which is read at use, so a late converse is accepted into an empty slot; here the slot already holds
`t6_lossless`, so a second one must say what it replaces (step B5's slot rule). -/
theorem t6_lossless_late : Cleap.Bridge.Lossless t6pS (source% t6) t6Out := t6_lossless

/--
error: logic: the slot `converse` of `Cleap.Bridge.PairUnifyGen.t6` is already filled by `Cleap.Bridge.T6Run.t6_lossless`; a second registration must say which it replaces (`replaces Cleap.Bridge.T6Run.t6_lossless`, Y6 of doc/TASK-B5.md)
-/
#guard_msgs in
attribute [logic_view t6] t6_lossless_late

end Cleap.Bridge.T6Run
