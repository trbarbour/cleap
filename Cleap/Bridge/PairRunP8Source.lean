import Cleap.Bridge.PairRunP8

/-!
# Cleap.Bridge.PairRunP8Source: source soundness and coverage of `constrainedPair` (step P8.6)

doc/TASK-P8.md G8, M6, M7. Three statements about `constrainedPair`, each on its own (M6): the
existence of one model at a leaf (`cp_witnessed_model`, `i4_three`), **source soundness** (every
represented instance of every candidate is an observation) and **coverage** (every observation is
eventually represented). A model with both fields equal to three shows nothing about every
represented instance: source soundness quantifies over all of them.

The specification is the source term `cpS`: an unknown `x`, the atom `x ≥ 1`, then the pair
`(x, x)`. Its observations are the pairs `(n, n)` with `n ≥ 1` (`cpS_obs`). The view is the scalar
view through the registered pair encoding (step P7, `instFaithfulProd` of the numbers'
`instFaithfulNNat`); no encoding is written here (M7).

* **Source soundness** from the meaning (`SourceSound.of_semA`, with `cp_semA`).
* **Coverage** from a derivation (`coversObs_of_derivation'`). Step P8 wrote the derivation by hand
  (root, post `x ≥ 1`, leaf; `cp_derivation`, kept as a regression), because the generic one
  (`derivation_of_semA`) needs `DemandBound` for pairs. Since step P10 the owner gives it
  (`Cleap.Std.ProdDemand`), and `cp_covered_semA`, `cp_correct_semA` use the generic derivation.
  The other premises are the owner's: `LawfulBProbe` and `LawfulAlts` for pairs (step P8.2), the
  order of step P3.
-/

namespace Cleap.Bridge.PairRunP8

open KicsLean Cleap.Bridge Cleap.Source
open Cleap.Tests.AtomSurface (gn val)

/-- **The specification**: an unknown `x`, `x ≥ 1` (`-x + 1 ≤ 0`), then `(x, x)`. -/
def cpS : Tm [] (.pair .nat .nat) :=
  .let_ .free (.guard (.atom .le [(-1, .here)] 1) (.pair (.var .here) (.var .here)))

/-- The observations of `cpS`: the pairs `(n, n)` with `n ≥ 1`. -/
theorem cpS_obs (v : Val (.pair .nat .nat)) :
    Obs cpS v ↔ ∃ n, 1 ≤ n ∧ v = .pair (Val.ofNat n) (Val.ofNat n) := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, hb⟩ := Derives.let_iff.mp h
    rcases Derives.guard_iff.mp hb with h | ⟨ha, hv⟩
    · exact absurd h ht.ne_bot
    · obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
      simp only [linVal, Env.get] at hs
      cases hu : u.num? with
      | none => rw [hu] at hs; cases hs
      | some n =>
        rw [hu] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        have hn : 1 ≤ n := by
          simp only [Rel.test, decide_eq_true_eq] at hr; omega
        have hu' := PairSound.eq_ofNat_of_num? hu
        rcases Derives.pair_iff.mp hv with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
        · exact absurd rfl ht.ne_bot
        · cases ht with
          | pair t₁ t₂ =>
            have e₁ := t₁.le_eq (Derives.var_iff.mp h₁)
            have e₂ := t₂.le_eq (Derives.var_iff.mp h₂)
            simp only [Env.get] at e₁ e₂
            exact ⟨n, hn, by rw [e₁, e₂, hu']⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨.pair (Total.ofNat n) (Total.ofNat n), .let_ (u := Val.ofNat n) .free (.guard ?_
      (.pair (.var (Le.refl _)) (.var (Le.refl _))))⟩
    refine .atom (s := -1 * n + 0) ?_ ?_
    · simp only [linVal, Env.get, PairSound.num?_ofNat]
    · simp only [Rel.test, decide_eq_true_eq]; omega

/-- The encoding of a represented pair `(k, k)`. -/
theorem enc_diag (k : Nat) :
    (Faithful.enc (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) : Val (.pair .nat .nat)) =
      .pair (Val.ofNat k) (Val.ofNat k) := by
  show Val.pair (Faithful.enc (Cleap.Tests.N.L.ofVal k)) (Faithful.enc (Cleap.Tests.N.L.ofVal k)) = _
  rw [PairRoute.enc_ofVal]

/-! ## Source soundness -/

/-- **G8, source soundness**, from the meaning: every candidate of every round of every schedule,
under every valuation that holds for its branch and every instance it represents, read through the
registered pair encoding, is an observation of `cpS`. -/
theorem cp_sourceSound : SourceSound ctxP cpS scalarView constrainedPair :=
  SourceSound.of_semA (fun _ => cp_good) (fun _ => cp_typed) fun _ σ b v _ _ h hv => by
    obtain ⟨k, -, hk, rfl⟩ := (cp_semA σ b).mp h
    simp only [scalarView, Option.some.injEq] at hv
    subst hv
    rw [enc_diag]
    exact (cpS_obs _).mpr ⟨k, hk, rfl⟩

/-! ## Coverage -/

/-- `x` is `k`; every other root is zero. -/
def σk (k : Nat) : Valuation := val fun p => if p = [0] then gn k else gn 0

theorem ctxP_data {p : List Nat} {s : TypeCode} (h : ctxP p = some (.data s)) : s = .nat := by
  simp only [ctxP] at h
  split at h
  · cases h; rfl
  · cases h

theorem typeCodeOf_ctxP : ∀ (i : ID) (s : TypeCode), typeCodeOf ctxP i = some s →
    s = .nat ∧ ∀ k, ∃ m, σk k i = gn m
  | .prog p, s, h => by
    have hd : ctxP p = some (.data s) := by
      revert h; simp only [typeCodeOf]; split
      · intro h; cases h; assumption
      · intro h; cases h
    obtain rfl := ctxP_data hd
    refine ⟨rfl, fun k => ?_⟩
    show ∃ m, (if p = [0] then gn k else gn 0) = gn m
    split
    · exact ⟨k, rfl⟩
    · exact ⟨0, rfl⟩
  | .arg t i, s, h => by
    rw [typeCodeOf_arg] at h
    cases hi : typeCodeOf ctxP i with
    | none => rw [hi] at h; cases h
    | some s0 =>
      rw [hi] at h
      obtain ⟨rfl, hm⟩ := typeCodeOf_ctxP i s0 hi
      cases t with
      | zero =>
        cases h
        refine ⟨rfl, fun k => ?_⟩
        obtain ⟨m, hm⟩ := hm k
        show ∃ m', ((σk k i).args[0]?).getD (gn 0) = gn m'
        rw [hm]
        cases m with
        | zero => exact ⟨0, rfl⟩
        | succ m => exact ⟨m, rfl⟩
      | succ t => cases h

theorem σk_wellTyped (k : Nat) : WellTypedValuation ctxP (σk k) := by
  intro i s h
  obtain ⟨rfl, hm⟩ := typeCodeOf_ctxP i s h
  obtain ⟨m, hm⟩ := hm k
  rw [hm]; exact AtomPaired.matchesTypeCode_gn m

theorem decode_gn : ∀ k, KicsLean.N.L.decode (gn k) = some k
  | 0 => rfl
  | k + 1 => by show (KicsLean.N.L.decode (gn k)).map (· + 1) = _; rw [decode_gn k]; rfl

theorem σk_x (k : Nat) : KicsLean.N.L.decode (σk k xI) = some k := decode_gn k

/-- The leaf holds under `σk k` for `k ≥ 1`. -/
theorem cpLeaf_holds {k : Nat} (hk : 1 ≤ k) : cpLeaf.Holds ctxP (σk k) where
  coherent := AtomPaired.coherent_val _
  wellTyped := σk_wellTyped k
  sat := fun _ h => nomatch h
  atoms := fun e he => by
    simp only [cpLeaf, List.mem_singleton] at he
    subst he
    exact ge1_truth_of (σk_x k) hk

/-- The program refines with fuel: it doesn't depend on it. -/
def cpR : Refining NP := ⟨constrainedPair, fun _ _ => ApproxRefl.refl _⟩

/-- **The derivation**, by hand: the root posts `x ≥ 1`, and at the leaf the probe is the pair of
the hole `x` twice. -/
theorem cp_derivation {k : Nat} (hk : 1 ≤ k) : JDerivation ctxP cpT (σk k) 1 cpLeaf diagX := by
  have hr : Branch.root.Holds ctxP (σk k) :=
    { coherent := AtomPaired.coherent_val _, wellTyped := σk_wellTyped k,
      sat := fun _ h => (nomatch h), atoms := fun _ h => (nomatch h) }
  refine ⟨.step (Branch.valid_root ctxP) hr ?_ (.nil cpLeaf_valid (cpLeaf_holds hk)), rfl⟩
  show cpLeaf ∈ bchildren ctxP Branch.root (BranchProbe.bprobe Branch.root cpT)
  rw [show bchildren ctxP Branch.root (BranchProbe.bprobe Branch.root cpT) = [cpLeaf] from rfl]
  exact List.mem_singleton_self _

/-- The bound of step P3, through `LawfulAlts` for pairs: at most two children per branch. -/
theorem cp_bbranching (m : Nat) : BBranching ctxP (cpR.run m Supply.root) 2 :=
  bbranching_of_aw ctxP (by decide) (Prod.L.AW.guard (Prod.L.AW.mk AltShape.hole AltShape.hole))

/-- **G8, coverage** at the default schedule: every observation `(n, n)`, `n ≥ 1`, is represented
in every late round and in every stopping run, under one valuation per fee slice. -/
theorem cp_covered : Covered ctxP defaultSchedule cpS scalarView constrainedPair := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := (cpS_obs v).mp hv
  have hI : Instance (σk k) diagX (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) := by
    have h : BranchTerm.semA (σk k) diagX = .value (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) :=
      (diag_semA _ _).mpr ⟨k, σk_x k, rfl⟩
    rwa [BranchTerm.noAtom_semA _ (Cleap.Std.ProdBranch.NoAtom.mk (BranchTerm.noAtom_hole _)
      (BranchTerm.noAtom_hole _))] at h
  exact coversObs_of_derivation' (n := 0) ctxP Linear.intervalCloser cpR (fun _ => cp_good)
    (fun _ => cp_typed) (fun m _ => cp_bbranching m) (cp_derivation hk) hI
    (by simp only [scalarView, enc_diag])

/-- **The three directions together** (derived, never registered): `constrainedPair` is correct
for `cpS` read through the registered pair encoding. -/
theorem cp_correct : Correct ctxP defaultSchedule cpS scalarView constrainedPair :=
  ⟨cp_certified, cp_sourceSound, cp_covered⟩

/-! ## The derivation from the joint meaning (step P10.2)

doc/TASK-P10.md P10.2, G2. With the product owner's `DemandBound` (`Cleap.Std.ProdDemand`) the
generic derivation (`derivation_of_semA`) applies to `cpT`: its two premises are about the σ-path's
posts, which here are the one guard `x ≥ 1` (`cp_posts`). Coverage is re-proved from it
(`cp_covered_semA`); the hand derivation (`cp_derivation`) stays as a regression, and both end at a
value with the instance `(k, k)` (`cp_derivations_agree`). -/

/-- The σ-path posts of `cpT`: the guard `x ≥ 1`, and nothing of the fields (holes post nothing). -/
theorem cp_posts (σ : Valuation) :
    DemandBound.posts (β := Cleap.Tests.N × Cleap.Tests.N) σ cpT = [(gA, ge1 xI)] := by
  show (gA, ge1 xI) :: (if (ge1 xI).truth σ then _ else []) = _
  split <;> rfl

theorem cp_keyCons (σ : Valuation) : KeyCons (β := Cleap.Tests.N × Cleap.Tests.N) σ cpT := by
  intro g a a' h h'
  rw [cp_posts] at h h'
  simp only [List.mem_singleton, Prod.mk.injEq] at h h'
  rw [h.2, h'.2]

theorem cp_rootRefs (σ : Valuation) : RootRefs (β := Cleap.Tests.N × Cleap.Tests.N) ctxP σ cpT := by
  intro e he
  rw [cp_posts, List.mem_singleton] at he
  subst he
  rfl

/-- **G2, the generic derivation**: for `k ≥ 1`, `derivation_of_semA` gives a joint derivation of
`cpT` under `σk k` whose value has `(k, k)` as an instance. -/
theorem cp_derivation_semA {k : Nat} (hk : 1 ≤ k) :
    ∃ d b a, JDerivation ctxP cpT (σk k) d b a ∧
      Instance (σk k) a (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) :=
  derivation_of_semA cp_good cp_typed (cp_keyCons _) (cp_rootRefs _) (AtomPaired.coherent_val _)
    (σk_wellTyped k) ((cp_semA _ _).mpr ⟨k, σk_x k, hk, rfl⟩)

/-- **G2, coverage from the generic derivation**: as `cp_covered`, with no derivation written. -/
theorem cp_covered_semA : Covered ctxP defaultSchedule cpS scalarView constrainedPair := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := (cpS_obs v).mp hv
  obtain ⟨d, b, a, hD, hI⟩ := cp_derivation_semA hk
  exact coversObs_of_derivation' (n := 0) ctxP Linear.intervalCloser cpR (fun _ => cp_good)
    (fun _ => cp_typed) (fun m _ => cp_bbranching m) hD hI (by simp only [scalarView, enc_diag])

/-- **G2, correctness from the generic derivation.** -/
theorem cp_correct_semA : Correct ctxP defaultSchedule cpS scalarView constrainedPair :=
  ⟨cp_certified, cp_sourceSound, cp_covered_semA⟩

/-- **G2, the two derivations agree in conclusion**: the hand derivation (`cp_derivation`, one
step to `cpLeaf` and the value `diagX`) and the generic one both end at a value with the instance
`(k, k)` under `σk k`. -/
theorem cp_derivations_agree {k : Nat} (hk : 1 ≤ k) :
    (JDerivation ctxP cpT (σk k) 1 cpLeaf diagX ∧
      Instance (σk k) diagX (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k)) ∧
    ∃ d b a, JDerivation ctxP cpT (σk k) d b a ∧
      Instance (σk k) a (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) := by
  refine ⟨⟨cp_derivation hk, ?_⟩, cp_derivation_semA hk⟩
  have h : BranchTerm.semA (σk k) diagX = .value (Cleap.Tests.N.L.ofVal k, Cleap.Tests.N.L.ofVal k) :=
    (diag_semA _ _).mpr ⟨k, σk_x k, rfl⟩
  rwa [BranchTerm.noAtom_semA _ (Cleap.Std.ProdBranch.NoAtom.mk (BranchTerm.noAtom_hole _)
    (BranchTerm.noAtom_hole _))] at h

end Cleap.Bridge.PairRunP8

/-! ## Axiom pins -/

/-- info: 'Cleap.Bridge.PairRunP8.cp_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairRunP8.cp_correct
/-- info: 'Cleap.Bridge.PairRunP8.cp_witnessed_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairRunP8.cp_witnessed_model
/-- info: 'Cleap.Bridge.PairRunP8.contra_no_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairRunP8.contra_no_witness
/-- info: 'Cleap.Bridge.PairRunP8.unify_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairRunP8.unify_witnessed
/-- info: 'Cleap.Bridge.PairRunP8.scope_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairRunP8.scope_certified
/-- info: 'Cleap.Bridge.PairRunP8.cp_correct_semA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairRunP8.cp_correct_semA
