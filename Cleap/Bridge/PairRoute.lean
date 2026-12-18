import Cleap.Bridge.PairLetF
import Cleap.Bridge.OpenPaired
import KicsLean.Derive

/-!
# Cleap.Bridge.PairRoute: the route from a pairing to the claims, below the examples (step V5.1)

doc/TASK-V5.md V5.1; Fable's ruling on V5.1 (option (a)). The lemmas a generated route needs, moved
here from the modules of the queries they were first proved for, unchanged in statement:

* `suppEnv_get` (from `LetFuelCall`), `enc_ofVal` (from `T6Run`), `value_toRef` (from `B4Tests`);
* the completeness rules `CmpF.choice`, `CmpF.atom`, `Cmp.letVar` and the coverage route
  `covered_of_cmpF` (from `S5Guard`, step S5.5);
* **G1** `sourceSound_of_snd` (from `B4Tests`, as `sound_of_snd`): source soundness of a number
  query from the soundness half of its pairing, goodness and typing.

This module imports no module that defines a query of a record (`LetFuelCall`, `S5Call5`,
`S5Guard`, `S5Evidence`, `T6Run`, `B4Tests`, `CallReading`, `PairGenReg`); the test I2
(`Cleap/Bridge/PairRouteClient.lean`) checks it. The pairing theory below it still imports modules
of the test tree that define fixture queries (REPORT-V5, finding on layering).
-/

namespace Cleap.Bridge.PairRoute

open KicsLean (Valuation Coherent ID Instance roundI choose Program Supply Completes TermTyping
  BranchTerm TypingCtx)
open Cleap.Source (Obs Val Derives Total Tm Env Var Ctx linVal)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface (val gn)
open Cleap.Bridge.PVal (pval pval_choice_some btrue btrue_iff pval_ensureL caseL)
open Cleap.Bridge.PairComplete
open Cleap.Bridge.PairSound (Snd relOf linVal_opsVal test_relOf)
open Cleap.Bridge.PairCompleteF (CmpF answersA_completeF Cmp.toF)

/-! ## Environments and the encoding -/

section Env

variable {R : List (List Nat)}

theorem suppEnv_get : ∀ {Γ : Cleap.Source.Ctx} {τ : TEnv Γ}, SuppEnv R τ → ∀ x : Var Γ .nat,
    Supp R (τ.get x)
  | _, .cons _ _, h, .here => h.1
  | _, .cons _ _, h, .there x => suppEnv_get h.2 x

end Env

/-- The registered encoding of numbers reads `ofVal b` as the numeral `b`. -/
theorem enc_ofVal : ∀ b : Nat,
    (Cleap.Bridge.Faithful.enc (Cleap.Tests.N.L.ofVal b) : Cleap.Source.Val .nat) =
      Cleap.Source.Val.ofNat b
  | 0 => rfl
  | b + 1 => congrArg Cleap.Source.Val.succ (enc_ofVal b)

/-- A joint value of a lifted number run is the numeral of its reference run. -/
theorem value_toRef {σ : Valuation} {t : Cleap.Tests.N.L} {w : N}
    (h : BranchTerm.semA σ t = .value w) :
    ∃ b, KicsLean.N.L.semA σ t.toRef = .value b ∧ w = Cleap.Tests.N.L.ofVal b := by
  change (BranchTerm.semA σ t.toRef).map _ = _ at h
  obtain ⟨b, hb, he⟩ := KicsLean.Transport.Sem.map_eq_value h
  exact ⟨b, hb, he.symm⟩

/-! ## Two completeness rules with fuel, and a `let` of a variable -/

section Rules

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-- **Choice, with fuel**: the choice's root is set to the side the source takes; that side's
family chooses the fuel. -/
theorem CmpF.choice {c : List Nat} (hS : S c = some .branch) (hc : c ∉ R) {e₁ e₂ : Tm Γ .nat}
    {A B : Nat → KicsLean.N.L} (h₁ : CmpF S (c :: R) τ e₁ A) (h₂ : CmpF S (c :: R) τ e₂ B) :
    CmpF S R τ (.choice e₁ e₂) fun n => Cleap.choice2 (.prog c) (fun _ => A n) (fun _ => B n) := by
  intro hτ r ρ v hr hρ h
  have side : ∀ (k : Nat), k < 2 → ∀ (e' : Tm Γ .nat) (T : Nat → KicsLean.N.L),
      (∀ n σ, choose σ (.prog c) [0, 0] = some k →
        pval σ (Cleap.choice2 (.prog c) (fun _ => A n) (fun _ => B n)) = pval σ (T n)) →
      CmpF S (c :: R) τ e' T → Derives ρ e' v →
      ∃ n r', RootsOK S r' ∧ AgreeOn R r r' ∧
        v ⊑ pval (val r') (Cleap.choice2 (.prog c) (fun _ => A n) (fun _ => B n)) := by
    intro k hk2 e' T hsel hk hd
    let r₀ := upd r c (.app k [])
    have ha₀ : AgreeOn R r r₀ := upd_agree hc r _
    have hρ₀ : Env.Le ρ (envOf (val r₀) τ) := by rw [← envOf_agree ha₀ hτ]; exact hρ
    obtain ⟨n, r₁, hr₁, ha₁, hle⟩ := hk (hτ.mono_cons c) r₀ ρ v (hr.upd_branch hS _) hρ₀ hd
    refine ⟨n, r₁, hr₁, ha₀.trans ha₁.cons_right, ?_⟩
    have hcr : val r₁ (.prog c) = .app k [] :=
      (ha₁ c (List.mem_cons_self ..)).symm.trans (upd_self r c _)
    rw [hsel n _ (choose_app hk2 hcr)]; exact hle
  rcases Derives.choice_iff.mp h with h | h
  · exact side 0 (by decide) e₁ A (fun _ σ hch => pval_choice_some σ _ hch) h₁ h
  · exact side 1 (by decide) e₂ B (fun _ σ hch => pval_choice_some σ _ hch) h₂ h

/-- **Atom guard, with fuel**: the body's family chooses the fuel; the guard is read at it. -/
theorem CmpF.atom {rel : Cleap.Source.Rel} {ts : List (Int × Var Γ .nat)} {k : Int}
    {e : Tm Γ .nat} {s : KicsLean.Supply} {T : Nat → KicsLean.N.L} (he : CmpF S R τ e T) :
    CmpF S R τ (.guard (.atom rel ts k) e)
      fun n => KicsLean.ensure.L n (KicsLean.linAtom s (relOf rel) (opsOf τ ts) k) (T n) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.guard_iff.mp h with rfl | ⟨hc, hv⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  rcases Derives.atom_iff.mp hc with hb | ⟨-, s', hs, ht⟩
  · exact nomatch hb
  obtain ⟨n, r', hr', ha, hle⟩ := he hτ r ρ v hr hρ hv
  refine ⟨n, r', hr', ha, ?_⟩
  have hl : linVal (envOf (val r') τ) ts = some s' := by
    rw [← envOf_agree ha hτ]; exact Cleap.Source.linVal_le hρ hs
  rw [linVal_opsVal (opsRel_opsOf (val r') τ ts)] at hl
  have hb : btrue (val r') (KicsLean.linAtom s (relOf rel) (opsOf τ ts) k) = true :=
    (btrue_iff _ _).mpr ((KicsLean.linAtom_semA _ s _ _ k true).mpr
      ⟨rfl, s', hl, by rw [← test_relOf]; exact ht⟩)
  rw [pval_ensureL _ n (T n) (KicsLean.linAtom_holeFree _ _ _ _), if_pos hb]
  exact hle

/-- **Let of a variable**: the bound term is the variable's, which the environment's support
covers, so no support premise is needed. -/
theorem Cmp.letVar (x : Var Γ .nat) {e₂ : Tm (.nat :: Γ) .nat} {t₂ : KicsLean.N.L}
    (h₂ : Cmp S R (.cons (τ.get x) τ) e₂ t₂) : Cmp S R τ (.let_ (.var x) e₂) t₂ := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, hu, hv⟩ := Derives.let_iff.mp h
  have hle₁ : u ⊑ pval (val r) (τ.get x) := by
    rw [← envOf_get]; exact (Derives.var_iff.mp hu).trans (hρ _ x)
  exact h₂ ⟨suppEnv_get hτ x, hτ⟩ r _ v hr (Env.Le.cons hle₁ hρ) hv

end Rules

/-! ## The route: completeness and the generated evidence give coverage -/

/-- **Coverage from completeness.** For a generated number query `P` whose runs are
`CmpF`-related to `e`: goodness, typing, key consistency and legality at every fuel, and a
branching bound, give coverage of every observation of `e` at the reference schedule with **any**
closer (step K4, L8): so at the default schedule (`refSchedule intervalCloser`) and at the named
control `noCloserSchedule`. -/
theorem covered_of_cmpF {S : KicsLean.TypingCtx} {e : Tm [] .nat}
    {closer : List KicsLean.Linear.Atom → Option KicsLean.Linear.Comb} (P : KicsLean.Refining N.L)
    (hc : CmpF S [] .nil e fun n => (P.run n KicsLean.Supply.root).toRef) (hS : NatOnly S)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n KicsLean.Supply.root))
    (ht : ∀ n, KicsLean.TermTyping.Typed S (P.run n KicsLean.Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n KicsLean.Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n KicsLean.Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n KicsLean.Supply.root) A) :
    Cleap.Bridge.Covered S (KicsLean.refSchedule closer) e Cleap.Bridge.scalarView P.run := by
  intro v hv
  obtain ⟨b, rfl⟩ := Cleap.Source.Total.exists_ofNat hv.1
  obtain ⟨n, σ, hσ, hw, hs⟩ := answersA_completeF (P := fun n s => (P.run n s).toRef) hc hS hv
  have hs' : KicsLean.BranchTerm.semA σ (P.run n KicsLean.Supply.root) =
      .value (N.L.ofVal b) := by
    show (KicsLean.BranchTerm.semA σ (P.run n KicsLean.Supply.root).toRef).map _ = _
    have h' : KicsLean.BranchTerm.semA σ (P.run n KicsLean.Supply.root).toRef = .value b := hs
    rw [h']
    rfl
  obtain ⟨d, br, t, hD, hI⟩ := KicsLean.derivation_of_semA_legal (hG n) (ht n) (hK n σ)
    (KicsLean.LegalS.refsLegal (hL n)) hσ hw hs'
  exact Cleap.Bridge.coversObs_of_derivation (β := N) S closer P hG ht
    (fun m _ => hA m) hD hI (by show some _ = some _; rw [enc_ofVal])

/-! ## G1: soundness of the pairing gives source soundness -/

/-- Source soundness of a number query from the soundness direction of its pairing. -/
theorem sourceSound_of_snd {S : TypingCtx} {e : Tm [] .nat} {P : Program Cleap.Tests.N.L}
    (hG : ∀ n, KicsLean.Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P n Supply.root).toRef) :
    Cleap.Bridge.SourceSound S e Cleap.Bridge.scalarView P :=
  Cleap.Bridge.SourceSound.of_semA hG ht fun n σ w v hc hw h hv => by
    obtain ⟨b, hb, rfl⟩ := value_toRef h
    cases hv
    rw [enc_ofVal]
    exact Cleap.Bridge.PairSound.answersA_sound (P := fun n s => (P n s).toRef)
      (fun n σ hc => hs n σ hc) S ⟨n, σ, hc, hw, hb⟩

/-! ## V5.3: the three bridges and the joint pairing (J4, J5)

Each bridge takes only its own evidence (J4): source soundness from the soundness half, goodness
and typing (G1, above); coverage from the completeness half and the five discovery families;
certification from goodness and typing (`Cleap.Bridge.Certified.of_good_typed`). `Correct` is the
three together. The pairing statement (J5) is the joint relation `SourceLevelA`, from
`paired_ofF`, transported through the lift (`toRef`) and the registered encoding. -/

/-- **Coverage at the default schedule** from the completeness half (`covered_of_cmpF` at the
interval closer). -/
theorem covered_of_pairing {S : KicsLean.TypingCtx} {e : Tm [] .nat} (P : KicsLean.Refining N.L)
    (hc : CmpF S [] .nil e fun n => (P.run n KicsLean.Supply.root).toRef) (hS : NatOnly S)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n KicsLean.Supply.root))
    (ht : ∀ n, KicsLean.TermTyping.Typed S (P.run n KicsLean.Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n KicsLean.Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n KicsLean.Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n KicsLean.Supply.root) A) :
    Cleap.Bridge.Covered S Cleap.Bridge.defaultSchedule e Cleap.Bridge.scalarView P.run :=
  covered_of_cmpF P hc hS hG ht hK hL hA

/-- **Correctness from the three claims** (Z3): the conjunction, built directly (step B5's
assembler had not landed when step V5 was built). -/
theorem correct_of_claims {S : KicsLean.TypingCtx} {e : Tm [] .nat} {P : Program N.L}
    (hc : Cleap.Bridge.Certified S P) (hs : Cleap.Bridge.SourceSound S e Cleap.Bridge.scalarView P)
    (hv : Cleap.Bridge.Covered S Cleap.Bridge.defaultSchedule e Cleap.Bridge.scalarView P) :
    Cleap.Bridge.Correct S Cleap.Bridge.defaultSchedule e Cleap.Bridge.scalarView P :=
  ⟨hc, hs, hv⟩

/-- **The joint pairing at the lifted type** (J5, G3): from the two halves (`paired_ofF`, over the
reference run `toRef ∘ P`), transported through the lift and the registered encoding. It is the
joint relation `answersA`; the binding reading is not reached here. -/
theorem sourceLevelA_of_halves {S : KicsLean.TypingCtx} {e : Tm [] .nat} (P : Program N.L)
    (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P n Supply.root).toRef)
    (hc : CmpF S [] .nil e fun n => (P n Supply.root).toRef) (hS : NatOnly S) :
    Cleap.Bridge.SourceLevelA S e Cleap.Bridge.Faithful.enc P := by
  have he : ∀ m, Cleap.Bridge.Faithful.enc (N.L.valIso.fwd m) =
      Cleap.Bridge.AtomPaired.encNat m := fun m => (enc_ofVal m).trans (encNat_eq m).symm
  have h := Cleap.Bridge.PairCompleteF.paired_ofF (P := fun n s => (P n s).toRef) hs hc hS
  intro b
  refine Iff.trans ?_ (KicsLean.Transport.answersA_iff N.L.refIso N.L.valIso S P b).symm
  constructor
  · intro ho
    refine ⟨N.L.toVal b, (h _).mp ?_, N.L.valIso.fwd_bwd b⟩
    rw [← he]; exact (N.L.valIso.fwd_bwd b).symm ▸ ho
  · rintro ⟨v', hv', rfl⟩
    rw [he]; exact (h v').mpr hv'

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.PairRoute.covered_of_cmpF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covered_of_cmpF
/-- info: 'Cleap.Bridge.PairRoute.sourceSound_of_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sourceSound_of_snd
/-- info: 'Cleap.Bridge.PairRoute.sourceLevelA_of_halves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sourceLevelA_of_halves

end Cleap.Bridge.PairRoute
