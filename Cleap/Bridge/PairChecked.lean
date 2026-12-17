import Cleap.Bridge.PairRec
import Cleap.Bridge.AtomPairedGen
import Cleap.Bridge.CheckedPaired

/-!
# Cleap.Bridge.PairChecked: rules for the checked conditional (step V2.2, V5)

doc/TASK-V2.md, F6. The source rule `Derives.checked` reads both arguments at once. The runtime
makes the arguments known one after the other, in the callee's order (`KicsLean.rigidDec2`:
`known n x (fun a => known n y (fun b => …))`). Here the reference form of that target is
`chk` (first argument first) or `chkR` (second argument first), with the result read by a
continuation `κ a b` that gives the checked result or fails (`ChkRes`).

* `known_ok`: `known` gives nothing, or its continuation at the term's number (soundness).
* `known_val`: a term whose number is `a` makes `known` read `κ a` from some fuel on
  (completeness; a hole valued `a` needs fuel `a + 1`).
* **`Snd.checked`, `CmpF.checked`** and their mirror images `Snd.checkedR`, `CmpF.checkedR`:
  the **same** hypotheses for both orders. The operational order of F6 is a property of the
  target term, not a premise of the rule (REPORT-V2 §2).
* `CmpF.let_`: a let over a body complete with fuel.
* The two checked examples of step N3 paired from the rules: `twoMinusOne_pairedA` (exactly 1)
  and `afbF_pairedA`, `afbf_pairedA` (empty), the last two in the two operational orders.
-/

namespace Cleap.Bridge.PairChecked

open Cleap.Source (Val Total Tm Derives Env Var Ctx Obs Le Op2)
open KicsLean (Valuation Coherent ID GTerm choose)
open Cleap.Tests.AtomSurface (val gn)
open PVal PairSound PairComplete PairCompleteF

/-! ## `known` on the reference type -/

section Known

variable (m : Nat) (κ : Nat → KicsLean.N.L)

theorem known_zero : KicsLean.N.L.known m .zero κ = κ 0 := by cases m <;> rfl

theorem known_succ (x : KicsLean.N.L) :
    KicsLean.N.L.known m (.succ x) κ = KicsLean.N.L.known m x fun a => κ (a + 1) := by
  cases m <;> rfl

theorem known_choice (i : ID) (ars : List Nat) (alts : Nat → KicsLean.N.L) :
    KicsLean.N.L.known m (.choice i ars alts) κ =
      KicsLean.NonDet.choice i ars fun j => KicsLean.N.L.known m (alts j) κ := by
  cases m <;> rfl

theorem known_guard (g : ID) (c : KicsLean.Constraint) (x : KicsLean.N.L) :
    KicsLean.N.L.known m (.guard g c x) κ = .guard g c (KicsLean.N.L.known m x κ) := by
  cases m <;> rfl

theorem known_fail : KicsLean.N.L.known m .fail κ = .fail := by cases m <;> rfl

theorem known_hole (i : ID) :
    KicsLean.N.L.known (m + 1) (.hole i) κ =
      KicsLean.N.L.narrow i fun t => KicsLean.N.L.known m t κ := rfl

end Known

/-- What a continuation-taking reader may give under `σ`: nothing, or its continuation at the
term's number. -/
def KnownOK (σ : Valuation) (k : KicsLean.N.L → (Nat → KicsLean.N.L) → KicsLean.N.L) : Prop :=
  ∀ t κ, pval σ (k t κ) = .bot ∨ ∃ a, pval σ t = Val.ofNat a ∧ pval σ (k t κ) = pval σ (κ a)

theorem knownG_ok {σ : Valuation} (hσ : Coherent σ)
    {k : KicsLean.N.L → (Nat → KicsLean.N.L) → KicsLean.N.L} (hk : KnownOK σ k) :
    ∀ (t : KicsLean.N.L) (κ : Nat → KicsLean.N.L), pval σ (KicsLean.N.L.knownG k t κ) = .bot ∨
      ∃ a, pval σ t = Val.ofNat a ∧ pval σ (KicsLean.N.L.knownG k t κ) = pval σ (κ a)
  | .zero, _ => .inr ⟨0, rfl, rfl⟩
  | .succ x, κ => match knownG_ok hσ hk x (fun a => κ (a + 1)) with
    | .inl h => .inl h
    | .inr ⟨a, ha, h⟩ => .inr ⟨a + 1, by show Val.succ (pval σ x) = _; rw [ha]; rfl, h⟩
  | .choice i ars alts, κ => by
    rcases hc : choose σ i ars with _ | j
    · left; show pval σ (KicsLean.NonDet.choice i ars _) = _; exact pval_choice_none σ _ hc
    · have e : pval σ (KicsLean.N.L.knownG k (.choice i ars alts) κ) =
          pval σ (KicsLean.N.L.knownG k (alts j) κ) := by
        show pval σ (KicsLean.NonDet.choice i ars _) = _; rw [pval_choice_some σ _ hc]
      rw [e]
      rcases knownG_ok hσ hk (alts j) κ with h | ⟨a, ha, h⟩
      · exact .inl h
      · exact .inr ⟨a, by rw [pval.eq_3, hc]; exact ha, h⟩
  | .fail, _ => .inl rfl
  | .hole i, κ => by
    have e : pval σ (KicsLean.N.L.knownG k (.hole i) κ) =
        pval σ (KicsLean.N.L.narrow i fun t => k t κ) := rfl
    rw [e]
    rcases PairRec.pval_narrow hσ i (fun t => k t κ) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl h
    · rw [h₂]
      rcases hk .zero κ with h | ⟨a, ha, h⟩
      · exact .inl h
      · exact .inr ⟨a, by rw [h₁]; exact ha, h⟩
    · rw [h₂]
      rcases hk (.succ (.hole (.arg 0 i))) κ with h | ⟨a, ha, h⟩
      · exact .inl h
      · exact .inr ⟨a, by rw [h₁]; exact ha, h⟩
  | .guard g (.bind bs) x, κ => by
    have e : pval σ (KicsLean.N.L.knownG k (.guard g (.bind bs) x) κ) =
        pval σ (.guard g (.bind bs) (KicsLean.N.L.knownG k x κ)) := rfl
    rw [e, pval.eq_6]
    by_cases hb : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [if_pos hb]
      rcases knownG_ok hσ hk x κ with h | ⟨a, ha, h⟩
      · exact .inl h
      · exact .inr ⟨a, by rw [pval.eq_6, if_pos hb]; exact ha, h⟩
    · rw [if_neg hb]; exact .inl rfl
  | .guard g (.atom at') x, κ => by
    have e : pval σ (KicsLean.N.L.knownG k (.guard g (.atom at') x) κ) =
        pval σ (.guard g (.atom at') (KicsLean.N.L.knownG k x κ)) := rfl
    rw [e, pval.eq_7]
    by_cases hb : at'.truth σ = true
    · rw [if_pos hb]
      rcases knownG_ok hσ hk x κ with h | ⟨a, ha, h⟩
      · exact .inl h
      · exact .inr ⟨a, by rw [pval.eq_7, if_pos hb]; exact ha, h⟩
    · rw [if_neg hb]; exact .inl rfl
  | .cut, _ => .inl rfl

/-- **`known` is sound**: it gives nothing, or its continuation at the term's number. -/
theorem known_ok {σ : Valuation} (hσ : Coherent σ) :
    ∀ m : Nat, KnownOK σ (KicsLean.N.L.known m)
  | 0 => knownG_ok hσ (fun _ _ => .inl rfl)
  | m + 1 => knownG_ok hσ (known_ok hσ m)

/-- A hole valued `a` is read by `known` at fuel `a + 1` and above. -/
theorem known_hole_val {σ : Valuation} (hσ : Coherent σ) :
    ∀ (a : Nat) (i : ID) (m : Nat), a + 1 ≤ m → gval (σ i) = Val.ofNat a →
      ∀ κ, pval σ (KicsLean.N.L.known m (.hole i) κ) = pval σ (κ a)
  | _, _, 0, h, _, _ => absurd h (by omega)
  | 0, i, m + 1, _, hv, κ => by
    rw [known_hole]; unfold KicsLean.N.L.narrow
    rw [pval_choice_some σ _ (choose_zero (gval_nzero hv))]
    show pval σ (KicsLean.N.L.known m .zero κ) = _
    rw [known_zero]
  | a + 1, i, m + 1, h, hv, κ => by
    obtain ⟨g, e, hg⟩ := gval_succ hv
    rw [known_hole]; unfold KicsLean.N.L.narrow
    rw [pval_choice_some σ _ (choose_one e)]
    show pval σ (KicsLean.N.L.known m (.succ (.hole (.arg 0 i))) κ) = _
    rw [known_succ]
    exact known_hole_val hσ a (.arg 0 i) m (by omega)
      (by rw [child_of_succ hσ e]; exact hg.symm) (fun b => κ (b + 1))

/-- **`known` is complete**: a term whose number is `a` makes `known` read its continuation at
`a`, from some fuel on, whatever the continuation. -/
theorem known_val {σ : Valuation} (hσ : Coherent σ) :
    ∀ (t : KicsLean.N.L) (a : Nat), pval σ t = Val.ofNat a →
      ∃ m₀, ∀ m, m₀ ≤ m → ∀ κ, pval σ (KicsLean.N.L.known m t κ) = pval σ (κ a)
  | .zero, 0, _ => ⟨0, fun m _ κ => by rw [known_zero]⟩
  | .zero, _ + 1, h => nomatch h
  | .succ _, 0, h => nomatch h
  | .succ x, a + 1, h => by
    obtain ⟨m₀, hm⟩ := known_val hσ x a (Val.succ.inj h)
    exact ⟨m₀, fun m hm' κ => by rw [known_succ]; exact hm m hm' _⟩
  | .choice i ars alts, a, h => by
    rcases hc : choose σ i ars with _ | j
    · rw [pval.eq_3, hc] at h; exact absurd h (bot_ne_ofNat a)
    · rw [pval.eq_3, hc] at h
      obtain ⟨m₀, hm⟩ := known_val hσ (alts j) a h
      exact ⟨m₀, fun m hm' κ => by rw [known_choice, pval_choice_some σ _ hc]; exact hm m hm' κ⟩
  | .fail, a, h => absurd h (bot_ne_ofNat a)
  | .hole i, a, h => ⟨a + 1, fun m hm κ => known_hole_val hσ a i m hm h κ⟩
  | .guard g (.bind bs) x, a, h => by
    rw [pval.eq_6] at h
    by_cases hb : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [if_pos hb] at h
      obtain ⟨m₀, hm⟩ := known_val hσ x a h
      exact ⟨m₀, fun m hm' κ => by rw [known_guard, pval.eq_6, if_pos hb]; exact hm m hm' κ⟩
    · rw [if_neg hb] at h; exact absurd h (bot_ne_ofNat a)
  | .guard g (.atom at') x, a, h => by
    rw [pval.eq_7] at h
    by_cases hb : at'.truth σ = true
    · rw [if_pos hb] at h
      obtain ⟨m₀, hm⟩ := known_val hσ x a h
      exact ⟨m₀, fun m hm' κ => by rw [known_guard, pval.eq_7, if_pos hb]; exact hm m hm' κ⟩
    · rw [if_neg hb] at h; exact absurd h (bot_ne_ofNat a)
  | .cut, a, h => absurd h (bot_ne_ofNat a)

/-! ## The rules -/

/-- The reference checked conditional in the callee's order: the first argument made known,
then the second, then the result. -/
def chk (m : Nat) (tx ty : KicsLean.N.L) (κ : Nat → Nat → KicsLean.N.L) : KicsLean.N.L :=
  KicsLean.N.L.known m tx fun a => KicsLean.N.L.known m ty fun b => κ a b

/-- The other operational order: the second argument made known first. -/
def chkR (m : Nat) (tx ty : KicsLean.N.L) (κ : Nat → Nat → KicsLean.N.L) : KicsLean.N.L :=
  KicsLean.N.L.known m ty fun b => KicsLean.N.L.known m tx fun a => κ a b

/-- The result continuation reads the checked operation: its result, or nothing when the
condition fails. -/
def ChkRes (o : Op2) (κ : Nat → Nat → KicsLean.N.L) : Prop :=
  ∀ σ a b, (o.eval a b = none → pval σ (κ a b) = .bot) ∧
    ∀ k, o.eval a b = some k → pval σ (κ a b) = Val.ofNat k

theorem num_ofNat : ∀ a : Nat, (Val.ofNat a).num? = some a
  | 0 => rfl
  | a + 1 => by show Option.map (· + 1) _ = _; rw [num_ofNat a]; rfl

theorem eq_ofNat_of_num : ∀ {w : Val .nat} {a : Nat}, w.num? = some a → w = Val.ofNat a
  | .nzero, _, h => by cases h; rfl
  | .succ w, a, h => by
    simp only [Val.num?] at h
    cases hw : w.num? with
    | none => rw [hw] at h; cases h
    | some b =>
      rw [hw] at h; cases h
      show Val.succ w = Val.succ _; rw [eq_ofNat_of_num hw]
  | .bot, _, h => nomatch h

variable {Γ : Ctx}

/-- The source derives the checked result from two numbers. -/
theorem checked_of {σ : Valuation} {ρ : Env Γ} {o : Op2} {x y : Var Γ .nat} {κ : Nat → Nat → KicsLean.N.L}
    (hκ : ChkRes o κ) {a b : Nat} (hx : ρ.get x = Val.ofNat a) (hy : ρ.get y = Val.ofNat b) :
    Derives ρ (.checked o x y) (pval σ (κ a b)) := by
  cases ho : o.eval a b with
  | none => rw [(hκ σ a b).1 ho]; exact Derives.bot
  | some k =>
    exact .checked (by rw [hx]; exact num_ofNat a) (by rw [hy]; exact num_ofNat b) ho
      (by rw [(hκ σ a b).2 k ho]; exact Le.refl _)

/-- **V5, soundness of the checked conditional**, in the callee's order. -/
theorem Snd.checked {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {o : Op2} {x y : Var Γ .nat}
    {tx ty : KicsLean.N.L} {κ : Nat → Nat → KicsLean.N.L} (m : Nat) (hx : ρ.get x = pval σ tx)
    (hy : ρ.get y = pval σ ty) (hκ : ChkRes o κ) : Snd σ ρ (.checked o x y) (chk m tx ty κ) := by
  unfold Snd chk
  rcases known_ok hσ m tx (fun a => KicsLean.N.L.known m ty fun b => κ a b) with h | ⟨a, ha, h⟩
  · rw [h]; exact Derives.bot
  rw [h]
  rcases known_ok hσ m ty (fun b => κ a b) with h' | ⟨b, hb, h'⟩
  · rw [h']; exact Derives.bot
  rw [h']
  exact checked_of hκ (hx.trans ha) (hy.trans hb)

/-- **V5, soundness**, in the other order: the same hypotheses. -/
theorem Snd.checkedR {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {o : Op2} {x y : Var Γ .nat}
    {tx ty : KicsLean.N.L} {κ : Nat → Nat → KicsLean.N.L} (m : Nat) (hx : ρ.get x = pval σ tx)
    (hy : ρ.get y = pval σ ty) (hκ : ChkRes o κ) : Snd σ ρ (.checked o x y) (chkR m tx ty κ) := by
  unfold Snd chkR
  rcases known_ok hσ m ty (fun b => KicsLean.N.L.known m tx fun a => κ a b) with h | ⟨b, hb, h⟩
  · rw [h]; exact Derives.bot
  rw [h]
  rcases known_ok hσ m tx (fun a => κ a b) with h' | ⟨a, ha, h'⟩
  · rw [h']; exact Derives.bot
  rw [h']
  exact checked_of hκ (hx.trans ha) (hy.trans hb)

variable {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-- The numbers a checked derivation reads are the numbers of the bound terms. -/
theorem checked_args {r : List Nat → GTerm} {ρ : Env Γ} (hρ : Env.Le ρ (envOf (val r) τ))
    {x : Var Γ .nat} {a : Nat} (h : (ρ.get x).num? = some a) :
    pval (val r) (τ.get x) = Val.ofNat a := by
  apply eq_ofNat_of_num
  rw [← envOf_get]
  exact Val.num?_le h (hρ _ x)

/-- **V5, completeness of the checked conditional**, in the callee's order. The fuel is chosen
after the derivation: enough to make both arguments known. -/
theorem CmpF.checked {o : Op2} (x y : Var Γ .nat) {κ : Nat → Nat → KicsLean.N.L}
    (hκ : ChkRes o κ) : CmpF S R τ (.checked o x y) fun m => chk m (τ.get x) (τ.get y) κ := by
  intro _ r ρ v hr hρ hd
  rcases Derives.checked_iff.mp hd with rfl | ⟨a, b, k, hxa, hyb, he, hv⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  have hσ := AtomPaired.coherent_val r
  obtain ⟨m₁, h₁⟩ := known_val hσ _ a (checked_args hρ hxa)
  obtain ⟨m₂, h₂⟩ := known_val hσ _ b (checked_args hρ hyb)
  refine ⟨max m₁ m₂, r, hr, AgreeOn.refl R r, ?_⟩
  unfold chk
  rw [h₁ _ (Nat.le_max_left _ _), h₂ _ (Nat.le_max_right _ _), (hκ _ a b).2 k he]
  exact hv

/-- **V5, completeness**, in the other order: the same hypotheses. -/
theorem CmpF.checkedR {o : Op2} (x y : Var Γ .nat) {κ : Nat → Nat → KicsLean.N.L}
    (hκ : ChkRes o κ) : CmpF S R τ (.checked o x y) fun m => chkR m (τ.get x) (τ.get y) κ := by
  intro _ r ρ v hr hρ hd
  rcases Derives.checked_iff.mp hd with rfl | ⟨a, b, k, hxa, hyb, he, hv⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  have hσ := AtomPaired.coherent_val r
  obtain ⟨m₁, h₁⟩ := known_val hσ _ a (checked_args hρ hxa)
  obtain ⟨m₂, h₂⟩ := known_val hσ _ b (checked_args hρ hyb)
  refine ⟨max m₁ m₂, r, hr, AgreeOn.refl R r, ?_⟩
  unfold chkR
  rw [h₂ _ (Nat.le_max_right _ _), h₁ _ (Nat.le_max_left _ _), (hκ _ a b).2 k he]
  exact hv

/-- **Let** over a body complete with fuel. -/
theorem CmpF.let_ (X : List (List Nat)) {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₁ : KicsLean.N.L} {T : Nat → KicsLean.N.L} (h₁ : Cmp S R τ e₁ t₁) (hs : Supp (X ++ R) t₁)
    (h₂ : CmpF S (X ++ R) (.cons t₁ τ) e₂ T) : CmpF S R τ (.let_ e₁ e₂) T := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, hu, hv⟩ := Derives.let_iff.mp h
  obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := h₁ hτ r ρ u hr hρ hu
  have hρ₁ : Env.Le (.cons u ρ) (envOf (val r₁) (.cons t₁ τ)) :=
    Env.Le.cons hle₁ (by rw [← envOf_agree ha₁ hτ]; exact hρ)
  obtain ⟨n, r₂, hr₂, ha₂, hle₂⟩ := h₂ ⟨hs, hτ.mono_append X⟩ r₁ _ v hr₁ hρ₁ hv
  exact ⟨n, r₂, hr₂, ha₁.trans ha₂.append_right, hle₂⟩

/-! ## The checked examples of step N3, paired from the rules -/

section Examples

open Cleap.Tests (N)
open Cleap.Source.Checked (afbfT twoMinusOneT)
open Cleap.Bridge.AtomPairedGen (s₀)

/-- The result continuation of `monus` on the reference type. -/
def monusK (a b : Nat) : KicsLean.N.L := if b ≤ a then KicsLean.N.L.ofNat (a - b) else .fail

theorem pval_ofNat (σ : Valuation) : ∀ k, pval σ (KicsLean.N.L.ofNat k) = Val.ofNat k
  | 0 => rfl
  | k + 1 => by show Val.succ _ = Val.succ _; rw [pval_ofNat σ k]

theorem monusK_res : ChkRes .monus monusK := by
  intro σ a b
  by_cases h : b ≤ a
  · have e : Op2.eval .monus a b = some (a - b) := if_pos h
    refine ⟨fun h' => (by rw [e] at h'; cases h'), fun k hk => ?_⟩
    rw [e] at hk; cases hk
    show pval σ (if b ≤ a then _ else _) = _
    rw [if_pos h, pval_ofNat]
  · have e : Op2.eval .monus a b = none := if_neg h
    refine ⟨fun _ => ?_, fun k hk => (by rw [e] at hk; cases hk)⟩
    show pval σ (if b ≤ a then _ else _) = _
    rw [if_neg h]; rfl

/-- `2 − 1`: the generated program is the checked conditional in the callee's order. -/
theorem twoMinusOne_chk (m : Nat) :
    (Cleap.Bridge.CheckedPaired.twoMinusOne.L m).toRef =
      chk m (.succ (.succ .zero)) (.succ .zero) monusK := by
  cases m <;> rfl

theorem twoMinusOne_snd (m : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil twoMinusOneT (Cleap.Bridge.CheckedPaired.twoMinusOne.L m).toRef := by
  rw [twoMinusOne_chk]
  exact Snd.let_ (t₁ := .succ (.succ .zero)) (Snd.succ (Snd.succ Snd.nzero))
    (Snd.let_ (t₁ := .succ .zero) (Snd.succ Snd.nzero) (Snd.checked hσ m rfl rfl monusK_res))

theorem twoMinusOne_cmpF : CmpF Cleap.Bridge.CheckedPaired.twoMinusOne.ctx [] .nil twoMinusOneT
    fun m => (Cleap.Bridge.CheckedPaired.twoMinusOne.L m).toRef := by
  rw [funext twoMinusOne_chk]
  exact CmpF.let_ [] (Cmp.succ (Cmp.succ Cmp.nzero)) (.succ (.succ .zero))
    (CmpF.let_ [] (Cmp.succ Cmp.nzero) (.succ .zero) (CmpF.checked (.there .here) .here monusK_res))

/-- **V5: `2 − 1` paired from the rules** (exactly 1). -/
theorem twoMinusOne_pairedA : AtomPaired.SourceLevelA Cleap.Bridge.CheckedPaired.twoMinusOne.ctx
    twoMinusOneT AtomPaired.encNat fun n _ => (Cleap.Bridge.CheckedPaired.twoMinusOne.L n).toRef :=
  paired_ofF (fun n σ hσ => twoMinusOne_snd n σ hσ) twoMinusOne_cmpF
    (fun p s h => by
      simp only [Cleap.Bridge.CheckedPaired.twoMinusOne.ctx,
        Cleap.Bridge.CheckedPaired.twoMinusOne.ctxR] at h
      split at h <;> cases h)

/-- `afbF` (the callee takes the failed `b` first) is the checked conditional in the other order. -/
theorem afbF_chk (m : Nat) :
    (Cleap.Bridge.CheckedPaired.afbF.L m s₀).toRef = chkR m (.hole (.prog [0])) .fail monusK := by
  rw [Cleap.Bridge.CheckedPaired.afbF_fail]; unfold chkR; rw [known_fail]; rfl

/-- `aFreeBFails` (the callee takes the free `a` first) is the checked conditional in the
callee's order. -/
theorem afbf_chk (m : Nat) :
    (Cleap.Tests.Precondition.aFreeBFails.L m s₀).toRef = chk m (.hole (.prog [0])) .fail monusK := by
  rw [Cleap.Bridge.CheckedPaired.toRef_afbf]; unfold chk
  congr 1; funext a; rw [known_fail]; rfl

theorem afbf_snd (m : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil afbfT (Cleap.Tests.Precondition.aFreeBFails.L m s₀).toRef := by
  rw [afbf_chk]
  exact Snd.let_ (t₁ := .hole (.prog [0])) Snd.free
    (Snd.let_ (t₁ := .fail) Snd.failed (Snd.checked hσ m rfl rfl monusK_res))

theorem afbF_snd (m : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil afbfT (Cleap.Bridge.CheckedPaired.afbF.L m s₀).toRef := by
  rw [afbF_chk]
  exact Snd.let_ (t₁ := .hole (.prog [0])) Snd.free
    (Snd.let_ (t₁ := .fail) Snd.failed (Snd.checkedR hσ m rfl rfl monusK_res))

theorem afbf_cmpF : CmpF Cleap.Tests.Precondition.aFreeBFails.ctx [] .nil afbfT
    fun m => (Cleap.Tests.Precondition.aFreeBFails.L m s₀).toRef := by
  rw [funext afbf_chk]
  exact CmpF.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (CmpF.let_ [] Cmp.failed .fail (CmpF.checked (.there .here) .here monusK_res))

theorem afbF_cmpF : CmpF Cleap.Bridge.CheckedPaired.afbF.ctx [] .nil afbfT
    fun m => (Cleap.Bridge.CheckedPaired.afbF.L m s₀).toRef := by
  rw [funext afbF_chk]
  exact CmpF.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (CmpF.let_ [] Cmp.failed .fail (CmpF.checkedR (.there .here) .here monusK_res))

/-- **V5: both operational orders pair with `afbfT` from the same rules** (D35: the order is
operational; `CheckedPaired.d35_order_operational` shows the flags differ). -/
theorem afbf_pairedA : AtomPaired.SourceLevelA Cleap.Tests.Precondition.aFreeBFails.ctx afbfT
    AtomPaired.encNat fun n s => (Cleap.Tests.Precondition.aFreeBFails.L n s).toRef :=
  paired_ofF (fun n σ hσ => afbf_snd n σ hσ) afbf_cmpF
    (by natOnly_tac Cleap.Tests.Precondition.aFreeBFails.ctx Cleap.Tests.Precondition.aFreeBFails.ctxR)

theorem afbF_pairedA : AtomPaired.SourceLevelA Cleap.Bridge.CheckedPaired.afbF.ctx afbfT
    AtomPaired.encNat fun n s => (Cleap.Bridge.CheckedPaired.afbF.L n s).toRef :=
  paired_ofF (fun n σ hσ => afbF_snd n σ hσ) afbF_cmpF
    (by natOnly_tac Cleap.Bridge.CheckedPaired.afbF.ctx Cleap.Bridge.CheckedPaired.afbF.ctxR)

end Examples

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairChecked.Snd.checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Snd.checked
/-- info: 'Cleap.Bridge.PairChecked.CmpF.checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CmpF.checked
/-- info: 'Cleap.Bridge.PairChecked.twoMinusOne_pairedA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twoMinusOne_pairedA
/-- info: 'Cleap.Bridge.PairChecked.afbf_pairedA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms afbf_pairedA
/-- info: 'Cleap.Bridge.PairChecked.afbF_pairedA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms afbF_pairedA

end Cleap.Bridge.PairChecked
