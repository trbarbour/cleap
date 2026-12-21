import Cleap.Bridge.FaithfulProd
import Cleap.Bridge.Statement
import Cleap.Std.ProdInst
library_module bridge

/-!
# Cleap.Bridge.PairSourceLemma: `SourceLevel` for a pair program from its fields (step P7.4, G5)

doc/TASK-P7.md G5, M2, M3; doc/DESIGN.md D34, D41, Q24. A pair program whose run at every fuel
is a constructor `mk (A n) (B n)` has the typed answers `(u, v)` such that **one** coherent,
well-typed valuation and **one** fuel make `A n` mean `u` and `B n` mean `v`
(`answers_mk_iff`, from the joint instance lemma `ProdJoint.joint_instance`). On the source
side a pair's total observations split field by field (`obs_pair_iff`), or, for one bound value
used twice, are the diagonal of that value's (`obs_share_iff`). So `SourceLevel` for the pair
follows from statements about the fields and how they share:

* `SourceLevel.pair_of_joint`: the general form. The joint relation of the fields, as answers,
  is the source's joint relation, encoded field by field.
* `SourceLevel.pair_indep` (**G5**, independent fields): `(e₁, e₂)` from `SourceLevel` for each
  field and `Glue`: any answer of the first field and any answer of the second are answers of
  both at one fuel under one valuation. `Glue` is the whole statement of "the fields don't
  share"; it is where completeness needs more than one field's valuation.
* `SourceLevel.pair_share` (**G5**, one value used twice): `let x := e₀; (x, x)` from
  `SourceLevel` for `e₀` and the field program used in both places. Nothing else is needed:
  the meaning under one valuation is a function, so both fields agree.

Everything is against typed answers (M3): no raw-answer theorem and no search theorem is used.
-/

namespace Cleap.Bridge.PairSourceLemma

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Var)

/-! ## The source side -/

/-- A pair term's total observations split field by field. -/
theorem obs_pair_iff {a b : Ty} {e₁ : Tm [] a} {e₂ : Tm [] b} {u : Val a} {v : Val b} :
    Obs (.pair e₁ e₂) (.pair u v) ↔ Obs e₁ u ∧ Obs e₂ v := by
  unfold Obs
  rw [Total.pair_iff, Derives.pair_pair_iff]
  exact ⟨fun ⟨⟨t₁, t₂⟩, d₁, d₂⟩ => ⟨⟨t₁, d₁⟩, ⟨t₂, d₂⟩⟩,
    fun ⟨⟨t₁, d₁⟩, ⟨t₂, d₂⟩⟩ => ⟨⟨t₁, t₂⟩, d₁, d₂⟩⟩

/-- The pair of one bound value used twice, `let x := e₀; (x, x)`. -/
def share {a : Ty} (e₀ : Tm [] a) : Tm [] (.pair a a) := .let_ e₀ (.pair (.var .here) (.var .here))

/-- One bound value used twice observes the diagonal of that value's observations: a bound
variable is one value at every use (S1e, D41). -/
theorem obs_share_iff {a : Ty} {e₀ : Tm [] a} {u v : Val a} :
    Obs (share e₀) (.pair u v) ↔ u = v ∧ Obs e₀ u := by
  unfold Obs share
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
    obtain ⟨w, h₀, hb⟩ := Derives.let_iff.mp h
    obtain ⟨h₁, h₂⟩ := Derives.pair_pair_iff.mp hb
    have e₁ : u = w := t₁.le_eq (Derives.var_iff.mp h₁)
    have e₂ : v = w := t₂.le_eq (Derives.var_iff.mp h₂)
    subst e₁
    exact ⟨e₂.symm, t₁, h₀⟩
  · rintro ⟨rfl, ht, h₀⟩
    exact ⟨.pair ht ht, Derives.let_iff.mpr
      ⟨u, h₀, Derives.pair_pair_iff.mpr ⟨.var (Cleap.Source.Le.refl _), .var (Cleap.Source.Le.refl _)⟩⟩⟩

/-! ## The runtime side -/

section Runtime

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]

/-- The program of one field: `A n` at fuel `n`. -/
def field {α : Type} (A : Nat → α) : Program α := fun n _ => A n

/-- The typed answers of a pair program whose run is a constructor at every fuel: one fuel and
one valuation for both fields (the joint instance lemma). -/
theorem answers_mk_iff {S : TypingCtx} {P : Program (Prod.L α₁ α₂)} {A : Nat → α₁}
    {B : Nat → α₂} (hP : ∀ n, P n Supply.root = .mk (A n) (B n)) (u : β₁) (v : β₂) :
    answers S P (u, v) ↔ ∃ n σ, Coherent σ ∧ WellTypedValuation S σ ∧ Instance σ (A n) u ∧
      Instance σ (B n) v := by
  unfold answers answersWith
  constructor
  · rintro ⟨n, σ, hc, hw, h⟩
    rw [hP n] at h
    exact ⟨n, σ, hc, hw, (Cleap.Std.ProdJoint.joint_instance σ _ _ u v).1 h⟩
  · rintro ⟨n, σ, hc, hw, h₁, h₂⟩
    refine ⟨n, σ, hc, hw, ?_⟩
    rw [hP n]
    exact (Cleap.Std.ProdJoint.joint_instance σ _ _ u v).2 ⟨h₁, h₂⟩

/-- A field's answers, unfolded. -/
theorem answers_field_iff {α β : Type} [Semantics α β] {S : TypingCtx} {A : Nat → α} (u : β) :
    answers S (field A) u ↔ ∃ n σ, Coherent σ ∧ WellTypedValuation S σ ∧ Instance σ (A n) u :=
  Iff.rfl

/-- **The fields don't share** (G5's hypothesis for independent fields): an answer of each field,
each at its own fuel under its own valuation, is an answer of both at one fuel under one
valuation. -/
def Glue (S : TypingCtx) (A : Nat → α₁) (B : Nat → α₂) : Prop :=
  ∀ n₁ σ₁ (u : β₁) n₂ σ₂ (v : β₂), Coherent σ₁ → WellTypedValuation S σ₁ → Instance σ₁ (A n₁) u →
    Coherent σ₂ → WellTypedValuation S σ₂ → Instance σ₂ (B n₂) v →
    ∃ n σ, Coherent σ ∧ WellTypedValuation S σ ∧ Instance σ (A n) u ∧ Instance σ (B n) v

variable {a b : Ty} [Faithful β₁ a] [Faithful β₂ b]

/-- **G5, the general form.** `SourceLevel` for a pair program is the joint relation of its
fields, encoded field by field. -/
theorem SourceLevel.pair_of_joint {S : TypingCtx} {P : Program (Prod.L α₁ α₂)} {A : Nat → α₁}
    {B : Nat → α₂} (hP : ∀ n, P n Supply.root = .mk (A n) (B n)) {e : Tm [] (.pair a b)}
    (h : ∀ (u : β₁) (v : β₂), Obs e (.pair (Faithful.enc u) (Faithful.enc v)) ↔
      ∃ n σ, Coherent σ ∧ WellTypedValuation S σ ∧ Instance σ (A n) u ∧ Instance σ (B n) v) :
    SourceLevel S e Faithful.enc P := by
  rintro ⟨u, v⟩
  rw [enc_pair, answers_mk_iff hP]
  exact h u v

/-- **G5, independent fields.** `(e₁, e₂)` pairs with `mk (A n) (B n)` when each field pairs with
its program and the fields don't share (`Glue`). -/
theorem SourceLevel.pair_indep {S : TypingCtx} {P : Program (Prod.L α₁ α₂)} {A : Nat → α₁}
    {B : Nat → α₂} (hP : ∀ n, P n Supply.root = .mk (A n) (B n)) {e₁ : Tm [] a} {e₂ : Tm [] b}
    (h₁ : SourceLevel S e₁ Faithful.enc (field A)) (h₂ : SourceLevel S e₂ Faithful.enc (field B))
    (hg : Glue (β₁ := β₁) (β₂ := β₂) S A B) : SourceLevel S (.pair e₁ e₂) Faithful.enc P := by
  refine SourceLevel.pair_of_joint hP fun u v => ?_
  rw [obs_pair_iff, h₁ u, h₂ v, answers_field_iff, answers_field_iff]
  constructor
  · rintro ⟨⟨n₁, σ₁, c₁, w₁, i₁⟩, ⟨n₂, σ₂, c₂, w₂, i₂⟩⟩
    exact hg n₁ σ₁ u n₂ σ₂ v c₁ w₁ i₁ c₂ w₂ i₂
  · rintro ⟨n, σ, c, w, i₁, i₂⟩
    exact ⟨⟨n, σ, c, w, i₁⟩, ⟨n, σ, c, w, i₂⟩⟩

end Runtime

/-- **G5, one value used twice.** `let x := e₀; (x, x)` pairs with `mk (T n) (T n)` when `e₀`
pairs with `T`. No other hypothesis: under one valuation the meaning is a function. -/
theorem SourceLevel.pair_share {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]
    {S : TypingCtx} {P : Program (Prod.L α α)} {T : Nat → α}
    (hP : ∀ n, P n Supply.root = .mk (T n) (T n)) {e₀ : Tm [] a}
    (h₀ : SourceLevel S e₀ Faithful.enc (field T)) : SourceLevel S (share e₀) Faithful.enc P := by
  refine SourceLevel.pair_of_joint hP fun u v => ?_
  rw [obs_share_iff, h₀ u, answers_field_iff]
  constructor
  · rintro ⟨he, n, σ, c, w, i⟩
    have huv : u = v := Faithful.injective he
    subst huv
    exact ⟨n, σ, c, w, i, i⟩
  · rintro ⟨n, σ, c, w, i₁, i₂⟩
    have huv : u = v := by
      have := i₁.symm.trans i₂
      cases this
      rfl
    subst huv
    exact ⟨rfl, n, σ, c, w, i₁⟩

end Cleap.Bridge.PairSourceLemma

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.PairSourceLemma.SourceLevel.pair_indep' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSourceLemma.SourceLevel.pair_indep
/-- info: 'Cleap.Bridge.PairSourceLemma.SourceLevel.pair_share' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSourceLemma.SourceLevel.pair_share
