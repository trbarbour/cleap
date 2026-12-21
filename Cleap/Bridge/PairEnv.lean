import Cleap.Bridge.PairFrame
library_module bridge

/-!
# Cleap.Bridge.PairEnv: the environment rule for a pair with shared and private bindings (P9.3)

doc/TASK-P9.md G4, G5, J5, J6, J8; doc/DESIGN.md D34, D41, Q24. A pair term whose fields share
bindings is `lets bs (e₁, e₂)`: a telescope `bs` of shared bindings, and two fields over them.

**G4** (`SourceLevel.env_rule`, J5). The rule is stated over a **realisation** of the shared
bindings, `env n σ`: the source environment their runtime terms denote at fuel `n` under `σ`.

1. *Fix one realisation of each shared binding*: the environment of a source derivation of the
   pair is realised by some `(n₀, σ₀)` (`hbc`).
2. *Derive both fields relative to that environment, each extending only its private choices*:
   from `(n₀, σ₀)` each field's derivation gives a runtime witness `(nᵢ, σᵢ)` that **extends**
   `(n₀, σ₀)` (`cA`, `cB`; what counts as an extension, `Ext`, is a parameter of the rule).
3. *Prove that the two extensions agree on the shared part, then merge* (`hm`). For extensions that
   keep the shared roots `X` (`extAgree X`) this is `MergeOn` of step P9.2 (`merge_of_mergeOn`).
4. *Hide the shared bindings existentially only after pairing*: the environment is existential in
   the pair's observation (`obs_lets_pair_iff`), never in a field's.

**J6.** The rule asks only that the shared bindings derive their realisation (`hbs`), an approximate
value where a binding has none, and realises only environments a derivation of the pair uses
(`hbc`); a successful pair of constants whose unused binding fails still pairs
(`Cleap.Bridge.PairEnvTests.c3_source`).

**G5** (J8). `pair_indep` and `pair_share` of step P7 are re-derived from G4 with their
statements unchanged (`pair_indep_env`, `pair_share_env`); they stay as the convenient forms.
-/

namespace Cleap.Bridge.PairEnv

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx)
open Cleap.Bridge.PairSourceLemma
open Cleap.Bridge.PairFrame

/-! ## The source side: a telescope of shared bindings -/

/-- A telescope of shared bindings: each binding's term is in the context of the earlier ones. -/
inductive Binds : Ctx → Type where
  | nil : Binds []
  | snoc {Γ : Ctx} {a : Ty} : Binds Γ → Tm Γ a → Binds (a :: Γ)

/-- `lets bs e`: `e` under the shared bindings `bs`, outermost first. -/
def lets {c : Ty} : {Γ : Ctx} → Binds Γ → Tm Γ c → Tm [] c
  | _, .nil, e => e
  | _, .snoc bs e₀, e => lets bs (.let_ e₀ e)

/-- The shared bindings derive the environment `ρ`, each binding under the earlier ones. Approximate
values are allowed (J6): a binding that fails derives `⊥`. -/
def DerivesB : {Γ : Ctx} → Binds Γ → Env Γ → Prop
  | _, .nil, .nil => True
  | _, .snoc bs e₀, .cons w ρ => DerivesB bs ρ ∧ Derives ρ e₀ w

theorem derives_lets_iff {c : Ty} : ∀ {Γ : Ctx} (bs : Binds Γ) (e : Tm Γ c) (v : Val c),
    Derives .nil (lets bs e) v ↔ ∃ ρ, DerivesB bs ρ ∧ Derives ρ e v
  | _, .nil, e, v => ⟨fun h => ⟨.nil, trivial, h⟩, fun ⟨.nil, _, h⟩ => h⟩
  | _, .snoc bs e₀, e, v => by
    show Derives .nil (lets bs (.let_ e₀ e)) v ↔ _
    rw [derives_lets_iff bs]
    constructor
    · rintro ⟨ρ, hb, h⟩
      obtain ⟨w, h₀, h₁⟩ := Derives.let_iff.mp h
      exact ⟨.cons w ρ, ⟨hb, h₀⟩, h₁⟩
    · rintro ⟨ρ', hb', h₁⟩
      cases ρ' with
      | cons w ρ => exact ⟨ρ, hb'.1, Derives.let_iff.mpr ⟨w, hb'.2, h₁⟩⟩

/-- **J5, step 4.** A pair under shared bindings observes the pairs of total values that its two
fields derive under **one** environment of the bindings: the environment is hidden only after
pairing. -/
theorem obs_lets_pair_iff {Γ : Ctx} {a b : Ty} (bs : Binds Γ) (e₁ : Tm Γ a) (e₂ : Tm Γ b)
    (u : Val a) (v : Val b) :
    Obs (lets bs (.pair e₁ e₂)) (.pair u v) ↔
      Total u ∧ Total v ∧ ∃ ρ, DerivesB bs ρ ∧ Derives ρ e₁ u ∧ Derives ρ e₂ v := by
  unfold Obs
  rw [derives_lets_iff, Total.pair_iff]
  constructor
  · rintro ⟨⟨tu, tv⟩, ρ, hb, h⟩
    obtain ⟨d₁, d₂⟩ := Derives.pair_pair_iff.mp h
    exact ⟨tu, tv, ρ, hb, d₁, d₂⟩
  · rintro ⟨tu, tv, ρ, hb, d₁, d₂⟩
    exact ⟨⟨tu, tv⟩, ρ, hb, Derives.pair_pair_iff.mpr ⟨d₁, d₂⟩⟩

/-! ## G4: the environment rule -/

section Rule

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]

/-- **J5, step 3.** Two fields' extensions of one realisation merge: an answer of each, each from
an extension of `(n₀, σ₀)`, is an answer of both at one fuel under one valuation. -/
def MergeExt (S : TypingCtx) (Ext : Nat → Valuation → Nat → Valuation → Prop) (A : Nat → α₁)
    (B : Nat → α₂) : Prop :=
  ∀ n₀ σ₀ n₁ σ₁ (u : β₁) n₂ σ₂ (v : β₂), OK S σ₀ → OK S σ₁ → OK S σ₂ →
    Ext n₀ σ₀ n₁ σ₁ → Ext n₀ σ₀ n₂ σ₂ → Instance σ₁ (A n₁) u → Instance σ₂ (B n₂) v →
    ∃ n σ, OK S σ ∧ Instance σ (A n) u ∧ Instance σ (B n) v

/-- An extension that keeps the shared roots `X`: only private choices change. -/
def extAgree (X : Roots) : Nat → Valuation → Nat → Valuation → Prop :=
  fun _ σ₀ _ σ => AgreeRoots X σ σ₀

/-- An extension that changes nothing: the field has no private choice and needs no more fuel. -/
def extSame : Nat → Valuation → Nat → Valuation → Prop :=
  fun n₀ σ₀ n σ => n = n₀ ∧ σ = σ₀

/-- Any witness at all: the fields share nothing, so the realisation constrains neither. -/
def extAny : Nat → Valuation → Nat → Valuation → Prop := fun _ _ _ _ => True

/-- **J5, step 3, by roots.** Extensions that keep `X` agree on `X`, so `MergeOn` merges them. -/
theorem merge_of_mergeOn {S : TypingCtx} {X : Roots} {A : Nat → α₁} {B : Nat → α₂}
    (h : MergeOn (β₁ := β₁) (β₂ := β₂) S X A B) :
    MergeExt (β₁ := β₁) (β₂ := β₂) S (extAgree X) A B := by
  intro _ _ n₁ σ₁ u n₂ σ₂ v _ h₁ h₂ e₁ e₂ i₁ i₂
  obtain ⟨n, σ, hσ, -, ia, ib⟩ := h n₁ σ₁ u n₂ σ₂ v h₁ h₂ (e₁.trans e₂.symm) i₁ i₂
  exact ⟨n, σ, hσ, ia, ib⟩

/-- Two fields that both keep the realisation merge trivially. -/
theorem merge_same {S : TypingCtx} {A : Nat → α₁} {B : Nat → α₂} :
    MergeExt (β₁ := β₁) (β₂ := β₂) S extSame A B := by
  intro n₀ σ₀ n₁ σ₁ u n₂ σ₂ v h₀ _ _ e₁ e₂ i₁ i₂
  obtain ⟨rfl, rfl⟩ := e₁
  obtain ⟨rfl, rfl⟩ := e₂
  exact ⟨_, _, h₀, i₁, i₂⟩

/-- Fields that glue merge from any witnesses. -/
theorem merge_of_glue {S : TypingCtx} {A : Nat → α₁} {B : Nat → α₂}
    (h : Glue (β₁ := β₁) (β₂ := β₂) S A B) : MergeExt (β₁ := β₁) (β₂ := β₂) S extAny A B := by
  intro _ _ n₁ σ₁ u n₂ σ₂ v _ h₁ h₂ _ _ i₁ i₂
  obtain ⟨n, σ, c, w, ia, ib⟩ := h n₁ σ₁ u n₂ σ₂ v h₁.1 h₁.2 i₁ h₂.1 h₂.2 i₂
  exact ⟨n, σ, ⟨c, w⟩, ia, ib⟩

variable {a b : Ty} [Faithful β₁ a] [Faithful β₂ b]

/-- **G4, the environment rule (J5, J6).** A pair program `mk (A n) (B n)` pairs with
`lets bs (e₁, e₂)` when:

* `hbs`: under every valuation the shared bindings derive their realisation `env n σ`;
* `hbc`: every environment of the bindings that a derivation of the pair uses is below some
  realisation (one realisation of each shared binding);
* `sA`, `sB`: an answer of a field derives, in its realisation, its encoding;
* `cA`, `cB`: a field's derivation in a realisation `(n₀, σ₀)` is an answer of the field at an
  extension of `(n₀, σ₀)`;
* `hm`: the two extensions merge. -/
theorem SourceLevel.env_rule {S : TypingCtx} {P : Program (Prod.L α₁ α₂)} {A : Nat → α₁}
    {B : Nat → α₂} (hP : ∀ n, P n Supply.root = .mk (A n) (B n)) {Γ : Ctx} (bs : Binds Γ)
    (e₁ : Tm Γ a) (e₂ : Tm Γ b) (env : Nat → Valuation → Env Γ)
    (Ext : Nat → Valuation → Nat → Valuation → Prop)
    (hbs : ∀ n σ, OK S σ → DerivesB bs (env n σ))
    (hbc : ∀ ρ (u : β₁) (v : β₂), DerivesB bs ρ → Derives ρ e₁ (Faithful.enc u) →
      Derives ρ e₂ (Faithful.enc v) → ∃ n σ, OK S σ ∧ Env.Le ρ (env n σ))
    (sA : ∀ n σ (u : β₁), OK S σ → Instance σ (A n) u → Derives (env n σ) e₁ (Faithful.enc u))
    (sB : ∀ n σ (v : β₂), OK S σ → Instance σ (B n) v → Derives (env n σ) e₂ (Faithful.enc v))
    (cA : ∀ n₀ σ₀ (u : β₁), OK S σ₀ → Derives (env n₀ σ₀) e₁ (Faithful.enc u) →
      ∃ n σ, OK S σ ∧ Ext n₀ σ₀ n σ ∧ Instance σ (A n) u)
    (cB : ∀ n₀ σ₀ (v : β₂), OK S σ₀ → Derives (env n₀ σ₀) e₂ (Faithful.enc v) →
      ∃ n σ, OK S σ ∧ Ext n₀ σ₀ n σ ∧ Instance σ (B n) v)
    (hm : MergeExt (β₁ := β₁) (β₂ := β₂) S Ext A B) :
    SourceLevel S (lets bs (.pair e₁ e₂)) Faithful.enc P := by
  refine SourceLevel.pair_of_joint hP fun u v => ?_
  rw [obs_lets_pair_iff]
  constructor
  · rintro ⟨-, -, ρ, hb, d₁, d₂⟩
    -- 1. One realisation of the shared bindings.
    obtain ⟨n₀, σ₀, h₀, hle⟩ := hbc ρ u v hb d₁ d₂
    -- 2. Each field extends it.
    obtain ⟨n₁, σ₁, h₁, x₁, i₁⟩ := cA n₀ σ₀ u h₀ (d₁.env_mono hle)
    obtain ⟨n₂, σ₂, h₂, x₂, i₂⟩ := cB n₀ σ₀ v h₀ (d₂.env_mono hle)
    -- 3. The extensions merge.
    obtain ⟨n, σ, hσ, ia, ib⟩ := hm n₀ σ₀ n₁ σ₁ u n₂ σ₂ v h₀ h₁ h₂ x₁ x₂ i₁ i₂
    exact ⟨n, σ, hσ.1, hσ.2, ia, ib⟩
  · rintro ⟨n, σ, c, w, ia, ib⟩
    exact ⟨Faithful.total u, Faithful.total v, env n σ, hbs n σ ⟨c, w⟩, sA n σ u ⟨c, w⟩ ia,
      sB n σ v ⟨c, w⟩ ib⟩

end Rule

/-! ## G5: the old lemmas from the rule (J8) -/

section Old

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]
variable {a b : Ty} [Faithful β₁ a] [Faithful β₂ b]

/-- **G5.** `pair_indep`, with its statement unchanged, from the environment rule: no shared
binding, any witness extends the empty realisation, and `Glue` merges. -/
theorem pair_indep_env {S : TypingCtx} {P : Program (Prod.L α₁ α₂)} {A : Nat → α₁}
    {B : Nat → α₂} (hP : ∀ n, P n Supply.root = .mk (A n) (B n)) {e₁ : Tm [] a} {e₂ : Tm [] b}
    (h₁ : SourceLevel S e₁ Faithful.enc (field A)) (h₂ : SourceLevel S e₂ Faithful.enc (field B))
    (hg : Glue (β₁ := β₁) (β₂ := β₂) S A B) : SourceLevel S (.pair e₁ e₂) Faithful.enc P := by
  refine SourceLevel.env_rule hP .nil e₁ e₂ (fun _ _ => .nil) extAny
    (fun _ _ _ => trivial) ?_ ?_ ?_ ?_ ?_ (merge_of_glue hg)
  · rintro ⟨⟩ u _ - d₁ -
    obtain ⟨n, σ, c, w, -⟩ := (h₁ u).mp ⟨Faithful.total u, d₁⟩
    exact ⟨n, σ, ⟨c, w⟩, fun _ x => nomatch x⟩
  · intro n σ u h i
    exact ((h₁ u).mpr ⟨n, σ, h.1, h.2, i⟩).2
  · intro n σ v h i
    exact ((h₂ v).mpr ⟨n, σ, h.1, h.2, i⟩).2
  · intro _ _ u _ d
    obtain ⟨n, σ, c, w, i⟩ := (h₁ u).mp ⟨Faithful.total u, d⟩
    exact ⟨n, σ, ⟨c, w⟩, trivial, i⟩
  · intro _ _ v _ d
    obtain ⟨n, σ, c, w, i⟩ := (h₂ v).mp ⟨Faithful.total v, d⟩
    exact ⟨n, σ, ⟨c, w⟩, trivial, i⟩

/-- The source value a term denotes under `σ`: the encoding of its value, `⊥` where it has none
(J6: a realisation may be approximate). -/
def valOf {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] (σ : Valuation) (t : α) : Val a :=
  match Semantics.sem σ t with
  | .value u => Faithful.enc u
  | _ => .bot

theorem valOf_of_instance {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] {σ : Valuation}
    {t : α} {u : β} (h : Instance σ t u) : valOf (a := a) σ t = Faithful.enc u := by
  unfold valOf; unfold Instance at h; rw [h]

/-- A total value below a realisation is the realisation of an instance. -/
theorem instance_of_le_valOf {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]
    {σ : Valuation} {t : α} {u : β} (h : Faithful.enc u ⊑ valOf (a := a) σ t) : Instance σ t u := by
  unfold valOf at h
  unfold Instance
  split at h
  · rename_i u' hs
    have e := (Faithful.total u).le_eq h
    rw [Faithful.injective e, hs]
  · have e := (Faithful.total u).le_eq h
    have ht := Faithful.total (a := a) u
    rw [e] at ht
    cases ht

/-- **G5.** `pair_share`, with its statement unchanged, from the environment rule: one shared
binding realised by the value of `T`, two fields that keep the realisation. -/
theorem pair_share_env {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]
    {S : TypingCtx} {P : Program (Prod.L α α)} {T : Nat → α}
    (hP : ∀ n, P n Supply.root = .mk (T n) (T n)) {e₀ : Tm [] a}
    (h₀ : SourceLevel S e₀ Faithful.enc (field T)) : SourceLevel S (share e₀) Faithful.enc P := by
  have hx : ∀ n σ (u : β), OK S σ → Instance σ (T n) u →
      Derives (.cons (valOf (a := a) σ (T n)) .nil) (.var .here : Tm [a] a) (Faithful.enc u) :=
    fun n σ u _ i => Derives.var_iff.mpr (by rw [valOf_of_instance i]; exact Cleap.Source.Le.refl _)
  have cx : ∀ n₀ σ₀ (u : β), OK S σ₀ →
      Derives (.cons (valOf (a := a) σ₀ (T n₀)) .nil) (.var .here : Tm [a] a) (Faithful.enc u) →
      ∃ n σ, OK S σ ∧ extSame n₀ σ₀ n σ ∧ Instance σ (T n) u :=
    fun n₀ σ₀ u h₀ d => ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩, instance_of_le_valOf (Derives.var_iff.mp d)⟩
  refine SourceLevel.env_rule (bs := .snoc .nil e₀) hP (.var .here) (.var .here)
    (fun n σ => .cons (valOf σ (T n)) .nil) extSame ?_ ?_ hx hx cx cx merge_same
  · intro n σ h
    refine ⟨trivial, ?_⟩
    cases hs : Semantics.sem σ (T n) with
    | value u =>
      have i : Instance σ (T n) u := hs
      rw [valOf_of_instance i]
      exact ((h₀ u).mpr ⟨n, σ, h.1, h.2, i⟩).2
    | fail => unfold valOf; rw [hs]; exact .bot
    | cut => unfold valOf; rw [hs]; exact .bot
  · rintro (_ | ⟨w, ⟨⟩⟩) u _ ⟨-, dw⟩ d₁ -
    have hle : Faithful.enc u ⊑ w := Derives.var_iff.mp d₁
    have e := (Faithful.total u).le_eq hle
    subst e
    obtain ⟨n, σ, c, wt, i⟩ := (h₀ u).mp ⟨Faithful.total u, dw⟩
    have i : Instance σ (T n) u := i
    refine ⟨n, σ, ⟨c, wt⟩, Cleap.Source.Env.Le.cons ?_ (fun _ x => nomatch x)⟩
    rw [valOf_of_instance i]; exact Cleap.Source.Le.refl _

end Old

end Cleap.Bridge.PairEnv

/-! ## Axioms (pinned; C6) -/

/-- info: 'Cleap.Bridge.PairEnv.SourceLevel.env_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnv.SourceLevel.env_rule
/-- info: 'Cleap.Bridge.PairEnv.pair_indep_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnv.pair_indep_env
/-- info: 'Cleap.Bridge.PairEnv.pair_share_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnv.pair_share_env
