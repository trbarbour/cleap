import Cleap.Bridge.PairEnv
import Cleap.Bridge.PairEnvJoint
library_module bridge

/-!
# Cleap.Bridge.PairEnvGuard: the environment rule with a guard as a third reader (step V9.1)

doc/TASK-V9.md W1–W5, L1; doc/DESIGN.md D34, D41, Q24; `doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md`
(its section on P9). A guarded pair whose guard reads the shared bindings is
`lets bs (ec &> (e₁, e₂))`; its program is `guard g (C n) (mk (A n) (B n))` at every fuel.

**L1** (`SourceLevel.env_guard_rule`). As `SourceLevel.env_rule`, with the guard a reader of the
realisation like a field (W2):

1. *One realisation of the shared bindings* (`hbc`), asked only for environments in which the
   guard **and** both fields derive (W3).
2. *Each of the three readers extends it*: the guard's derivation gives a witness at which the
   guard's constraint holds (`cG`, extension `ExtG`), each field's an answer (`cA`, `cB`,
   extension `Ext`).
3. *One merge of all three* (`hm : MergeExt3`): from the three extensions, **one** fuel and
   valuation at which the constraint holds and both fields answer. A merge two readers at a time is
   not enough (`Cleap.Bridge.PairEnvGuardTests.three_readers`, L3).

The rule's conclusion therefore comes from one final valuation and fuel realising the guard's
success and both fields' values.

What the guard needed that a field doesn't: its observation is a constraint's truth, not an
instance, so its soundness half `sG` reads `holds`, and its locality (`ReadsG`) is the support of
the constraint (`csupp`), with alias targets counted; its fuel monotonicity (`MonoG`) is of
`holds (C n)` at a fixed valuation, as `Mono` is for a field (W5).

**`env_rule` is the case of a guard that always succeeds** (`env_rule_of_guard`): with the source
guard `one` and the constraint `bind []`, L1 gives `SourceLevel.env_rule`'s conclusion, from
`env_rule`'s premises, without using `env_rule`.

**The standard three-way merges** (W4): `merge3_same` (no reader has a private choice),
`MergeExt3.of_reads` (each reader's read set at every fuel is the protected set `X` and its own
private roots, the private parts pairwise disjoint; every reader monotone at a fixed valuation).
-/

namespace Cleap.Bridge.PairEnvGuard

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx)
open Cleap.Bridge.PairComplete (rootOf)
open Cleap.Bridge.PairSourceLemma
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv

/-! ## The source side -/

/-- **J5, step 4, with a guard.** A guarded pair under shared bindings observes the pairs of total
values that its two fields derive under **one** environment of the bindings in which the guard
derives success. -/
theorem obs_lets_guard_pair_iff {Γ : Ctx} {a b : Ty} (bs : Binds Γ) (ec : Tm Γ .bit)
    (e₁ : Tm Γ a) (e₂ : Tm Γ b) (u : Val a) (v : Val b) :
    Obs (lets bs (.guard ec (.pair e₁ e₂))) (.pair u v) ↔
      Total u ∧ Total v ∧ ∃ ρ, DerivesB bs ρ ∧ Derives ρ ec .one ∧ Derives ρ e₁ u ∧ Derives ρ e₂ v := by
  unfold Obs
  rw [derives_lets_iff, Total.pair_iff]
  constructor
  · rintro ⟨⟨tu, tv⟩, ρ, hb, h⟩
    rcases Derives.guard_iff.mp h with hb' | ⟨hc, hp⟩
    · cases hb'
    obtain ⟨d₁, d₂⟩ := Derives.pair_pair_iff.mp hp
    exact ⟨tu, tv, ρ, hb, hc, d₁, d₂⟩
  · rintro ⟨tu, tv, ρ, hb, hc, d₁, d₂⟩
    exact ⟨⟨tu, tv⟩, ρ, hb, Derives.guard_iff.mpr (.inr ⟨hc, Derives.pair_pair_iff.mpr ⟨d₁, d₂⟩⟩)⟩

/-! ## The program side -/

section Prog

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]

/-- A guarded pair term's instances: the constraint holds and both fields answer, under one
valuation. Any constraint: an atom never holds in the binding meaning, and its gate cuts. -/
theorem instance_guard_mk_iff (σ : Valuation) (g : ID) (c : Constraint) (a : α₁) (b : α₂)
    (u : β₁) (v : β₂) :
    Instance σ (Prod.L.guard g c (.mk a b)) (u, v) ↔
      c.holds σ = true ∧ Instance σ a u ∧ Instance σ b v := by
  show c.gate σ (Semantics.sem σ (Prod.L.mk a b)) = .value (u, v) ↔ _
  constructor
  · intro h
    obtain ⟨hh, hs⟩ := Constraint.gate_value h
    exact ⟨hh, (Cleap.Std.ProdJoint.joint_instance σ a b u v).1 hs⟩
  · rintro ⟨hh, hu, hv⟩
    rw [Constraint.gate_eq_of_holds hh]
    exact (Cleap.Std.ProdJoint.joint_instance σ a b u v).2 ⟨hu, hv⟩

/-- The answers of a program that is a guarded pair at every fuel. -/
theorem answers_guard_mk_iff {S : TypingCtx} {P : Program (Prod.L α₁ α₂)} {g : Nat → ID}
    {C : Nat → Constraint} {A : Nat → α₁} {B : Nat → α₂}
    (hP : ∀ n, P n Supply.root = .guard (g n) (C n) (.mk (A n) (B n))) (u : β₁) (v : β₂) :
    answers S P (u, v) ↔
      ∃ n σ, OK S σ ∧ (C n).holds σ = true ∧ Instance σ (A n) u ∧ Instance σ (B n) v := by
  constructor
  · rintro ⟨n, σ, c, w, h⟩
    have h' : Instance σ (P n Supply.root) (u, v) := h
    rw [hP, instance_guard_mk_iff] at h'
    exact ⟨n, σ, ⟨c, w⟩, h'⟩
  · rintro ⟨n, σ, ⟨c, w⟩, h⟩
    refine ⟨n, σ, c, w, ?_⟩
    show Instance σ (P n Supply.root) (u, v)
    rw [hP, instance_guard_mk_iff]; exact h

end Prog

/-! ## Locality and fuel for a guard -/

/-- **A guard reads only `K`**: its constraint's truth is the same under two coherent, well-typed
valuations that agree on `K`'s subtrees. -/
def ReadsG (S : TypingCtx) (K : Roots) (c : Constraint) : Prop :=
  ∀ σ₁ σ₂, OK S σ₁ → OK S σ₂ → AgreeRoots K σ₁ σ₂ → c.holds σ₁ = c.holds σ₂

theorem ReadsG.mono {S : TypingCtx} {K L : Roots} {c : Constraint} (h : ReadsG S K c)
    (hs : ∀ p, p ∈ K → p ∈ L) : ReadsG S L c :=
  fun σ₁ σ₂ h₁ h₂ ha => h σ₁ σ₂ h₁ h₂ (ha.mono hs)

/-- A binding guard supported by `K` (its IDs and alias targets) reads `K`. -/
theorem readsG_bind {S : TypingCtx} {K : Roots} {bs : KicsLean.Binds}
    (h : PairComplete.bsupp K bs) : ReadsG S K (.bind bs) :=
  fun _ _ _ _ ha => satB_agreeR ha bs h

/-- An atom never holds in the binding meaning, so it reads nothing. -/
theorem readsG_atom {S : TypingCtx} (a : LinAtom) : ReadsG S [] (.atom a) :=
  fun _ _ _ _ _ => rfl

/-- **W5 for a guard.** The constraint, once it holds at fuel `n` under `σ`, holds at every larger
fuel under the same `σ`. -/
def MonoG (S : TypingCtx) (C : Nat → Constraint) : Prop :=
  ∀ n m σ, n ≤ m → OK S σ → (C n).holds σ = true → (C m).holds σ = true

/-- A guard that does not depend on fuel is monotone. -/
theorem MonoG.const (S : TypingCtx) (c : Constraint) : MonoG S (fun _ => c) :=
  fun _ _ _ _ _ h => h

/-! ## Three readers: the merge obligation -/

section Merge3

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]

/-- **W2, step 3.** The guard's extension and the two fields' extensions of one realisation merge
into **one** fuel and valuation at which the constraint holds and both fields answer. -/
def MergeExt3 (S : TypingCtx) (ExtG Ext : Nat → Valuation → Nat → Valuation → Prop)
    (C : Nat → Constraint) (A : Nat → α₁) (B : Nat → α₂) : Prop :=
  ∀ n₀ σ₀ n₃ σ₃ n₁ σ₁ (u : β₁) n₂ σ₂ (v : β₂), OK S σ₀ → OK S σ₃ → OK S σ₁ → OK S σ₂ →
    ExtG n₀ σ₀ n₃ σ₃ → Ext n₀ σ₀ n₁ σ₁ → Ext n₀ σ₀ n₂ σ₂ →
    (C n₃).holds σ₃ = true → Instance σ₁ (A n₁) u → Instance σ₂ (B n₂) v →
    ∃ n σ, OK S σ ∧ (C n).holds σ = true ∧ Instance σ (A n) u ∧ Instance σ (B n) v

/-- Three readers that all keep the realisation merge trivially. -/
theorem merge3_same {S : TypingCtx} {C : Nat → Constraint} {A : Nat → α₁} {B : Nat → α₂} :
    MergeExt3 (β₁ := β₁) (β₂ := β₂) S extSame extSame C A B := by
  intro n₀ σ₀ n₃ σ₃ n₁ σ₁ u n₂ σ₂ v h₀ _ _ _ e₃ e₁ e₂ hc i₁ i₂
  obtain ⟨rfl, rfl⟩ := e₃
  obtain ⟨rfl, rfl⟩ := e₁
  obtain ⟨rfl, rfl⟩ := e₂
  exact ⟨_, _, h₀, hc, i₁, i₂⟩

/-- **W4, by roots, for three readers (J1, J3, J4).** Each reader reads, at every fuel, the
protected roots `X` and its own private roots (`KG`, `KA`, `KB`); the private parts are pairwise
disjoint and disjoint from `X`; every reader is monotone at a fixed valuation. Extensions that keep
`X` then merge: raise the three witnesses to the largest fuel under their own valuations (J1), and
take each reader's private roots from its own witness, `X` from the realisation's (J3). -/
theorem MergeExt3.of_reads {S : TypingCtx} {X : Roots} {C : Nat → Constraint} {A : Nat → α₁}
    {B : Nat → α₂} (KG KA KB : Nat → Roots) (hG : ∀ n, ReadsG S (X ++ KG n) (C n))
    (hA : ∀ n, Reads S (X ++ KA n) (A n)) (hB : ∀ n, Reads S (X ++ KB n) (B n))
    (dGX : ∀ n p, p ∈ KG n → p ∉ X) (dAX : ∀ n p, p ∈ KA n → p ∉ X)
    (dGA : ∀ n p, p ∈ KG n → p ∉ KA n) (dGB : ∀ n p, p ∈ KG n → p ∉ KB n)
    (dAB : ∀ n p, p ∈ KA n → p ∉ KB n)
    (mG : MonoG S C) (mA : Mono (β := β₁) S A) (mB : Mono (β := β₂) S B) :
    MergeExt3 (β₁ := β₁) (β₂ := β₂) S (extAgree X) (extAgree X) C A B := by
  intro n₀ σ₀ n₃ σ₃ n₁ σ₁ u n₂ σ₂ v _ h₃ h₁ h₂ e₃ e₁ e₂ hc i₁ i₂
  -- J1: raise each witness at its own valuation.
  let n := max n₃ (max n₁ n₂)
  have hc' : (C n).holds σ₃ = true := mG n₃ n σ₃ (Nat.le_max_left _ _) h₃ hc
  have j₁ : Instance σ₁ (A n) u :=
    mA n₁ n σ₁ u (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) h₁ i₁
  have j₂ : Instance σ₂ (B n) v :=
    mB n₂ n σ₂ v (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h₂ i₂
  -- J3: each reader's private roots from its own witness, `X` from the realisation's.
  let σ := merge (KG n) σ₃ (merge (KA n) σ₁ σ₂)
  have hσ : OK S σ := merge_ok h₃ (merge_ok h₁ h₂)
  -- On `X` every witness agrees with the realisation.
  have onX : ∀ i, rootOf i ∈ X → σ i = σ₂ i := by
    intro i hi
    have g : rootOf i ∉ KG n := fun h => dGX n _ h hi
    have a : rootOf i ∉ KA n := fun h => dAX n _ h hi
    show (if rootOf i ∈ KG n then σ₃ i else if rootOf i ∈ KA n then σ₁ i else σ₂ i) = σ₂ i
    rw [ite_eq_right g, ite_eq_right a]
  have aG : AgreeRoots (X ++ KG n) σ σ₃ := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · rw [onX i h, e₂ i h, e₃ i h]
    · exact ite_eq_left h
  have aA : AgreeRoots (X ++ KA n) σ σ₁ := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · rw [onX i h, e₂ i h, e₁ i h]
    · show (if rootOf i ∈ KG n then σ₃ i else if rootOf i ∈ KA n then σ₁ i else σ₂ i) = σ₁ i
      rw [ite_eq_right (fun g => dGA n _ g h), ite_eq_left h]
  have aB : AgreeRoots (X ++ KB n) σ σ₂ := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact onX i h
    · show (if rootOf i ∈ KG n then σ₃ i else if rootOf i ∈ KA n then σ₁ i else σ₂ i) = σ₂ i
      rw [ite_eq_right (fun g => dGB n _ g h), ite_eq_right (fun a => dAB n _ a h)]
  refine ⟨n, σ, hσ, ?_, (hA n).instance h₁ hσ aA.symm j₁, (hB n).instance h₂ hσ aB.symm j₂⟩
  rw [hG n σ σ₃ hσ h₃ aG]; exact hc'

end Merge3

/-! ## L1: the environment rule with a guard reader -/

section Rule

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]
variable {a b : Ty} [Faithful β₁ a] [Faithful β₂ b]

/-- **L1, the environment rule with a guard as a third reader (W2, W3).** A program that is
`guard (g n) (C n) (mk (A n) (B n))` at every fuel pairs with `lets bs (ec &> (e₁, e₂))` when:

* `hbs`: under every valuation the shared bindings derive their realisation `env n σ`;
* `hbc`: every environment of the bindings in which the guard **and** both fields derive is below
  some realisation (W3: nothing else is asked to be realised);
* `sG`: where the constraint holds, the guard derives success in the realisation;
* `sA`, `sB`: an answer of a field derives, in its realisation, its encoding;
* `cG`: the guard's success in a realisation `(n₀, σ₀)` is the constraint's truth at an extension
  (`ExtG`) of it;
* `cA`, `cB`: a field's derivation in a realisation is an answer at an extension (`Ext`) of it;
* `hm`: the three extensions merge into one fuel and valuation (`MergeExt3`). -/
theorem SourceLevel.env_guard_rule {S : TypingCtx} {P : Program (Prod.L α₁ α₂)} {g : Nat → ID}
    {C : Nat → Constraint} {A : Nat → α₁} {B : Nat → α₂}
    (hP : ∀ n, P n Supply.root = .guard (g n) (C n) (.mk (A n) (B n))) {Γ : Ctx} (bs : Binds Γ)
    (ec : Tm Γ .bit) (e₁ : Tm Γ a) (e₂ : Tm Γ b) (env : Nat → Valuation → Env Γ)
    (ExtG Ext : Nat → Valuation → Nat → Valuation → Prop)
    (hbs : ∀ n σ, OK S σ → DerivesB bs (env n σ))
    (hbc : ∀ ρ (u : β₁) (v : β₂), DerivesB bs ρ → Derives ρ ec .one →
      Derives ρ e₁ (Faithful.enc u) → Derives ρ e₂ (Faithful.enc v) →
      ∃ n σ, OK S σ ∧ Env.Le ρ (env n σ))
    (sG : ∀ n σ, OK S σ → (C n).holds σ = true → Derives (env n σ) ec .one)
    (sA : ∀ n σ (u : β₁), OK S σ → Instance σ (A n) u → Derives (env n σ) e₁ (Faithful.enc u))
    (sB : ∀ n σ (v : β₂), OK S σ → Instance σ (B n) v → Derives (env n σ) e₂ (Faithful.enc v))
    (cG : ∀ n₀ σ₀, OK S σ₀ → Derives (env n₀ σ₀) ec .one →
      ∃ n σ, OK S σ ∧ ExtG n₀ σ₀ n σ ∧ (C n).holds σ = true)
    (cA : ∀ n₀ σ₀ (u : β₁), OK S σ₀ → Derives (env n₀ σ₀) e₁ (Faithful.enc u) →
      ∃ n σ, OK S σ ∧ Ext n₀ σ₀ n σ ∧ Instance σ (A n) u)
    (cB : ∀ n₀ σ₀ (v : β₂), OK S σ₀ → Derives (env n₀ σ₀) e₂ (Faithful.enc v) →
      ∃ n σ, OK S σ ∧ Ext n₀ σ₀ n σ ∧ Instance σ (B n) v)
    (hm : MergeExt3 (β₁ := β₁) (β₂ := β₂) S ExtG Ext C A B) :
    SourceLevel S (lets bs (.guard ec (.pair e₁ e₂))) Faithful.enc P := by
  -- Since step V11: the meaning-free core (`PairEnvJoint.env_core`) with the guard reader the
  -- constraint's truth and the result reader both fields' instances.
  let G : Nat → Valuation → Prop := fun n σ => (C n).holds σ = true
  let R : Nat → Valuation → β₁ × β₂ → Prop := fun n σ w => Instance σ (A n) w.1 ∧ Instance σ (B n) w.2
  have core := PairEnvJoint.env_core (β := β₁ × β₂) bs ec (.pair e₁ e₂) env G R hbs
    (fun ρ w hb dc de => by
      rw [enc_pair] at de
      obtain ⟨d₁, d₂⟩ := Derives.pair_pair_iff.mp de
      exact hbc ρ w.1 w.2 hb dc d₁ d₂)
    sG
    (fun n σ w hσ ⟨ia, ib⟩ => by
      rw [enc_pair]; exact Derives.pair_pair_iff.mpr ⟨sA n σ w.1 hσ ia, sB n σ w.2 hσ ib⟩)
    (fun n₀ σ₀ w h₀ dc de => by
      rw [enc_pair] at de
      obtain ⟨d₁, d₂⟩ := Derives.pair_pair_iff.mp de
      -- Each reader extends the realisation; one merge of all three.
      obtain ⟨n₃, σ₃, h₃, x₃, hc⟩ := cG n₀ σ₀ h₀ dc
      obtain ⟨n₁, σ₁, h₁, x₁, i₁⟩ := cA n₀ σ₀ w.1 h₀ d₁
      obtain ⟨n₂, σ₂, h₂, x₂, i₂⟩ := cB n₀ σ₀ w.2 h₀ d₂
      obtain ⟨n, σ, hσ, hh, ia, ib⟩ := hm n₀ σ₀ n₃ σ₃ n₁ σ₁ w.1 n₂ σ₂ w.2 h₀ h₃ h₁ h₂ x₃ x₁ x₂ hc i₁ i₂
      exact ⟨n, σ, hσ, hh, ia, ib⟩)
  rintro ⟨u, v⟩
  rw [core (u, v), answers_guard_mk_iff hP]

/-! ### `env_rule` as the case of a guard that always succeeds -/

/-- A guard that always succeeds: `one &> e` observes what `e` observes. -/
theorem obs_lets_guard_one_iff {Γ : Ctx} {c : Ty} (bs : Binds Γ) (e : Tm Γ c) (w : Val c) :
    Obs (lets bs (.guard .one e)) w ↔ Obs (lets bs e) w := by
  unfold Obs
  rw [derives_lets_iff, derives_lets_iff]
  constructor
  · rintro ⟨t, ρ, hb, h⟩
    rcases Derives.guard_iff.mp h with rfl | ⟨-, he⟩
    · cases t
    · exact ⟨t, ρ, hb, he⟩
  · rintro ⟨t, ρ, hb, he⟩
    exact ⟨t, ρ, hb, Derives.guard_iff.mpr (.inr ⟨.one, he⟩)⟩

/-- **L1 ⇒ `env_rule`.** `SourceLevel.env_rule`'s conclusion from its premises, through L1 with the
source guard `one`, the constraint `bind []` (which always holds) and `extSame` for the guard:
the guard reader keeps the realisation and adds nothing to the merge. `env_rule` is not used. -/
theorem env_rule_of_guard {S : TypingCtx} {P : Program (Prod.L α₁ α₂)} {A : Nat → α₁}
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
  -- The guarded program: `bind []` in front of `P`.
  let P' : Program (Prod.L α₁ α₂) := fun n s => .guard (.prog []) (.bind []) (P n s)
  have hP' : ∀ n, P' n Supply.root = .guard (.prog []) (.bind []) (.mk (A n) (B n)) :=
    fun n => by show Prod.L.guard _ _ (P n Supply.root) = _; rw [hP]
  have htrue : ∀ σ, (Constraint.bind []).holds σ = true := fun _ => rfl
  have h' : SourceLevel S (lets bs (.guard .one (.pair e₁ e₂))) Faithful.enc P' :=
    SourceLevel.env_guard_rule hP' bs .one e₁ e₂ env extSame Ext hbs
      (fun ρ u v hb _ d₁ d₂ => hbc ρ u v hb d₁ d₂) (fun _ _ _ _ => .one) sA sB
      (fun n₀ σ₀ h₀ _ => ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩, htrue σ₀⟩) cA cB
      (by
        intro n₀ σ₀ n₃ σ₃ n₁ σ₁ u n₂ σ₂ v h₀ _ h₁ h₂ _ x₁ x₂ _ i₁ i₂
        obtain ⟨n, σ, hσ, ia, ib⟩ := hm n₀ σ₀ n₁ σ₁ u n₂ σ₂ v h₀ h₁ h₂ x₁ x₂ i₁ i₂
        exact ⟨n, σ, hσ, htrue σ, ia, ib⟩)
  rintro ⟨u, v⟩
  rw [← obs_lets_guard_one_iff, h' (u, v), answers_guard_mk_iff hP' u v, answers_mk_iff hP]
  constructor
  · rintro ⟨n, σ, ⟨c, w⟩, -, ia, ib⟩; exact ⟨n, σ, c, w, ia, ib⟩
  · rintro ⟨n, σ, c, w, ia, ib⟩; exact ⟨n, σ, ⟨c, w⟩, htrue σ, ia, ib⟩

end Rule

end Cleap.Bridge.PairEnvGuard

/-! ## Axioms (pinned; M4) -/

/-- info: 'Cleap.Bridge.PairEnvGuard.SourceLevel.env_guard_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuard.SourceLevel.env_guard_rule
/-- info: 'Cleap.Bridge.PairEnvGuard.env_rule_of_guard' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuard.env_rule_of_guard
/-- info: 'Cleap.Bridge.PairEnvGuard.MergeExt3.of_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvGuard.MergeExt3.of_reads
