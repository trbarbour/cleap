import KicsLean.RigidMono
import KicsLean.RigidGood
theorem CleapLibraryModule.KicsLean.RigidCond.runtime : True := trivial

/-!
# KicsLean.RigidCond: the condition-first checked conditional (D35, TASK-E2)

`if h : p ys then f xs h else failed`, with `f` called rigidly, makes known the arguments `ys`
that the condition mentions, decides `p` on each ground alternative, fails where it is false,
and only where it holds makes the other arguments known and calls `f` (TASK-E2 K1). With one
value argument, or a condition on both of two, this is `rigidDec`/`rigidDec2` (A6). With a
condition on one of two arguments it is `rigidCond2a` (the first) or `rigidCond2b` (the
second), defined in `KicsLean/Rigid.lean`.

The theorems of TASK-E2, for both combinators:

| Id | Statement | Theorems |
| --- | --- | --- |
| A1 | adequacy on embedded arguments | `rigidCond2a_embed_pos`, `…_neg`, `rigidCond2b_embed_pos`, `…_neg` |
| A2 | monotone in fuel and arguments | `rigidCond2a_mono'`, `rigidCond2b_mono'` |
| A3 | goodness preserved | `rigidCond2a_good'`, `rigidCond2b_good'` |
| A4 | soundness under a coherent valuation | `rigidCond2a_sound`, `rigidCond2b_sound` |
| A5 | completeness, with the fuel bound: only the condition's argument when it fails | `rigidCond2a_complete_pos`, `…_neg`, `rigidCond2b_complete_pos`, `…_neg` |
| A6 | agreement with the strict call when the condition mentions every argument | `rigidDec2_condFirst`, `rigidDec_condFirst` (by `rfl`) |
| A7 | refinement of the strict call: its values are values, and a false condition on a ground alternative is `fail` whatever the other argument | `rigidCond2a_of_strict`, `rigidCond2b_of_strict`, and (second half) `rigidCond2a_embed_neg`, `rigidCond2b_embed_neg` |

A7's first half needs the fuel bound of the argument outside the condition: the laws of `known`
(`KnownLaws`) bound fuel only from below (A5), so "the strict call has a value" does not by
itself give enough fuel for the reordered call. Every theorem uses at most `propext` and
`Quot.sound` (pinned in `Cleap/Tests/Precondition.lean`).
-/

namespace KicsLean

/-! ## A6: the strict calls are the condition-first reading when the condition mentions every
argument -/

theorem rigidDec_condFirst {A C AL CL : Type} [Known AL A] [NonDet CL] [Embed C CL]
    {p : A → Prop} [DecidablePred p] (f : (a : A) → p a → C) (n : Nat) (x : AL) :
    (rigidDec f n x : CL) = known n x (fun a => if h : p a then embed (f a h) else NonDet.fail) :=
  rfl

theorem rigidDec2_condFirst {A B C AL BL CL : Type} [Known AL A] [Known BL B] [NonDet CL]
    [Embed C CL] {p : A → B → Prop} [∀ a b, Decidable (p a b)]
    (f : (a : A) → (b : B) → p a b → C) (n : Nat) (x : AL) (y : BL) :
    (rigidDec2 f n x y : CL) =
      known n x (fun a => known n y (fun b =>
        if h : p a b then embed (f a b h) else NonDet.fail)) :=
  rfl

section Laws

variable {A B C AL BL CL : Type}
  [NonDet AL] [Known AL A] [Embed A AL] [ApproxOrder AL] [Semantics AL A] [ScopeShape AL]
  [FuelNeed AL] [KnownLaws AL A]
  [NonDet BL] [Known BL B] [Embed B BL] [ApproxOrder BL] [Semantics BL B] [ScopeShape BL]
  [FuelNeed BL] [KnownLaws BL B]
  [NonDet CL] [Embed C CL]

/-! ## A1: adequacy -/

theorem rigidCond2a_embed_pos {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) (n : Nat) (a : A) (b : B) (h : p a) :
    (rigidCond2a f n (embed a : AL) (embed b : BL) : CL) = embed (f a b h) := by
  unfold rigidCond2a
  rw [KnownLaws.known_embed, dite_eq_left h, KnownLaws.known_embed]

omit [NonDet BL] [Embed B BL] [ApproxOrder BL] [Semantics BL B] [ScopeShape BL] [FuelNeed BL]
  [KnownLaws BL B] in
theorem rigidCond2a_embed_neg {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) (n : Nat) (a : A) (y : BL) (h : ¬ p a) :
    (rigidCond2a f n (embed a : AL) y : CL) = NonDet.fail := by
  unfold rigidCond2a
  rw [KnownLaws.known_embed, dite_eq_right h]

theorem rigidCond2b_embed_pos {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) (n : Nat) (a : A) (b : B) (h : p b) :
    (rigidCond2b f n (embed a : AL) (embed b : BL) : CL) = embed (f a b h) := by
  unfold rigidCond2b
  rw [KnownLaws.known_embed, dite_eq_left h, KnownLaws.known_embed]

omit [NonDet AL] [Embed A AL] [ApproxOrder AL] [Semantics AL A] [ScopeShape AL] [FuelNeed AL]
  [KnownLaws AL A] in
/-- A1, negative, and A7's second half: a false condition on the ground second argument is
`fail`, whatever the first argument is. -/
theorem rigidCond2b_embed_neg {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) (n : Nat) (x : AL) (b : B) (h : ¬ p b) :
    (rigidCond2b f n x (embed b : BL) : CL) = NonDet.fail := by
  unfold rigidCond2b
  rw [KnownLaws.known_embed, dite_eq_right h]

/-! ## A4: soundness -/

section Sound

variable [Semantics CL C] [SemTarget CL C] [ScopeShape CL] [EmbedLaws C CL] {σ : Valuation}

theorem rigidCond2a_sound (hσ : Coherent σ) {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) {n : Nat} {x : AL} {y : BL} {v : C}
    (h : Semantics.sem σ (rigidCond2a f n x y : CL) = .value v) :
    ∃ a b, ∃ hp : p a, Semantics.sem σ x = .value a ∧ Semantics.sem σ y = .value b ∧
      v = f a b hp := by
  obtain ⟨a, ha, h⟩ := KnownLaws.known_sound hσ h
  by_cases hp : p a
  · rw [dite_eq_left hp] at h
    obtain ⟨b, hb, h⟩ := KnownLaws.known_sound hσ h
    rw [EmbedLaws.sem_embed] at h
    cases h
    exact ⟨a, b, hp, ha, hb, rfl⟩
  · rw [dite_eq_right hp] at h
    exact absurd h sem_fail_ne

theorem rigidCond2b_sound (hσ : Coherent σ) {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) {n : Nat} {x : AL} {y : BL} {v : C}
    (h : Semantics.sem σ (rigidCond2b f n x y : CL) = .value v) :
    ∃ a b, ∃ hp : p b, Semantics.sem σ x = .value a ∧ Semantics.sem σ y = .value b ∧
      v = f a b hp := by
  obtain ⟨b, hb, h⟩ := KnownLaws.known_sound hσ h
  by_cases hp : p b
  · rw [dite_eq_left hp] at h
    obtain ⟨a, ha, h⟩ := KnownLaws.known_sound hσ h
    rw [EmbedLaws.sem_embed] at h
    cases h
    exact ⟨a, b, hp, ha, hb, rfl⟩
  · rw [dite_eq_right hp] at h
    exact absurd h sem_fail_ne

/-! ## A5: completeness, with the fuel each outcome needs -/

theorem rigidCond2a_complete_pos (hσ : Coherent σ) {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) {n : Nat} {x : AL} {y : BL} {a : A} {b : B}
    (ha : Semantics.sem σ x = .value a) (hb : Semantics.sem σ y = .value b)
    (hnx : FuelNeed.need σ x ≤ n) (hny : FuelNeed.need σ y ≤ n) (hp : p a) :
    Semantics.sem σ (rigidCond2a f n x y : CL) = .value (f a b hp) := by
  unfold rigidCond2a
  rw [KnownLaws.known_complete hσ ha hnx, dite_eq_left hp, KnownLaws.known_complete hσ hb hny,
    EmbedLaws.sem_embed]

omit [NonDet BL] [Embed B BL] [ApproxOrder BL] [Semantics BL B] [ScopeShape BL] [FuelNeed BL]
  [KnownLaws BL B] [ScopeShape CL] [EmbedLaws C CL] in
/-- A false condition needs only the fuel of the argument it mentions. -/
theorem rigidCond2a_complete_neg (hσ : Coherent σ) {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) {n : Nat} {x : AL} (y : BL) {a : A}
    (ha : Semantics.sem σ x = .value a) (hnx : FuelNeed.need σ x ≤ n) (hp : ¬ p a) :
    Semantics.sem σ (rigidCond2a f n x y : CL) = .fail := by
  unfold rigidCond2a
  rw [KnownLaws.known_complete hσ ha hnx, dite_eq_right hp, SemTarget.sem_fail]

theorem rigidCond2b_complete_pos (hσ : Coherent σ) {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) {n : Nat} {x : AL} {y : BL} {a : A} {b : B}
    (ha : Semantics.sem σ x = .value a) (hb : Semantics.sem σ y = .value b)
    (hnx : FuelNeed.need σ x ≤ n) (hny : FuelNeed.need σ y ≤ n) (hp : p b) :
    Semantics.sem σ (rigidCond2b f n x y : CL) = .value (f a b hp) := by
  unfold rigidCond2b
  rw [KnownLaws.known_complete hσ hb hny, dite_eq_left hp, KnownLaws.known_complete hσ ha hnx,
    EmbedLaws.sem_embed]

omit [NonDet AL] [Embed A AL] [ApproxOrder AL] [Semantics AL A] [ScopeShape AL] [FuelNeed AL]
  [KnownLaws AL A] [ScopeShape CL] [EmbedLaws C CL] in
/-- A false condition needs only the fuel of the argument it mentions: the first argument
need not have a value at all. -/
theorem rigidCond2b_complete_neg (hσ : Coherent σ) {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) {n : Nat} (x : AL) {y : BL} {b : B}
    (hb : Semantics.sem σ y = .value b) (hny : FuelNeed.need σ y ≤ n) (hp : ¬ p b) :
    Semantics.sem σ (rigidCond2b f n x y : CL) = .fail := by
  unfold rigidCond2b
  rw [KnownLaws.known_complete hσ hb hny, dite_eq_right hp, SemTarget.sem_fail]

/-! ## A7: refinement of the strict call -/

/-- Every value of the strict call `rigidDec2` (the condition read on both arguments) is a
value of the condition-first call, given the fuel bound of the argument outside the
condition. -/
theorem rigidCond2a_of_strict (hσ : Coherent σ) {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) {n : Nat} {x : AL} {y : BL} {v : C}
    (hnx : FuelNeed.need σ x ≤ n) (hny : FuelNeed.need σ y ≤ n)
    (h : Semantics.sem σ (rigidDec2 (p := fun a _ => p a) f n x y : CL) = .value v) :
    Semantics.sem σ (rigidCond2a f n x y : CL) = .value v := by
  obtain ⟨a, b, hp, ha, hb, rfl⟩ := rigidDec2_sound hσ (p := fun a _ => p a) f h
  exact rigidCond2a_complete_pos hσ f ha hb hnx hny hp

theorem rigidCond2b_of_strict (hσ : Coherent σ) {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) {n : Nat} {x : AL} {y : BL} {v : C}
    (hnx : FuelNeed.need σ x ≤ n) (hny : FuelNeed.need σ y ≤ n)
    (h : Semantics.sem σ (rigidDec2 (p := fun _ b => p b) f n x y : CL) = .value v) :
    Semantics.sem σ (rigidCond2b f n x y : CL) = .value v := by
  obtain ⟨a, b, hp, ha, hb, rfl⟩ := rigidDec2_sound hσ (p := fun _ b => p b) f h
  exact rigidCond2b_complete_pos hσ f ha hb hnx hny hp

end Sound

end Laws

/-! ## A2: monotonicity, from law A2 alone (as `KicsLean.RigidMono`) -/

section Mono

variable {A B C AL BL CL : Type} [Known AL A] [Known BL B] [ApproxOrder AL] [ApproxOrder BL]
  [KnownMono AL A] [KnownMono BL B]
  [NonDet CL] [Embed C CL] [ApproxOrder CL] [ApproxRefl CL] [MonoTarget CL]

theorem rigidCond2a_mono' {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) {n m : Nat} {x x' : AL} {y y' : BL} (hnm : n ≤ m)
    (hx : ApproxOrder.le x x') (hy : ApproxOrder.le y y') :
    ApproxOrder.le (rigidCond2a f n x y : CL) (rigidCond2a f m x' y') :=
  KnownMono.known_mono hnm hx fun a => by
    by_cases h : p a
    · rw [dite_eq_left h, dite_eq_left h]
      exact KnownMono.known_mono hnm hy fun _ => ApproxRefl.refl _
    · rw [dite_eq_right h, dite_eq_right h]; exact ApproxRefl.refl _

theorem rigidCond2b_mono' {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) {n m : Nat} {x x' : AL} {y y' : BL} (hnm : n ≤ m)
    (hx : ApproxOrder.le x x') (hy : ApproxOrder.le y y') :
    ApproxOrder.le (rigidCond2b f n x y : CL) (rigidCond2b f m x' y') :=
  KnownMono.known_mono hnm hy fun b => by
    by_cases h : p b
    · rw [dite_eq_left h, dite_eq_left h]
      exact KnownMono.known_mono hnm hx fun _ => ApproxRefl.refl _
    · rw [dite_eq_right h, dite_eq_right h]; exact ApproxRefl.refl _

end Mono

/-! ## A3: goodness, from law A3 alone (as `KicsLean.RigidGood`) -/

section Good

variable {A B C AL BL CL : Type} [NonDet AL] [NonDet BL] [Known AL A] [Known BL B]
  [ScopeShape AL] [ScopeShape BL] [KnownSW AL A] [KnownSW BL B]
  [NonDet CL] [Embed C CL] [ScopeShape CL] [EmbedSW C CL]

theorem rigidCond2a_good' {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) (n : Nat) {Γ : Scope} {x : AL} {y : BL}
    (hx : GoodS Γ x) (hy : GoodS Γ y) : GoodS Γ (rigidCond2a f n x y : CL) :=
  KnownSW.known_sw GuardOK.mono hx fun _ hs a => by
    by_cases h : p a
    · rw [dite_eq_left h]
      exact KnownSW.known_sw GuardOK.mono (ScopeShape.weaken GuardOK.mono hs hy) fun _ _ _ =>
        EmbedSW.sw_embed _ _ _
    · rw [dite_eq_right h]; exact ScopeShape.fail

theorem rigidCond2b_good' {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) (n : Nat) {Γ : Scope} {x : AL} {y : BL}
    (hx : GoodS Γ x) (hy : GoodS Γ y) : GoodS Γ (rigidCond2b f n x y : CL) :=
  KnownSW.known_sw GuardOK.mono hy fun _ hs b => by
    by_cases h : p b
    · rw [dite_eq_left h]
      exact KnownSW.known_sw GuardOK.mono (ScopeShape.weaken GuardOK.mono hs hx) fun _ _ _ =>
        EmbedSW.sw_embed _ _ _
    · rw [dite_eq_right h]; exact ScopeShape.fail

end Good

end KicsLean
