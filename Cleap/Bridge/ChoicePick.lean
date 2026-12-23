import Cleap.Bridge.DetBind
import KicsLean.Meaning
library_module bridge

/-!
# Cleap.Bridge.ChoicePick: the value of a shared binary choice, picked by one decision (step G10.1)

doc/TASK-G10.md Y1, Y2, Y5; Fable's ruling on G10 (2). A binding `let z := ea ? eb` whose two
alternatives are deterministic (`DetT ea fa`, `DetT eb fb`) consumes **one** root `p`, its decision
root. Its realisation is the value the decision at `p` picks (`pick σ p (fa ρ) (fb ρ)`): the left
alternative's value for the decision `0`, the right one's for `1`, and `⊥` while the root is
undecided. Every read of `z` reads this one value under one valuation, so the two fields of `(z, z)`
cannot come from different decisions.

* `Val.leB`: the information order as a Boolean (`leB_iff`), so that the realising root assignment
  can choose the decision from a value, constructively (no choice principle).
* `pick`, `pick_of_dec`: the value one decision picks between two.
* `Alts` (step G11.4): a tree of alternatives with one root for each binary choice; `Alts.val` the
  value the decisions pick, `Alts.derives_val` that the source derives it, and `Alts.le_val` that
  every derived value is below the one its decisions (`Alts.asg`) pick.

Lean core, the source semantics and the meaning of a decision only.
-/

namespace Cleap.Bridge.ChoicePick

open Cleap.Source
open Cleap.Bridge.DetBind (DetT)
open KicsLean (Valuation)

/-- **The information order, decided.** -/
def leB : {a : Ty} → Val a → Val a → Bool
  | _, .bot, _ => true
  | _, .zero, .zero => true
  | _, .one, .one => true
  | _, .pair v₁ v₂, .pair w₁ w₂ => leB v₁ w₁ && leB v₂ w₂
  | _, .nzero, .nzero => true
  | _, .succ v, .succ w => leB v w
  | _, _, _ => false

theorem leB_of_le : {a : Ty} → {v w : Val a} → v ⊑ w → leB v w = true
  | _, _, _, .bot => by cases ‹Val _› <;> rfl
  | _, _, _, .zero => rfl
  | _, _, _, .one => rfl
  | _, _, _, .pair h₁ h₂ => by simp only [leB, leB_of_le h₁, leB_of_le h₂, Bool.and_self]
  | _, _, _, .nzero => rfl
  | _, _, _, .succ h => by simp only [leB, leB_of_le h]

theorem le_of_leB : {a : Ty} → (v w : Val a) → leB v w = true → v ⊑ w
  | _, .bot, _, _ => .bot
  | _, .zero, .zero, _ => .zero
  | _, .one, .one, _ => .one
  | _, .pair v₁ v₂, .pair w₁ w₂, h => by
    simp only [leB, Bool.and_eq_true] at h
    exact .pair (le_of_leB v₁ w₁ h.1) (le_of_leB v₂ w₂ h.2)
  | _, .nzero, .nzero, _ => .nzero
  | _, .succ v, .succ w, h => .succ (le_of_leB v w h)
  | _, .zero, .bot, h | _, .zero, .one, h | _, .one, .bot, h | _, .one, .zero, h
  | _, .pair _ _, .bot, h | _, .nzero, .bot, h | _, .nzero, .succ _, h
  | _, .succ _, .bot, h | _, .succ _, .nzero, h => by simp [leB] at h

theorem leB_iff {a : Ty} {v w : Val a} : leB v w = true ↔ v ⊑ w :=
  ⟨le_of_leB v w, leB_of_le⟩

/-- **The value a binary choice's decision at the root `p` picks** (Y2): the left value for `0`,
the right one for `1`, `⊥` otherwise (an undecided root, or a decision that fits no alternative). -/
def pick {a : Ty} (σ : Valuation) (p : List Nat) (u v : Val a) : Val a :=
  match KicsLean.choose σ (.prog p) [0, 0] with
  | some 0 => u
  | some 1 => v
  | _ => .bot

/-- With the decision `k < 2` at the root, `pick` is the `k`-th value. -/
theorem pick_of_dec {a : Ty} {σ : Valuation} {p : List Nat} {k : Nat} (hk : k < 2)
    (h : σ (.prog p) = .app k []) (u v : Val a) : pick σ p u v = if k = 0 then u else v := by
  have hch : KicsLean.choose σ (.prog p) [0, 0] = some k := by
    unfold KicsLean.choose; rw [h]
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  unfold pick; rw [hch]
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl

/-- `pick` reads only the decision at its root. -/
theorem pick_congr {a : Ty} {σ₁ σ₂ : Valuation} {p : List Nat} (h : σ₁ (.prog p) = σ₂ (.prog p))
    (u v : Val a) : pick σ₁ p u v = pick σ₂ p u v := by
  unfold pick KicsLean.choose; rw [h]

/-- `pick` is monotone in the two values. -/
theorem pick_mono {a : Ty} (σ : Valuation) (p : List Nat) {u u' v v' : Val a} (hu : u ⊑ u')
    (hv : v ⊑ v') : pick σ p u v ⊑ pick σ p u' v' := by
  unfold pick
  split
  · exact hu
  · exact hv
  · exact .bot

/-! ## A choice among any number of alternatives, as a tree (step G11.4)

`a <|> b <|> c` keeps its binary tree (Y6): one root for each binary decision, and an alternative may
itself be a choice. `Alts e` describes the choice term `e`: where its deterministic alternatives are
and which root decides each choice. It is data beside the term, so nothing is reassociated. -/

/-- The parts of a list without repetitions (core's `List.nodup_append`, without `Quot.sound`). -/
theorem nodup_parts {α : Type} : {l r : List α} → (l ++ r).Nodup →
    l.Nodup ∧ r.Nodup ∧ ∀ q, q ∈ l → q ∉ r
  | [], _, h => ⟨.nil, h, fun _ h => nomatch h⟩
  | a :: l, r, h => by
    have h' := List.nodup_cons.mp h
    have ih := nodup_parts h'.2
    refine ⟨List.nodup_cons.mpr ⟨fun m => h'.1 (List.mem_append_left _ m), ih.1⟩, ih.2.1,
      fun q hq hr => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h'.1 (List.mem_append_right _ hr)
    · exact ih.2.2 q hq hr

/-- **The alternatives of a choice term** (Y6): a deterministic alternative, or a binary choice on
the root `p` between two such terms. -/
inductive Alts {Γ : Ctx} {a : Ty} : Tm Γ a → Type where
  | leaf {e : Tm Γ a} {f : Env Γ → Val a} (h : DetT e f) : Alts e
  | node {ea eb : Tm Γ a} (p : List Nat) (l : Alts ea) (r : Alts eb) : Alts (.choice ea eb)

namespace Alts

variable {Γ : Ctx} {a : Ty}

/-- **The value the decisions pick**, level by level: one value for the whole tree under one
valuation. -/
def val : {e : Tm Γ a} → Alts e → Valuation → Env Γ → Val a
  | _, @leaf _ _ _ f _, _, ρ => f ρ
  | _, .node p l r, σ, ρ => pick σ p (l.val σ ρ) (r.val σ ρ)

/-- **The roots reserved for the tree** (Y6): one for each binary choice, on every path. -/
def roots : {e : Tm Γ a} → Alts e → List (List Nat)
  | _, .leaf _ => []
  | _, .node p l r => p :: (l.roots ++ r.roots)

/-- **The roots demanded on the path** the valuation takes (Y6): the decisions `val` reads, a part of
the reserved ones. -/
def demanded : {e : Tm Γ a} → Alts e → Valuation → List (List Nat)
  | _, .leaf _, _ => []
  | _, .node p l r, σ =>
    p :: (match KicsLean.choose σ (.prog p) [0, 0] with
      | some 0 => l.demanded σ
      | some 1 => r.demanded σ
      | _ => [])

/-- What a path demands was reserved. -/
theorem demanded_sub : {e : Tm Γ a} → (A : Alts e) → (σ : Valuation) → ∀ q, q ∈ A.demanded σ →
    q ∈ A.roots
  | _, .leaf _, _, _, h => h
  | _, .node p l r, σ, q, h => by
    simp only [demanded, List.mem_cons] at h
    simp only [roots, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact .inl h
    · split at h
      · exact .inr (.inl (l.demanded_sub σ q h))
      · exact .inr (.inr (r.demanded_sub σ q h))
      · cases h

/-- **H3, agreement off the footprint**: two valuations that agree on the roots the first one demands
pick the same value, whatever they hold elsewhere (the reserved roots of the paths not taken
included). -/
theorem val_congr_demanded : {e : Tm Γ a} → (A : Alts e) → {σ₁ σ₂ : Valuation} →
    (∀ q, q ∈ A.demanded σ₁ → σ₁ (.prog q) = σ₂ (.prog q)) → (ρ : Env Γ) →
    A.val σ₁ ρ = A.val σ₂ ρ
  | _, .leaf _, _, _, _, _ => rfl
  | _, .node p l r, σ₁, σ₂, h, ρ => by
    have hp : KicsLean.choose σ₁ (.prog p) [0, 0] = KicsLean.choose σ₂ (.prog p) [0, 0] := by
      unfold KicsLean.choose; rw [h p List.mem_cons_self]
    simp only [val, pick, demanded] at h ⊢
    rw [← hp]
    split
    · rename_i hc
      rw [hc] at h
      exact l.val_congr_demanded (fun q hq => h q (List.mem_cons_of_mem _ hq)) ρ
    · rename_i hc
      rw [hc] at h
      exact r.val_congr_demanded (fun q hq => h q (List.mem_cons_of_mem _ hq)) ρ
    · rfl

/-- **H3, agreement off the reserved roots** (the weaker form the telescope reads). -/
theorem val_congr {e : Tm Γ a} (A : Alts e) {σ₁ σ₂ : Valuation}
    (h : ∀ q, q ∈ A.roots → σ₁ (.prog q) = σ₂ (.prog q)) (ρ : Env Γ) : A.val σ₁ ρ = A.val σ₂ ρ :=
  A.val_congr_demanded (fun q hq => h q (A.demanded_sub σ₁ q hq)) ρ

/-- The tree derives the picked value, under every valuation. -/
theorem derives_val : {e : Tm Γ a} → (A : Alts e) → (σ : Valuation) → (ρ : Env Γ) →
    Derives ρ e (A.val σ ρ)
  | _, .leaf h, _, ρ => (h.derives ρ _).mpr (Le.refl _)
  | _, .node p l r, σ, ρ => by
    show Derives ρ _ (pick σ p (l.val σ ρ) (r.val σ ρ))
    unfold pick
    split
    · exact .choiceL (l.derives_val σ ρ)
    · exact .choiceR (r.derives_val σ ρ)
    · exact .bot

/-- Whether some alternative's value is above `w`. -/
def reaches : {e : Tm Γ a} → Alts e → Env Γ → Val a → Bool
  | _, @leaf _ _ _ f _, ρ, w => leB w (f ρ)
  | _, .node _ l r, ρ, w => l.reaches ρ w || r.reaches ρ w

theorem reaches_iff : {e : Tm Γ a} → (A : Alts e) → (ρ : Env Γ) → (w : Val a) →
    (A.reaches ρ w = true ↔ Derives ρ e w)
  | _, .leaf h, ρ, w => leB_iff.trans (h.derives ρ w).symm
  | _, .node _ l r, ρ, w => by
    simp only [reaches, Bool.or_eq_true, l.reaches_iff, r.reaches_iff]
    exact Derives.choice_iff.symm

/-- The decisions that realise a derived value `w`: at each choice the first side that derives it.
The roots of the side not taken keep what `f` gives them. -/
def asg : {e : Tm Γ a} → Alts e → Env Γ → Val a → (List Nat → KicsLean.GTerm) →
    (List Nat → KicsLean.GTerm)
  | _, .leaf _, _, _, f => f
  | _, .node p l r, ρ, w, f => fun q =>
    if q = p then .app (if l.reaches ρ w then 0 else 1) []
    else if l.reaches ρ w then l.asg ρ w f q else r.asg ρ w f q

/-- **H3, freshness**: the tree's decisions change no other root. -/
theorem asg_off : {e : Tm Γ a} → (A : Alts e) → (ρ : Env Γ) → (w : Val a) →
    (f : List Nat → KicsLean.GTerm) → {q : List Nat} → q ∉ A.roots → A.asg ρ w f q = f q
  | _, .leaf _, _, _, _, _, _ => rfl
  | _, .node p l r, ρ, w, f, q, h => by
    simp only [roots, List.mem_cons, List.mem_append, not_or] at h
    simp only [asg]
    rw [ite_eq_right h.1]
    split
    · exact l.asg_off ρ w f h.2.1
    · exact r.asg_off ρ w f h.2.2

/-- **Every derived value is below the value its decisions pick**, at every valuation holding them
on the tree's roots (pairwise distinct) and every environment above. -/
theorem le_val : {e : Tm Γ a} → (A : Alts e) → A.roots.Nodup → {ρ ρ' : Env Γ} → Env.Le ρ ρ' →
    {w : Val a} → Derives ρ e w → {σ : Valuation} → (f : List Nat → KicsLean.GTerm) →
    (∀ q, q ∈ A.roots → σ (.prog q) = A.asg ρ w f q) → w ⊑ A.val σ ρ'
  | _, .leaf h, _, ρ, _, hl, w, d, _, _, _ => ((h.derives ρ w).mp d).trans (h.mono _ _ hl)
  | _, .node p l r, hn, ρ, ρ', hl, w, d, σ, f, hσ => by
    have hn' := List.nodup_cons.mp hn
    have hs := nodup_parts hn'.2
    have hp : σ (.prog p) = .app (if l.reaches ρ w then 0 else 1) [] := by
      rw [hσ p List.mem_cons_self]; exact ite_eq_left rfl
    have hk : (if l.reaches ρ w then 0 else 1) < 2 := by split <;> decide
    show w ⊑ pick σ p (l.val σ ρ') (r.val σ ρ')
    rw [pick_of_dec hk hp]
    have off : ∀ q, q ∈ l.roots ++ r.roots → σ (.prog q) =
        if l.reaches ρ w then l.asg ρ w f q else r.asg ρ w f q := fun q hq => by
      rw [hσ q (List.mem_cons_of_mem _ hq)]
      exact ite_eq_right (fun (e : q = p) => hn'.1 (e ▸ hq))
    by_cases hb : l.reaches ρ w = true
    · rw [ite_eq_left hb, ite_eq_left rfl]
      refine l.le_val hs.1 hl ((l.reaches_iff ρ w).mp hb) f fun q hq => ?_
      rw [off q (List.mem_append_left _ hq), ite_eq_left hb]
    · rw [ite_eq_right hb, ite_eq_right (by decide)]
      have dr : Derives ρ _ w := (Derives.choice_iff.mp d).resolve_left
        fun dl => hb ((l.reaches_iff ρ w).mpr dl)
      refine r.le_val hs.2.1 hl dr f fun q hq => ?_
      rw [off q (List.mem_append_right _ hq), ite_eq_right hb]

end Alts

end Cleap.Bridge.ChoicePick

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.ChoicePick.Alts.le_val' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.ChoicePick.Alts.le_val
/--
info: 'Cleap.Bridge.ChoicePick.Alts.derives_val' does not depend on any axioms
-/
#guard_msgs in #print axioms Cleap.Bridge.ChoicePick.Alts.derives_val
/--
info: 'Cleap.Bridge.ChoicePick.Alts.val_congr_demanded' does not depend on any axioms
-/
#guard_msgs in #print axioms Cleap.Bridge.ChoicePick.Alts.val_congr_demanded
/--
info: 'Cleap.Bridge.ChoicePick.Alts.asg_off' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.ChoicePick.Alts.asg_off
