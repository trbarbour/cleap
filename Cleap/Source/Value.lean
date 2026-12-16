import Cleap.Source.Syntax

/-!
# Approximate values (step S1, decision S1c)

The CRWL-style values of the source semantics (López-Fraguas, Rodríguez-Hortalá and
Sánchez-Hernández), typed by `Ty`:

* `bot` (`⊥`) stands for a part that was never demanded;
* `zero`, `one` are the constructors of `bit`;
* `pair v w` is a pair whose fields are approximated independently.

`Le v w` (`v ⊑ w`) is the information order: `⊥` is below everything, and constructors are
compared field by field. `Total v` says that `v` contains no `⊥`; only total values are
observations (S1e), so `⊥` is never a successful ground answer.
-/

namespace Cleap.Source

/-- Approximate values of type `a` (S1c). -/
inductive Val : Ty → Type where
  | bot {a : Ty} : Val a
  | zero : Val .bit
  | one : Val .bit
  | pair {a b : Ty} : Val a → Val b → Val (.pair a b)
  deriving DecidableEq, Repr

/-- The information order `v ⊑ w` (S1c). -/
inductive Le : {a : Ty} → Val a → Val a → Prop where
  | bot {a : Ty} {w : Val a} : Le .bot w
  | zero : Le .zero .zero
  | one : Le .one .one
  | pair {a b : Ty} {v₁ w₁ : Val a} {v₂ w₂ : Val b} :
      Le v₁ w₁ → Le v₂ w₂ → Le (.pair v₁ v₂) (.pair w₁ w₂)

@[inherit_doc] infix:50 " ⊑ " => Le

/-- Values without `⊥` anywhere (S1e). -/
inductive Total : {a : Ty} → Val a → Prop where
  | zero : Total .zero
  | one : Total .one
  | pair {a b : Ty} {v : Val a} {w : Val b} : Total v → Total w → Total (.pair v w)

namespace Le

theorem refl {a : Ty} : (v : Val a) → v ⊑ v
  | .bot => .bot
  | .zero => .zero
  | .one => .one
  | .pair v w => .pair (refl v) (refl w)

theorem trans {a : Ty} {u v w : Val a} (h₁ : u ⊑ v) (h₂ : v ⊑ w) : u ⊑ w := by
  induction h₁ with
  | bot => exact .bot
  | zero => exact h₂
  | one => exact h₂
  | pair _ _ ih₁ ih₂ =>
    cases h₂ with
    | pair h₁' h₂' => exact .pair (ih₁ h₁') (ih₂ h₂')

theorem antisymm {a : Ty} {v w : Val a} (h₁ : v ⊑ w) (h₂ : w ⊑ v) : v = w := by
  induction h₁ with
  | bot => cases h₂; rfl
  | zero => rfl
  | one => rfl
  | pair _ _ ih₁ ih₂ =>
    cases h₂ with
    | pair h₁' h₂' => rw [ih₁ h₁', ih₂ h₂']

/-- Only `⊥` is below `⊥`. -/
theorem bot_iff {a : Ty} {v : Val a} : v ⊑ .bot ↔ v = .bot :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .bot⟩

theorem zero_iff {v : Val .bit} : v ⊑ .zero ↔ v = .bot ∨ v = .zero :=
  ⟨fun h => by cases h <;> simp, fun h => by rcases h with rfl | rfl <;> constructor⟩

theorem one_iff {v : Val .bit} : v ⊑ .one ↔ v = .bot ∨ v = .one :=
  ⟨fun h => by cases h <;> simp, fun h => by rcases h with rfl | rfl <;> constructor⟩

theorem pair_iff {a b : Ty} {v : Val (.pair a b)} {w₁ : Val a} {w₂ : Val b} :
    v ⊑ .pair w₁ w₂ ↔ v = .bot ∨ ∃ v₁ v₂, v = .pair v₁ v₂ ∧ v₁ ⊑ w₁ ∧ v₂ ⊑ w₂ := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | pair h₁ h₂ => exact .inr ⟨_, _, rfl, h₁, h₂⟩
  · rintro (rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩)
    · exact .bot
    · exact .pair h₁ h₂

end Le

namespace Total

theorem ne_bot {a : Ty} {v : Val a} (h : Total v) : v ≠ .bot := by
  cases h <;> nofun

/-- A total value is maximal: anything above it is equal to it. -/
theorem le_eq {a : Ty} {v w : Val a} (ht : Total v) (h : v ⊑ w) : v = w := by
  induction ht with
  | zero => cases h; rfl
  | one => cases h; rfl
  | pair _ _ ih₁ ih₂ =>
    cases h with
    | pair h₁ h₂ => rw [ih₁ h₁, ih₂ h₂]

theorem pair_iff {a b : Ty} {v : Val a} {w : Val b} :
    Total (.pair v w) ↔ Total v ∧ Total w :=
  ⟨fun h => by cases h with | pair h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => .pair h₁ h₂⟩

/-- The total values of `bit`. -/
theorem bit_iff {v : Val .bit} : Total v ↔ v = .zero ∨ v = .one :=
  ⟨fun h => by cases h <;> simp, fun h => by rcases h with rfl | rfl <;> constructor⟩

end Total

end Cleap.Source
