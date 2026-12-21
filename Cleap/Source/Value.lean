import Cleap.Source.Syntax
theorem CleapLibraryModule.Cleap.Source.Value.source : True := trivial

/-!
# Approximate values (step S1, decision S1c)

The CRWL-style values of the source semantics (López-Fraguas, Rodríguez-Hortalá and
Sánchez-Hernández), typed by `Ty`:

* `bot` (`⊥`) stands for a part that was never demanded;
* `zero`, `one` are the constructors of `bit`;
* `pair v w` is a pair whose fields are approximated independently;
* `nzero`, `succ v` are the numbers (step S3, G5): an approximate number is `⊥`, zero, or the
  successor of an approximate number.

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
  | nzero : Val .nat
  | succ : Val .nat → Val .nat
  deriving DecidableEq, Repr

/-- The information order `v ⊑ w` (S1c). -/
inductive Le : {a : Ty} → Val a → Val a → Prop where
  | bot {a : Ty} {w : Val a} : Le .bot w
  | zero : Le .zero .zero
  | one : Le .one .one
  | pair {a b : Ty} {v₁ w₁ : Val a} {v₂ w₂ : Val b} :
      Le v₁ w₁ → Le v₂ w₂ → Le (.pair v₁ v₂) (.pair w₁ w₂)
  | nzero : Le .nzero .nzero
  | succ {v w : Val .nat} : Le v w → Le (.succ v) (.succ w)

@[inherit_doc] infix:50 " ⊑ " => Le

/-- Values without `⊥` anywhere (S1e). -/
inductive Total : {a : Ty} → Val a → Prop where
  | zero : Total .zero
  | one : Total .one
  | pair {a b : Ty} {v : Val a} {w : Val b} : Total v → Total w → Total (.pair v w)
  | nzero : Total .nzero
  | succ {v : Val .nat} : Total v → Total (.succ v)

namespace Le

theorem refl {a : Ty} : (v : Val a) → v ⊑ v
  | .bot => .bot
  | .zero => .zero
  | .one => .one
  | .pair v w => .pair (refl v) (refl w)
  | .nzero => .nzero
  | .succ v => .succ (refl v)

theorem trans {a : Ty} {u v w : Val a} (h₁ : u ⊑ v) (h₂ : v ⊑ w) : u ⊑ w := by
  induction h₁ with
  | bot => exact .bot
  | zero => exact h₂
  | one => exact h₂
  | pair _ _ ih₁ ih₂ =>
    cases h₂ with
    | pair h₁' h₂' => exact .pair (ih₁ h₁') (ih₂ h₂')
  | nzero => exact h₂
  | succ _ ih => cases h₂ with | succ h => exact .succ (ih h)

theorem antisymm {a : Ty} {v w : Val a} (h₁ : v ⊑ w) (h₂ : w ⊑ v) : v = w := by
  induction h₁ with
  | bot => cases h₂; rfl
  | zero => rfl
  | one => rfl
  | pair _ _ ih₁ ih₂ =>
    cases h₂ with
    | pair h₁' h₂' => rw [ih₁ h₁', ih₂ h₂']
  | nzero => rfl
  | succ _ ih => cases h₂ with | succ h => rw [ih h]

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

theorem nzero_iff {v : Val .nat} : v ⊑ .nzero ↔ v = .bot ∨ v = .nzero :=
  ⟨fun h => by cases h <;> simp, fun h => by rcases h with rfl | rfl <;> constructor⟩

theorem succ_iff {v : Val .nat} {w : Val .nat} :
    v ⊑ .succ w ↔ v = .bot ∨ ∃ v', v = .succ v' ∧ v' ⊑ w := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | succ h => exact .inr ⟨_, rfl, h⟩
  · rintro (rfl | ⟨v', rfl, h⟩)
    · exact .bot
    · exact .succ h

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
  | nzero => cases h; rfl
  | succ _ ih => cases h with | succ h => rw [ih h]

theorem pair_iff {a b : Ty} {v : Val a} {w : Val b} :
    Total (.pair v w) ↔ Total v ∧ Total w :=
  ⟨fun h => by cases h with | pair h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => .pair h₁ h₂⟩

/-- The total values of `bit`. -/
theorem bit_iff {v : Val .bit} : Total v ↔ v = .zero ∨ v = .one :=
  ⟨fun h => by cases h <;> simp, fun h => by rcases h with rfl | rfl <;> constructor⟩

theorem succ_iff {v : Val .nat} : Total (.succ v) ↔ Total v :=
  ⟨fun h => by cases h with | succ h => exact h, .succ⟩

end Total

/-- No number is its own successor, approximately or not (used for the occurs check, U5). -/
theorem Val.succ_ne_self : (v : Val .nat) → Val.succ v ≠ v :=
  -- By the size of the value (step E4, REPORT-E4): recursion on `Val .nat` compiles through
  -- well-founded recursion, which the structural check of generated proofs rejects.
  fun v h => by
    have := congrArg sizeOf h; simp only [Val.succ.sizeOf_spec] at this
    exact Nat.succ_ne_self _ ((Nat.add_comm _ _).trans this)

/-- The numeral `n` as a total source value. -/
def Val.ofNat : Nat → Val .nat
  | 0 => .nzero
  | n + 1 => .succ (Val.ofNat n)

theorem Total.ofNat : (n : Nat) → Total (Val.ofNat n)
  | 0 => .nzero
  | n + 1 => .succ (Total.ofNat n)

end Cleap.Source
