/-!
# Small clients of the recursion

Ordinary Lean that builds on 4.36.0, 4.37.1 and 4.38.0-rc2. The controls judge this module, whole and with one input
altered at a time. `fixtures-4.36.0.tsv` is what the baseline version says of it.
-/

namespace NatFixtures

/-- Unaffected: by structure, with no axiom on any version. -/
theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

theorem len_append (a b : List Nat) : (a ++ b).length = b.length + a.length := by
  induction a with
  | nil => exact (Nat.add_zero _).symm
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Affected, by a tactic. -/
theorem succ_le (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

/-- Affected, without a tactic: `Nat.div_le_self`, through `Nat.strongRecOn`. -/
theorem half_le (n : Nat) : n / 2 ≤ n := Nat.div_le_self n 2

/-- A use of arbitrary choice, which no change of the recursion removes. -/
theorem chosen (p : Nat → Prop) (h : ∃ n, p n) : p (Classical.choose h) := Classical.choose_spec h

/-- Needs choice by itself, and arithmetic beside it. -/
theorem both (p : Nat → Prop) (h : ∃ n, p n) : ∃ n, p n ∧ n / 2 ≤ n :=
  ⟨Classical.choose h, Classical.choose_spec h, half_le _⟩

inductive Size | small | big (n : Nat)

/-- A type whose number of constructors no statement below mentions. -/
inductive Token | one | two

theorem idToken (x : Token) : x = x := rfl

/-- A pair that is never a proposition, and one use at data and one at proofs, both through a definition. -/
structure Both.{u, v} (α : Sort u) (β : Sort v) : Sort (max 1 u v) where
  left : α
  right : β

def Twice.{u} (α : Sort u) := Both.{u, u} α α

mutual
inductive First | of (s : Second)
inductive Second | none | of (f : First) (p : Both True True)
end

theorem first_refl (x : First) : x = x := rfl
theorem twice_data (x : Twice Nat) : x = x := rfl
theorem twice_proof (x : Twice True) : x = x := rfl

/-- Rests on two definitions of core that have another text since 4.37.1. -/
theorem push_eq (s : String) (c : Char) : s.push c = s.push c := rfl

/-- Written here, though the compiler gives such names to its own. -/
theorem _own (n : Nat) : n + 0 = n := rfl

/-! ## A client of the operator itself, with a motive that depends on the number -/

def step (n : Nat) (ih : ∀ m, m < n → { l : List Nat // l.length = m }) : { l : List Nat // l.length = n } :=
  match n, ih with
  | 0, _ => ⟨[], rfl⟩
  | m + 1, ih => ⟨m :: (ih m (Nat.lt_succ_self m)).1, congrArg Nat.succ (ih m (Nat.lt_succ_self m)).2⟩

/-- A statement about the step, whose meaning rests on the step's definition. -/
theorem step_zero (ih : ∀ m, m < 0 → { l : List Nat // l.length = m }) : (step 0 ih).1 = [] := rfl

/-- `[n - 1, ..., 0]`, with its length. -/
noncomputable def countdown (n : Nat) : { l : List Nat // l.length = n } :=
  Nat.strongRecOn (motive := fun n => { l : List Nat // l.length = n }) n step

/-- Only the proof mentions the recursion. -/
theorem exists_length (n : Nat) : ∃ l : List Nat, l.length = n := ⟨(countdown n).1, (countdown n).2⟩

/-- A statement about the operator's own result. -/
theorem countdown_length (n : Nat) : (countdown n).1.length = n := (countdown n).2

end NatFixtures
