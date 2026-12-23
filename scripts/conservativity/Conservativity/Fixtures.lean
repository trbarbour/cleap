/-!
# Fixtures for the controls (step I17B, "Required controls")

Compiled against the stock library, like the audited tree. `ControlsMain.lean` says what must become of each.
The deliberate misuse of `Classical.choice` lives here and nowhere else.
-/

namespace Conservativity.Fixtures

universe u v

/-! ## What must pass -/

/-- No recursion, no axiom: carried over as it is. -/
theorem plain (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

/-- An arithmetic proof: `omega` reaches the stock recursion. -/
theorem arithmetic (a b : Nat) (h : a < b) : 2 * a + 1 < 2 * b := by omega

/-- A dependent recursion: a list no longer than its argument. By a pair of measures, since Lean compiles a
measure in `Nat` to `WellFounded.Nat.fix`, which recurses on fuel and doesn't reach the interface. -/
def halves (n : Nat) : { l : List Nat // l.length ≤ n } :=
  if h : n = 0 then ⟨[], Nat.zero_le _⟩
  else ⟨n :: (halves (n / 2)).1, by have := (halves (n / 2)).2; simp only [List.length_cons]; omega⟩
termination_by (n, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by omega)

/-- A theorem whose statement contains that recursion: read over the reference. -/
theorem halves_two : (halves 2).1.length ≤ 2 := (halves 2).2

/-- A theorem proved by the recursion's equation. -/
theorem halves_zero : (halves 0).1 = [] := by rw [halves]; rfl

/-! ## What must be refused: another way to choice -/

/-- Choice beside a use of the recursion that is fine by itself. -/
theorem beside (a b : Nat) (h : a < b) (p : Prop) : (2 * a + 1 < 2 * b) ∧ (p ∨ ¬p) :=
  ⟨by omega, Classical.em p⟩

/-- Choice hidden in the step function. -/
noncomputable def hiddenStep (n : Nat) (_ : ∀ m, m < n → Nat) : Nat := Classical.choice ⟨n⟩
noncomputable def inStep (n : Nat) : Nat := Nat.lt_wfRel.wf.fix hiddenStep n

/-- Choice hidden in an instance. -/
noncomputable instance hiddenInstance (p : Prop) : Decidable p := Classical.propDecidable p
theorem inInstance (n : Nat) (p : Prop) : (if p then n else n) = n := by
  split <;> rfl

/-- Choice hidden in a statement; the proof is constructive. -/
noncomputable def chosen : Nat := Classical.choice ⟨0⟩
theorem inType : chosen = chosen := rfl

/-! ## What must be refused: a client that sees more than the interface -/

section
variable {α : Sort u} {r : α → α → Prop} {C : α → Sort v}

/-- Unfolds the stock body to its choice expression. It holds by definition of the stock operator only. -/
theorem exposes (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) :
    WellFounded.fixF F x a = (Classical.choice (WellFounded.FixGraph.nonempty F a)).val := rfl

/-- What rests on it can't be rebuilt either. -/
theorem exposesToo (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) :
    (Classical.choice (WellFounded.FixGraph.nonempty F a)).val = WellFounded.fixF F x a :=
  (exposes F x a).symm

end

/-- A "law" that isn't in the interface: how the stock operator is made, as an equation of functions. -/
theorem unmodelled : @WellFounded.fixF.{1, 1} = fun {_ _ _} F x a =>
    (Classical.choice (WellFounded.FixGraph.nonempty F a)).val := rfl

/-! ## A computation -/

/-- A computation that reaches the recursion. Listed as generated in the control, it must be refused by the
stock build, though its rebuilt axioms are within every budget. -/
def computes (n : Nat) : Nat := if h : n = 0 then 0 else computes (n / 2) + 1
termination_by (n, 0)
decreasing_by exact Prod.Lex.left _ _ (by omega)

end Conservativity.Fixtures
