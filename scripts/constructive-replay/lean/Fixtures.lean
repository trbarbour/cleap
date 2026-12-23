/-!
# The fixtures

Ordinary Lean, compiled by the source version. Each theorem is exported and replayed by itself, so that a
refusal of one can't hide behind another. `expected.tsv` says what must happen to each.
-/

namespace Fixture

universe u v

/-- Unaffected: no recursion, no axiom on any version. -/
theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

/-- Affected, by a tactic: `omega` normalises with division, which core defines by well-founded recursion. -/
theorem succ_le (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

/-- Affected, without a tactic, so that a change of `omega` can't change it. -/
theorem half_le (n : Nat) : n / 2 ≤ n := Nat.div_le_self n 2

/-! ## A client of dependent recursion

At `n` it returns a list of length `n`, so the motive depends on the point of recursion. -/

/-- One step of the recursion. -/
def step (n : Nat) (ih : ∀ m, m < n → { l : List Nat // l.length = m }) : { l : List Nat // l.length = n } :=
  match n, ih with
  | 0, _ => ⟨[], rfl⟩
  | m + 1, ih => ⟨m :: (ih m (Nat.lt_succ_self m)).1, congrArg Nat.succ (ih m (Nat.lt_succ_self m)).2⟩

/-- The recursion, written with `WellFounded.fix` itself. -/
noncomputable def countdown (n : Nat) : { l : List Nat // l.length = n } :=
  WellFounded.fix (C := fun n => { l : List Nat // l.length = n }) Nat.lt_wfRel.wf step n

/-- The statement and the proof both mention the recursion: the proof is its equation. -/
theorem countdown_succ (n : Nat) : (countdown (n + 1)).1 = n :: (countdown n).1 :=
  congrArg Subtype.val (WellFounded.fix_eq (C := fun n => { l : List Nat // l.length = n }) Nat.lt_wfRel.wf step (n + 1))

/-- Only the proof mentions the recursion. -/
theorem exists_length (n : Nat) : ∃ l : List Nat, l.length = n := ⟨(countdown n).1, (countdown n).2⟩

/-! ## Clients that must be refused -/

/-- The same client, with a use of choice of its own in the proof term, beside the one in the recursion. -/
theorem exists_length_chosen (n : Nat) : ∃ l : List Nat, l.length = n :=
  ⟨(Classical.choice ⟨countdown n⟩).1, (Classical.choice ⟨countdown n⟩).2⟩

end Fixture
