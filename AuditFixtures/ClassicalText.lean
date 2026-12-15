/-
Text fixture for scripts/check-classical.sh (doc/TASK-A1.md, V6): every declaration uses a
classical principle directly, which a migrated module may not. Not imported, never built.
-/
namespace AuditFixtures.ClassicalText

open Classical in
theorem viaOpen (p : Prop) : p ∨ ¬p := em p

theorem viaTactic (p : Prop) : p ∨ ¬p := by
  classical
  exact if h : p then .inl h else .inr h

theorem viaByCases (p q : Prop) (h1 : p → q) (h2 : ¬p → q) : q := Classical.byCases h1 h2

theorem viaEm (p : Prop) : p ∨ ¬p := Classical.em p

noncomputable def viaChoice : Nat := Classical.choice ⟨0⟩

end AuditFixtures.ClassicalText
