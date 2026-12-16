/-
Text fixture for scripts/check-classical.sh (doc/TASK-A1.md, V6): the classical principles
appear only in comments, which the check ignores. `open Classical`, `Classical.em`.
-/
namespace AuditFixtures.ClassicalComments

/-- Proved without `Classical.choice` /- nested: `classical` -/ or `Classical.byCases`. -/
theorem decided (n : Nat) : n = n ∨ n ≠ n := .inl rfl  -- not `classical`

end AuditFixtures.ClassicalComments
