/-
Fixtures for scripts/test-checks.sh, audited with `--axiom-free` on this
module: `choosy` violates R8 only; `structural` and `propextOk` are clean.
-/
namespace AuditFixtures.AxiomFree

noncomputable def choosy : Nat := Classical.choice ⟨0⟩

def structural : Nat → Nat
  | 0 => 0
  | n + 1 => structural n + 2

-- Theorems may use the allowed axioms even in an axiom-free module.
theorem propextOk (p : Prop) : (p ↔ p) = True := propext ⟨fun _ => trivial, fun _ => Iff.rfl⟩

end AuditFixtures.AxiomFree
