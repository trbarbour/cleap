/-
Fixture F5 of doc/TASK-A1.md for scripts/test-checks.sh: a theorem that needs
`Classical.choice` and is not on the exception list, so rule R9 rejects it, naming the
root through which it needs choice. A theorem on the proof profile passes.
-/
namespace AuditFixtures.Classical

/-- Needs `Classical.choice` through `Classical.em`. -/
theorem usesEm (p : Prop) : p ∨ ¬p := Classical.em p

/-- Through a helper: the root is still `usesEm`. -/
theorem viaHelper (p : Prop) : ¬¬p → p := fun h => (usesEm p).resolve_right h

/-- Profile `propext + Quot.sound`: not R9's business. -/
theorem constructive (p q : Prop) (hp : p) (hq : q) : (p ∧ q) = q := propext ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

end AuditFixtures.Classical
