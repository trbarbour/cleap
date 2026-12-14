import Experiments.Meta.Audit

/-!
# Self-test of the audit: it rejects known-bad declarations

Not imported by `Experiments.Audit`, so these fixtures never reach the real audit.
-/

namespace AuditSelfTest

/-- Well-founded recursion, chosen by Lean automatically. -/
def wf (n : Nat) : Nat := if n = 0 then 0 else wf (n / 2)

/-- An axiom through a definition. -/
noncomputable def ax : Nat := Classical.choice ⟨0⟩

/-- Structural and axiom-free. -/
def good : Nat → Nat
  | 0 => 0
  | n + 1 => good n

end AuditSelfTest

/--
error: G2 AuditSelfTest.wf: well-founded recursion in [AuditSelfTest.wf]
---
error: G3 AuditSelfTest.wf: depends on axioms [propext, Quot.sound]
---
error: G3 AuditSelfTest.ax: depends on axioms [Classical.choice]
-/
#guard_msgs in
#audit_decls AuditSelfTest.wf AuditSelfTest.ax AuditSelfTest.good
