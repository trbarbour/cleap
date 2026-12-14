import Cleap.Meta.Audit

/-!
# Self-test of the generated-code audit: it rejects known-bad declarations

Not imported by `Cleap.Tests.Audit`, so these fixtures never reach the real audit.
-/

namespace CleapAuditSelfTest

/-- Well-founded recursion, chosen by Lean automatically. -/
def wf (n : Nat) : Nat := if n = 0 then 0 else wf (n / 2)

/-- An axiom through a definition. -/
noncomputable def ax : Nat := Classical.choice ⟨0⟩

/-- Structural and axiom-free. -/
def good : Nat → Nat
  | 0 => 0
  | n + 1 => good n

end CleapAuditSelfTest

/--
error: G2 CleapAuditSelfTest.wf: well-founded recursion in [CleapAuditSelfTest.wf]
---
error: G3 CleapAuditSelfTest.wf: depends on axioms [propext, Quot.sound]
---
error: G3 CleapAuditSelfTest.ax: depends on axioms [Classical.choice]
-/
#guard_msgs in
#audit_decls CleapAuditSelfTest.wf CleapAuditSelfTest.ax CleapAuditSelfTest.good
