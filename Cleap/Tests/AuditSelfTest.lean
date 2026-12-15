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

/-- A theorem with the permitted axioms (rule P accepts it). -/
theorem okThm (p : Prop) [Decidable p] : p ∨ ¬p := Classical.em p

/-- A theorem resting on an axiom outside the permitted three (rule P rejects it):
`Lean.trustCompiler`, the axiom behind compiled evaluation in proofs. -/
theorem badThm : True := Lean.trustCompiler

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

/-- error: P CleapAuditSelfTest.badThm: depends on axioms [Lean.trustCompiler] -/
#guard_msgs in
#audit_proofs CleapAuditSelfTest.okThm CleapAuditSelfTest.badThm CleapAuditSelfTest.good
