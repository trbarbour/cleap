import Cleap.Meta.Audit

/-!
# The audit's axiom walk across a cycle (step B1: A1, Q1)

An inductive type and its constructor depend on each other. Here the type's index mentions
`Tbad`, which needs the axiom `bad`; the constructor's type does not, and reaches `bad` only
through the type. Before step B1, one memo shared over both walks, type first, reported no
axiom for the constructor: the type's walk met the constructor, whose walk met the type in
progress (an empty placeholder), and that result was cached as final. Pinned output before the
change: fresh walks `A ↦ [bad]`, `A.mk ↦ [bad]`; shared, `A.mk` then `A`: `[bad]`, `[bad]`;
shared, `A` then `A.mk`: `[bad]`, `[]`. Now a result that read a placeholder other than its
own root is not cached (R8), and both orders equal fresh walks.

The axiom is a fixture of this test module, which is outside the audited tree.
-/

namespace Cleap.Tests.AuditCycle

axiom bad : Nat
def Tbad : Type := Fin (bad + 1)
def pick (a _b : Type) : Type := a

/-- The index type mentions `Tbad`; the constructor's type does not. -/
inductive A : pick Unit Tbad → Type
  | mk : A ()

open Lean Cleap.Meta in
/-- The walks of the example: fresh, and with one memo in both orders. -/
def walks (env : Environment) : List (List Name) :=
  let fresh n := ((axiomsOf env n).run {}).1.toList
  let both a b := ((do let x ← axiomsOf env a; let y ← axiomsOf env b; pure (x, y)).run {}).1
  let (p, q) := both ``A.mk ``A
  let (r, s) := both ``A ``A.mk
  [fresh ``A, fresh ``A.mk, p.toList, q.toList, r.toList, s.toList]

/-- info: [[Cleap.Tests.AuditCycle.bad], [Cleap.Tests.AuditCycle.bad], [Cleap.Tests.AuditCycle.bad], [Cleap.Tests.AuditCycle.bad], [Cleap.Tests.AuditCycle.bad], [Cleap.Tests.AuditCycle.bad]] -/
#guard_msgs in
open Lean in
#eval show CoreM Unit from do logInfo (toString (walks (← getEnv)))

-- The dependency paths reach the axiom from both members of the cycle: from `A`, the search
-- tries `A.mk` first (name order), whose only route back is through `A`, so it backtracks
-- (Codex on PR 98).
/--
info: Cleap.Tests.AuditCycle.A: profile beyond the permitted axioms
  Cleap.Tests.AuditCycle.bad: Cleap.Tests.AuditCycle.A → Cleap.Tests.AuditCycle.Tbad → Cleap.Tests.AuditCycle.bad
-/
#guard_msgs in #audit_report A

/--
info: Cleap.Tests.AuditCycle.A.mk: profile beyond the permitted axioms
  Cleap.Tests.AuditCycle.bad: Cleap.Tests.AuditCycle.A.mk → Cleap.Tests.AuditCycle.A → Cleap.Tests.AuditCycle.Tbad → Cleap.Tests.AuditCycle.bad
-/
#guard_msgs in #audit_report A.mk

/-- info: audit cycles: [Cleap.Tests.AuditCycle.A, Cleap.Tests.AuditCycle.A.mk]; the shared memo equals fresh walks in both orders -/
#guard_msgs in
#audit_cycles_on A

end Cleap.Tests.AuditCycle

-- Check 2's memo (`check2Set`) follows the same cycle rule over `check2Used`: on the cycle, in
-- both orders, it gives the reference walk's axioms.
/-- info: audit check 2: the shared memo equals the reference on 3 roots in both orders -/
#guard_msgs in
#audit_check2_equal Cleap.Tests.AuditCycle.A Cleap.Tests.AuditCycle.A.mk Cleap.Tests.AuditCycle.Tbad
