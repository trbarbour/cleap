import Cleap.Meta.AuditChecks
import Cleap.Tests.Rigid
open Cleap.Std (N)

/-!
# Self-test of the generated-code audit: it rejects known-bad declarations (TASK-A1, A1.1)

Not imported by `Cleap.Tests.Audit`, so these fixtures never reach the real audit, and excluded
by name from the dependency check of `lake exe audit` (rule R9). Fixtures F1–F4 are those of
`doc/TASK-A1.md`; F5 needs the exception list and is in `AuditFixtures/Classical.lean`.
-/

namespace CleapAuditSelfTest

open Cleap.Tests Cleap.Tests.Rigid

/-! ## Earlier fixtures (steps 3y and 3i) -/

/-- Well-founded recursion, chosen by Lean automatically. -/
def wf (n : Nat) : Nat := if n = 0 then 0 else wf (n / 2)

/-- An axiom through a definition, in a computational position. -/
noncomputable def ax : Nat := Classical.choice ⟨0⟩

/-- A theorem with the permitted axioms (accepted for a generated proof). -/
theorem okThm (p : Prop) [Decidable p] : p ∨ ¬p := Classical.em p

/-- A theorem resting on an axiom outside the permitted three: `Lean.trustCompiler`, the axiom
behind compiled evaluation in proofs. -/
theorem badThm : True := Lean.trustCompiler

/-! ## F1: an axiom-free structural definition passes all three checks at profile none -/

def good : Nat → Nat
  | 0 => 0
  | n + 1 => good n

/-! ## F2: a rigid wrapper around `Nat.gcd`

Check 2 passes: the walk stops at the wrapper, called rigidly. Check 3 reports `propext`
through `Nat.gcd`, with its path. `Nat.gcd`'s well-founded recursion is not the generated
code's, so check 1 passes. -/

def gcdW (a b : N) : N := n (Nat.gcd (toNat a) (toNat b))

@[logic] def f2 : N := gcdW four six

/-- A user's own function by well-founded recursion, called rigidly: its recursion form does
not fail check 1 either, since check 1 follows generated code only. -/
def halve (n : Nat) : Nat := if n = 0 then 0 else halve (n / 2) + 1

def halveW (a : N) : N := n (halve (toNat a))

@[logic] def f2' : N := halveW four

/-! ## F3: a disallowed axiom behind a rigid wrapper

The axiom is reached through an indirect helper, and a theorem uses the wrapper. Check 3 fails,
with the path, before and after an unrelated call to the same wrapper is registered. -/

axiom fixtureAx : ∀ k : Nat, k + 0 = k

/-- The indirect helper: a value with a proof field that rests on the axiom. -/
def helper (k : Nat) : {m : Nat // m = k} := ⟨k + 0, fixtureAx k⟩

def badW (a : N) : N := n (helper (toNat a)).val

/-- A proof that uses the wrapper. -/
theorem badW_spec (a : N) : badW a = n (toNat a) := by
  simp only [badW, (helper (toNat a)).property]

@[logic] def f3 : N := badW four

end CleapAuditSelfTest

/--
error: structural CleapAuditSelfTest.wf: well-founded recursion in [CleapAuditSelfTest.wf]
---
error: computation CleapAuditSelfTest.wf: uses propext in a proof or type (logical): CleapAuditSelfTest.wf → CleapAuditSelfTest.wf._proof_2 → gt_iff_lt._simp_1 → propext
---
error: computation CleapAuditSelfTest.wf: uses Quot.sound in a proof or type (logical): CleapAuditSelfTest.wf → CleapAuditSelfTest.wf._proof_2 → Lean.Omega.combo_sat' → Lean.Omega.Coeffs.combo_eq_smul_add_smul → Lean.Omega.IntList.combo_eq_smul_add_smul → funext → Quot.sound
-/
#guard_msgs in
#audit_decls CleapAuditSelfTest.wf

/--
error: computation CleapAuditSelfTest.ax: uses Classical.choice computationally (not executable): CleapAuditSelfTest.ax → Classical.choice
---
error: dependencies CleapAuditSelfTest.ax: Classical.choice is outside profile propext + Quot.sound: CleapAuditSelfTest.ax → Classical.choice
-/
#guard_msgs in
#audit_decls CleapAuditSelfTest.ax CleapAuditSelfTest.good

/--
error: dependencies CleapAuditSelfTest.badThm: Lean.trustCompiler is outside profile propext + Quot.sound + Classical.choice: CleapAuditSelfTest.badThm → Lean.trustCompiler
-/
#guard_msgs in
#audit_proofs CleapAuditSelfTest.okThm CleapAuditSelfTest.badThm CleapAuditSelfTest.good

/-! F1 -/

/-- info: CleapAuditSelfTest.good: profile none -/
#guard_msgs in
#audit_report CleapAuditSelfTest.good

/-! F2 -/

#guard_msgs in
#audit_decls CleapAuditSelfTest.f2.L CleapAuditSelfTest.f2'.L

/--
info: CleapAuditSelfTest.f2.L: profile propext + Quot.sound
  propext: CleapAuditSelfTest.f2.L → CleapAuditSelfTest.gcdW → Nat.gcd → Nat.gcd._unary → _private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_2 → gt_iff_lt._simp_1 → propext
  rigid callees [CleapAuditSelfTest.gcdW]
-/
#guard_msgs in
#audit_report CleapAuditSelfTest.f2.L

/--
info: CleapAuditSelfTest.f2'.L: profile propext + Quot.sound
  propext: CleapAuditSelfTest.f2'.L → CleapAuditSelfTest.halveW → CleapAuditSelfTest.halve → CleapAuditSelfTest.halve._proof_2 → Int.lt_mul_ediv_self_add → Int.add_lt_add_left → Int.add_le_add_left → Int.add_assoc → eq_self → eq_true → propext
  Quot.sound: CleapAuditSelfTest.f2'.L → CleapAuditSelfTest.halveW → CleapAuditSelfTest.halve → CleapAuditSelfTest.halve._proof_2 → Lean.Omega.combo_sat' → Lean.Omega.Coeffs.combo_eq_smul_add_smul → Lean.Omega.IntList.combo_eq_smul_add_smul → funext → Quot.sound
  rigid callees [CleapAuditSelfTest.halveW]
-/
#guard_msgs in
#audit_report CleapAuditSelfTest.f2'.L

/-! F3, before the unrelated registration -/

/--
error: dependencies CleapAuditSelfTest.f3.L: CleapAuditSelfTest.fixtureAx is outside profile propext + Quot.sound: CleapAuditSelfTest.f3.L → CleapAuditSelfTest.badW → CleapAuditSelfTest.helper → CleapAuditSelfTest.fixtureAx
-/
#guard_msgs in
#audit_decls CleapAuditSelfTest.f3.L

/--
error: dependencies CleapAuditSelfTest.badW_spec: CleapAuditSelfTest.fixtureAx is outside profile propext + Quot.sound + Classical.choice: CleapAuditSelfTest.badW_spec → CleapAuditSelfTest.badW → CleapAuditSelfTest.helper → CleapAuditSelfTest.fixtureAx
-/
#guard_msgs in
#audit_proofs CleapAuditSelfTest.badW_spec

namespace CleapAuditSelfTest
open Cleap.Tests Cleap.Tests.Rigid

/-- An unrelated call that registers the same wrapper again. -/
@[logic] def f3' : N := badW six

end CleapAuditSelfTest

/-! F3, after the unrelated registration: the same verdict -/

/--
error: dependencies CleapAuditSelfTest.f3.L: CleapAuditSelfTest.fixtureAx is outside profile propext + Quot.sound: CleapAuditSelfTest.f3.L → CleapAuditSelfTest.badW → CleapAuditSelfTest.helper → CleapAuditSelfTest.fixtureAx
-/
#guard_msgs in
#audit_decls CleapAuditSelfTest.f3.L

/-! ## F4: a noncomputable decider, used computationally and only in a proof -/

namespace CleapAuditSelfTest

/-- A decider that is not executable: `decide` with the classical instance. -/
noncomputable def pick (p : Prop) : Bool := @decide p (Classical.propDecidable p)

/-- A computational result that uses the decider. -/
noncomputable def compUse (k : Nat) : Bool := pick (k = k)

/-- The same decider, used only inside a proof. -/
def proofUse (k : Nat) : {b : Bool // b = true ∨ pick (k = k) = pick (k = k)} :=
  ⟨true, Or.inr rfl⟩

end CleapAuditSelfTest

/--
error: computation CleapAuditSelfTest.compUse: uses propext in a proof or type (logical): CleapAuditSelfTest.compUse → CleapAuditSelfTest.pick → Classical.propDecidable → Classical.propDecidable._proof_1 → Classical.em → propext
---
error: computation CleapAuditSelfTest.compUse: uses Classical.choice computationally (not executable): CleapAuditSelfTest.compUse → CleapAuditSelfTest.pick → Classical.propDecidable → Classical.choice
---
error: computation CleapAuditSelfTest.compUse: uses Quot.sound in a proof or type (logical): CleapAuditSelfTest.compUse → CleapAuditSelfTest.pick → Classical.propDecidable → Classical.propDecidable._proof_1 → Classical.em → funext → Quot.sound
---
error: dependencies CleapAuditSelfTest.compUse: Classical.choice is outside profile propext + Quot.sound: CleapAuditSelfTest.compUse → CleapAuditSelfTest.pick → Classical.propDecidable → Classical.choice
---
error: computation CleapAuditSelfTest.proofUse: uses propext in a proof or type (logical): CleapAuditSelfTest.proofUse → CleapAuditSelfTest.pick → Classical.propDecidable → Classical.propDecidable._proof_1 → Classical.em → propext
---
error: computation CleapAuditSelfTest.proofUse: uses Classical.choice in a proof or type (logical): CleapAuditSelfTest.proofUse → CleapAuditSelfTest.pick → Classical.propDecidable → Classical.choice
---
error: computation CleapAuditSelfTest.proofUse: uses Quot.sound in a proof or type (logical): CleapAuditSelfTest.proofUse → CleapAuditSelfTest.pick → Classical.propDecidable → Classical.propDecidable._proof_1 → Classical.em → funext → Quot.sound
---
error: dependencies CleapAuditSelfTest.proofUse: Classical.choice is outside profile propext + Quot.sound: CleapAuditSelfTest.proofUse → CleapAuditSelfTest.pick → Classical.propDecidable → Classical.choice
-/
#guard_msgs in
#audit_decls CleapAuditSelfTest.compUse CleapAuditSelfTest.proofUse

/-! ## Check 1's shared memo equals the reference

`auditDecl` reads each constant's used constants once per audit run (`structuralViolationsM`); the
reference walk, `structuralViolations`, reads them again for every root. On the fixtures above,
failing ones included (`wf` by well-founded recursion, `f3.L` through `badW` and `badW_spec`), both
orders of one shared memo give the reference's violations. -/

/-- info: audit check 1: the shared memo equals the reference on 11 roots in both orders -/
#guard_msgs in
#audit_struct_equal CleapAuditSelfTest.wf CleapAuditSelfTest.good CleapAuditSelfTest.okThm
  CleapAuditSelfTest.badThm CleapAuditSelfTest.f2.L CleapAuditSelfTest.f2'.L CleapAuditSelfTest.f3.L
  CleapAuditSelfTest.badW_spec CleapAuditSelfTest.f3'.L CleapAuditSelfTest.compUse
  CleapAuditSelfTest.proofUse

/-! ## Check 2's shared memo equals the reference

`auditDecl` reads check 2's axioms through one memo shared by the audit run (`check2Set`); the
reference walk, `check2Axioms`, walks each root's closure afresh and is kept for the paths in the
messages. On the same fixtures, `compUse` and `proofUse` with non-empty sets included, both orders
of one shared memo give the reference's axioms. -/

/-- info: audit check 2: the shared memo equals the reference on 11 roots in both orders -/
#guard_msgs in
#audit_check2_equal CleapAuditSelfTest.wf CleapAuditSelfTest.good CleapAuditSelfTest.okThm
  CleapAuditSelfTest.badThm CleapAuditSelfTest.f2.L CleapAuditSelfTest.f2'.L CleapAuditSelfTest.f3.L
  CleapAuditSelfTest.badW_spec CleapAuditSelfTest.f3'.L CleapAuditSelfTest.compUse
  CleapAuditSelfTest.proofUse

