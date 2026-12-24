import Audit.Contract
import Cleap.Meta.AuditChecks
import Cleap.Std.Prod
import Cleap.Std.ProdJoint
import Cleap.Std.ProdStep
import Cleap.Std.ProdModel
import Cleap.Std.ProdInst
import Cleap.Std.ProdBranch
import Cleap.Std.ProdDemand
import Cleap.Std.ProdGen
import Cleap.Std.ProdProj
import Cleap.Std.ProdLegal
import Cleap.Std.ProdProjSem
import Cleap.Std.Bool
import Cleap.Std.Peano
import Cleap.Tests.RegressTypes

/-!
# Cleap.Bridge.E6Tests: the owners' contracts and the scoped memo (step E6, T4, T5)

doc/TASK-E6.md. `#owner_contract` checks each owned lift against its contract
(`Cleap/Std/Contract.lean`, `Audit/Contract.lean`). T5: a row removed from the product's contract,
and an instance removed from a copy of the owner, are two failures. The derived lift `Pt.L` (two
fields, like a pair) is compared with the product's contract as a reference only (Q5). T4: a result
of check 1 relative to one scope is not reused under another.
-/

namespace Cleap.Bridge.E6Tests

open Lean Meta Cleap.Std.Contract Audit.Contract

/-! ## The contracts (Q5, Q6) -/

/--
info: contract of Prod.L (owner Cleap.Std.Prod): 13 rows, 26 instances, each in its row; no violation
  terms: 2 classes, 2 instances, 6 operations
  lifting: 1 classes, 1 instances, 1 operations
  meaning: 3 classes, 3 instances, 4 operations
  typing: 2 classes, 2 instances, 3 operations
  order: 3 classes, 3 instances, 3 operations
  scope: 2 classes, 2 instances, 3 operations
  branching: 5 classes, 5 instances, 8 operations
  demand bound: 1 classes, 1 instances, 4 operations
  generator facts: 1 classes, 1 instances, 1 operations; facts 5
  projections: 0 classes, 0 instances, 0 operations; facts 5
  legality: 3 classes, 3 instances, 4 operations
  joint meaning: 2 classes, 2 instances, 2 operations; facts 4
  counting: 1 classes, 1 instances, 1 operations
contract of Bool.L (owner Cleap.Std.Bool): 14 rows, 38 instances, each in its row; no violation
  terms: 2 classes, 2 instances, 2 operations
  lifting: 3 classes, 3 instances, 1 operations
  meaning: 7 classes, 7 instances, 2 operations
  conservation: 2 classes, 2 instances, 0 operations
  typing: 2 classes, 2 instances, 1 operations
  order: 3 classes, 3 instances, 1 operations
  unification: 1 classes, 1 instances, 0 operations
  scope: 4 classes, 4 instances, 0 operations
  branching: 4 classes, 4 instances, 0 operations
  demand bound: 1 classes, 1 instances, 0 operations
  generator facts: 3 classes, 3 instances, 0 operations
  legality: 3 classes, 3 instances, 0 operations
  joint meaning: 2 classes, 2 instances, 0 operations
  counting: 1 classes, 1 instances, 1 operations
contract of Cleap.Std.N.L (owner Cleap.Std.Peano): 15 rows, 39 instances, each in its row; no violation
  terms: 2 classes, 2 instances, 2 operations
  lifting: 3 classes, 3 instances, 1 operations
  meaning: 7 classes, 7 instances, 2 operations
  conservation: 2 classes, 2 instances, 0 operations
  typing: 2 classes, 2 instances, 1 operations
  order: 3 classes, 3 instances, 1 operations
  unification: 1 classes, 1 instances, 0 operations
  scope: 4 classes, 4 instances, 0 operations
  branching: 4 classes, 4 instances, 0 operations
  demand bound: 1 classes, 1 instances, 0 operations
  generator facts: 3 classes, 3 instances, 0 operations
  legality: 3 classes, 3 instances, 0 operations
  joint meaning: 2 classes, 2 instances, 0 operations
  hole freedom: 1 classes, 1 instances, 1 operations; facts 3
  counting: 1 classes, 1 instances, 1 operations
-/
#guard_msgs in
#owner_contract

/-! ## T5: two failures -/

/-- The product's contract without its legality row. -/
def prodNoLegality : LiftContract :=
  { prod with rows := prod.rows.filter (·.capability != "legality") }

/--
info: [C2 Prod.L: the instance `Prod.L.instLegalHole` of `KicsLean.LegalHole` has no row,
 C2 Prod.L: the instance `Prod.L.instLegalShape` of `KicsLean.LegalShape` has no row,
 C2 Prod.L: the instance `Cleap.Std.ProdLegal.instLegalProbe` of `KicsLean.LegalProbe` has no row]
-/
#guard_msgs in
run_meta do
  let (vs, _) ← violationsOf prodNoLegality
  logInfo m!"{vs}"

-- The owner without its legality probe (a copy of `Cleap.Std.ProdLegal` that omits
-- `instLegalProbe`): the capability is in the table and has no instance.
/-- info: [C1 Prod.L, row `legality`: no instance of `KicsLean.LegalProbe` on the lift] -/
#guard_msgs in
run_meta do
  let (vs, _) ← violationsOf prod (drop := [`Cleap.Std.ProdLegal.instLegalProbe])
  logInfo m!"{vs}"

/-! ## Step E11 T1: the number's contract without a row

doc/TASK-E11.md T1. The owner of the lifted numbers (step E11.1) adopted the hole freedom of a test; its
contract lists it. Without that row the owner's instance is reported. -/

/-- info: [C2 Cleap.Std.N.L: the instance `Cleap.Std.N.L.instHoleFree` of `KicsLean.HoleFree` has no row] -/
#guard_msgs in
run_meta do
  let (vs, _) ← violationsOf { nat with rows := nat.rows.filter (·.capability != "hole freedom") }
  logInfo m!"{vs}"

/-! ## Step C6.1: the law for counts has one provider, for the instance that clients use

doc/TASK-C6.md K1, T6. -/

/-- Another probe of the numbers, which fails on everything. -/
@[reducible] def deadProbe : KicsLean.Normalize Cleap.Std.N.L := ⟨fun _ _ => .fail⟩

/-- The law for that probe holds, and says nothing of a client's search. -/
theorem deadLaw : @KicsLean.OpenSteps Cleap.Std.N.L deadProbe :=
  @KicsLean.OpenSteps.mk Cleap.Std.N.L deadProbe fun _ _ => trivial

/-- The law for the right probe, a second time. -/
theorem secondLaw : KicsLean.OpenSteps Cleap.Std.N.L := inferInstance

/-- The violations of the numbers' contract when the owner has one instance more. -/
def withExtra (n : Name) : MetaM (List String) := do
  let (vs, insts) ← violationsOf nat
  unless vs.isEmpty do throwError "the contract of the numbers has violations already"
  let insts := insts ++ [{ inst := n, cls := ``KicsLean.OpenSteps, hyps := ← instHyps n }]
  let env ← getEnv
  let foreign ← foreignParams n
  return contractViolations nat insts (isFieldIn env) env.contains (← overlapOf insts)
    (fun i => if i == n then foreign else [])

/--
info: [C10 Cleap.Std.N.L, row `counting`: the instance `Cleap.Bridge.E6Tests.deadLaw` is about a `KicsLean.Normalize` that is not the one resolution gives a client]
---
info: [C7 Cleap.Std.N.L, row `counting`: `Cleap.Std.N.L.instOpenSteps` and `Cleap.Bridge.E6Tests.secondLaw` both provide `KicsLean.OpenSteps` for overlapping heads; remove one, or declare it a specialisation of the other, with its reason]
-/
#guard_msgs in
run_meta do
  logInfo m!"{← withExtra ``deadLaw}"
  logInfo m!"{← withExtra ``secondLaw}"

/-! ## The reference: a derived lift of comparable shape (Q5) -/

-- `Pt` (two numbers) is lifted but has no reference type, so it is not connected to the runtime:
-- its lift has only the instances `deriving Lifted` emits before the connection. The comparison shows
-- how far a derived lift is from the product's capabilities; it is not a requirement (Q5).
/--
info: reference Cleap.Tests.RegressTypes.Pt.L against the contract of Prod.L: 3 instances
  rows supplied: [terms, lifting]
  rows in part: []
  rows not supplied: [meaning, typing, order, scope, branching, demand bound, generator facts, legality, joint meaning, counting]
  classes with no row: []
-/
#guard_msgs in
#owner_contract_reference Cleap.Std.Contract.prod Cleap.Tests.RegressTypes.Pt.L

/-! ## T4: a scoped result is not reused after the scope changes (Q4) -/

/-- A root that reaches well-founded recursion only through `Nat.gcd`. -/
def e6root : Nat := Nat.gcd 4 6

-- Scope A holds `Nat.gcd`, so check 1 walks into it and finds its well-founded recursion; scope B
-- doesn't. Run in that order with one shared memo, B's result is the reference walk's (empty): the memo
-- did not carry A's scope results over (the second and third results agree).
/-- info: [Nat.gcd._unary] [] [] -/
#guard_msgs in
run_meta do
  let env ← getEnv
  let root := `Cleap.Bridge.E6Tests.e6root
  let a : NameSet := (({} : NameSet).insert root).insert ``Nat.gcd
  let b : NameSet := ({} : NameSet).insert root
  let run : StateM (Cleap.Meta.StructMemo × Cleap.Meta.ScopeMemo) _ := do
    let ra ← Cleap.Meta.structuralViolationsM env a root {}
    let rb ← Cleap.Meta.structuralViolationsM env b root {}
    return (ra, rb)
  let ((ra, rb), _) := run.run ({}, {})
  logInfo m!"{ra} {rb} {Cleap.Meta.structuralViolations env b root}"

end Cleap.Bridge.E6Tests
