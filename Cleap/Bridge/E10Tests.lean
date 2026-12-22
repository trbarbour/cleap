import Cleap.Bridge.GraphGenPair
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.G6Tests

/-!
# Cleap.Bridge.E10Tests: small gaps closed (step E10, tests)

doc/TASK-E10.md.

* **T1** (E10.1, A1). After `#logic_graph relW …`, a query outside the readable fragment, an unrelated
  `theorem relW.graph_iff : True` is declared; the soundness request succeeds, with no read claim.
  Before the change the request failed ("internal: `relW.graph_iff` is not an equivalence") and was
  rolled back: no soundness at all (doc/reports/REPORT-E10.md).
* **T2** (E10.1, A2). A user theorem of the right shape under the name `q.graph_iff`, unregistered: not
  picked up (before the change it was). Registered with `@[logic_graph_read q]`: used. Registered with
  a wrong shape, or a second time: refused at registration.
* **T3** (E10.1). A failure injected right after the record is written (checkpoint `"readRecord"`):
  nothing remains, no record either; the retry succeeds and records.
* **T4** (E10.2, A3, A4). `reachedConsts` with fuel 3 on a longer chain of definitions: incomplete, and
  the absence test fails on it. A wrapper outside the traversed namespace that reaches `HoleScalar`:
  reported by name as outside the walk's reach.
-/

/-- A wrapper outside `Cleap.Bridge` (the walk's namespace) that reaches the class `HoleScalar`. -/
def Cleap.E10Wrap.holeCode : KicsLean.TypeCode :=
  Cleap.Bridge.PairEnvKit.HoleScalar.code (α := Cleap.Std.N.L)

namespace Cleap.Bridge.E10Tests

open Lean Meta
open Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Std (N)

/-! ## T1: an unrelated declaration under the name `q.graph_iff` -/

/-- A local binding of a guarded term: outside the readable fragment. (Until step M5 this query returned
`w`, and was outside because of its two private unknowns; until step G13 it returned `w <|> x`. Both are
read now.) -/
@[logic] def relW : N := let x : N := free; let w : N := free; let z : N := free;
  let y : N := free; let r : N := (atom!(z = w) &> w); atom!(x + 1 ≤ y) &> atom!(w = x + y) &> r

/--
info: #logic_graph Cleap.Bridge.E10Tests.relW: public inputs x : N, y : N (in this order); private bindings: free w, z; other r
observation: the result, of type N
relW.graph: the graph, relating each public input to the results it admits
Cleap.Bridge.E10Tests.relW.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a local binding of something that is not a value of the inputs (a result that is not built from the inputs (`guard`))); the claims stay over the source term
-/
#guard_msgs in #logic_graph relW public x y

/-- The mutant of the review (REVIEW-R1-A1-G5-G6-V16-P15-E9-U1 §3): a theorem under the name. -/
theorem relW.graph_iff : True := trivial

/--
info: #logic_graph_sound Cleap.Bridge.E10Tests.relW:
  relW.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
-/
#guard_msgs in #logic_graph_sound relW

/-- info: [true, false] -/
#guard_msgs in
#eval show MetaM _ from do
  let env ← getEnv
  return [`Cleap.Bridge.E10Tests.relW.soundAt, `Cleap.Bridge.E10Tests.relW.soundAtRead].map env.contains

/-! ## T2: a user's theorem is used only when registered -/

/-- The statement a user might prove for `relV` (here, trivially, the graph itself). -/
@[logic] def relV : N := let x : N := free; let w : N := free; let z : N := free;
  let y : N := free; let r : N := (atom!(z = w) &> w); atom!(x + 1 ≤ y) &> atom!(w = x + y) &> r

#guard_msgs (drop info) in #logic_graph relV public x y

/-- Right shape, right name, not registered. -/
theorem relV.graph_iff : ∀ (x y : Nat) (v : Val .nat),
    selGraph relV.sel relV.body (Val.ofNat x, Val.ofNat y, ()) v ↔
      selGraph relV.sel relV.body (Val.ofNat x, Val.ofNat y, ()) v := fun _ _ _ => Iff.rfl

-- Not picked up: no read claim (before step E10.1, `relV.soundAtRead` was emitted through it).
/--
info: #logic_graph_sound Cleap.Bridge.E10Tests.relV:
  relV.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
-/
#guard_msgs in #logic_graph_sound relV

/-- A second query, for the registered case. -/
@[logic] def relU : N := let x : N := free; let w : N := free; let z : N := free;
  let y : N := free; let r : N := (atom!(z = w) &> w); atom!(x + 1 ≤ y) &> atom!(w = x + y) &> r

#guard_msgs (drop info) in #logic_graph relU public x y

-- A wrong shape: refused at registration.
/--
error: #logic_graph: `Cleap.Bridge.E10Tests.relU_one` can't be registered as the readable theorem of `Cleap.Bridge.E10Tests.relU`: it quantifies over 2 variable(s); the generator's statement quantifies over 2 input number(s) and the result value
-/
#guard_msgs in
@[logic_graph_read relU] theorem relU_one : ∀ (x : Nat) (v : Val .nat),
    selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat x, ()) v ↔
      selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat x, ()) v := fun _ _ => Iff.rfl

/--
error: #logic_graph: `Cleap.Bridge.E10Tests.relU_swapped` can't be registered as the readable theorem of `Cleap.Bridge.E10Tests.relU`: the left side of its equivalence is not the graph at the decoded input
  selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat y, ()) v
-/
#guard_msgs in
@[logic_graph_read relU] theorem relU_swapped : ∀ (x y : Nat) (v : Val .nat),
    selGraph relU.sel relU.body (Val.ofNat y, Val.ofNat x, ()) v ↔
      selGraph relU.sel relU.body (Val.ofNat y, Val.ofNat x, ()) v := fun _ _ _ => Iff.rfl

/--
error: #logic_graph: `Cleap.Bridge.E10Tests.relU_prop` can't be registered as the readable theorem of `Cleap.Bridge.E10Tests.relU`: its conclusion is not an equivalence
-/
#guard_msgs in
@[logic_graph_read relU] theorem relU_prop : ∀ (x y : Nat) (v : Val .nat),
    selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat y, ()) v →
      selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat y, ()) v := fun _ _ _ h => h

/-- The registered alternative (any name). -/
@[logic_graph_read relU] theorem relU_read : ∀ (x y : Nat) (v : Val .nat),
    selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat y, ()) v ↔
      selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat y, ()) v := fun _ _ _ => Iff.rfl

-- A second registration: refused.
/--
error: #logic_graph: `Cleap.Bridge.E10Tests.relU_again` can't be registered as the readable theorem of `Cleap.Bridge.E10Tests.relU`: `Cleap.Bridge.E10Tests.relU` already has a readable theorem, `Cleap.Bridge.E10Tests.relU_read` (registered)
-/
#guard_msgs in
@[logic_graph_read relU] theorem relU_again : ∀ (x y : Nat) (v : Val .nat),
    selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat y, ()) v ↔
      selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat y, ()) v := fun _ _ _ => Iff.rfl

-- Used: the read claim goes through the registered theorem.
/--
info: #logic_graph_sound Cleap.Bridge.E10Tests.relU:
  relU.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  relU.soundAtRead: the same, read through relU_read
-/
#guard_msgs in #logic_graph_sound relU

/-- The read claim's statement: `relU_read`'s right side. -/
example : type_of% @relU.soundAtRead = ∀ (x y : Nat) (σ : KicsLean.Valuation) (v : Val .nat),
    PVal.gval (σ (.prog [0])) = Val.ofNat x → PVal.gval (σ (.prog [3])) = Val.ofNat y →
    CandRep relU.ctx relU.L scalarView σ v →
    selGraph relU.sel relU.body (Val.ofNat x, Val.ofNat y, ()) v := rfl

-- A query with no graph: refused.
@[logic] def relN : N := let x : N := free; atom!(2 ≤ x) &> x

/--
error: #logic_graph: `Cleap.Bridge.E10Tests.relN_read` can't be registered as the readable theorem of `Cleap.Bridge.E10Tests.relN`: `Cleap.Bridge.E10Tests.relN` has no graph (run `#logic_graph Cleap.Bridge.E10Tests.relN public …` first)
-/
#guard_msgs in
@[logic_graph_read relN] theorem relN_read : True ↔ True := Iff.rfl

-- A query in the fragment already has its generated theorem: a registration is refused.
#guard_msgs (drop info) in #logic_graph relN public x

/--
error: #logic_graph: `Cleap.Bridge.E10Tests.relN_read2` can't be registered as the readable theorem of `Cleap.Bridge.E10Tests.relN`: `Cleap.Bridge.E10Tests.relN` already has a readable theorem, `Cleap.Bridge.E10Tests.relN.graph_iff` (generated)
-/
#guard_msgs in
@[logic_graph_read relN] theorem relN_read2 : True ↔ True := Iff.rfl

/-- The registration's registration check (D29): it records, and emits nothing. -/
@[logic] def relR : N := let x : N := free; let w : N := free; let z : N := free;
  let r : N := (atom!(z = w) &> w); atom!(w = x) &> r

#guard_msgs (drop info) in #logic_graph relR public x

theorem relR_read : ∀ (x : Nat) (v : Val .nat),
    selGraph relR.sel relR.body (Val.ofNat x, ()) v ↔ selGraph relR.sel relR.body (Val.ofNat x, ()) v :=
  fun _ _ => Iff.rfl

/--
info: rollback: attribute `logic_graph_read`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 0 declarations
-/
#guard_msgs in
#e8_rollback attribute logic_graph_read in
attribute [logic_graph_read relR] relR_read

/--
info: registration: attribute `logic_graph_read`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check attribute logic_graph_read in
attribute [logic_graph_read relR] relR_read

/-! ## T3: a failure injected after the record is written -/

/-- In the fragment: `#logic_graph` writes the record. -/
@[logic] def regR : N := let x : N := free; atom!(3 ≤ x) &> x

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure at its checkpoint "readRecord" left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph at "readRecord" in
#logic_graph regR public x

-- Nothing was recorded; the request itself (`#e8_rollback`'s retry is a dry run) records.
/-- info: none -/
#guard_msgs in
#eval show MetaM _ from do
  return (← Cleap.Bridge.GraphGen.readRecord? `Cleap.Bridge.E10Tests.regR).map fun r => (r.thm, r.generated)

#guard_msgs (drop info) in #logic_graph regR public x

/-- info: some (`Cleap.Bridge.E10Tests.regR.graph_iff, true) -/
#guard_msgs in
#eval show MetaM _ from do
  return (← Cleap.Bridge.GraphGen.readRecord? `Cleap.Bridge.E10Tests.regR).map fun r => (r.thm, r.generated)

/-! ## T4: the walk's fuel and reach (E10.2) -/

open Cleap.Bridge.G6Tests (reachedConsts isHoleScalar)

def chain0 : Nat := 0
def chain1 : Nat := chain0 + 1
def chain2 : Nat := chain1 + 1
def chain3 : Nat := chain2 + 1
def chain4 : Nat := chain3 + 1
def chain5 : Nat := chain4 + 1

-- Fuel 3 on a chain of six: incomplete, so `chain0` is not reported absent (before step E10.2 the
-- walk returned the set it had, without `chain0`, and an absence test passed).
/-- info: (false, false, false) -/
#guard_msgs in
#eval show MetaM _ from do
  let r ← reachedConsts ``chain5 (fuel := 3)
  return (r.complete, r.seen.contains ``chain0, r.absent (· == ``chain0))

-- With the default fuel: complete, and `chain0` reached.
/-- info: (true, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let r ← reachedConsts ``chain5
  return (r.complete, r.present (· == ``chain0))

/-- A bridge definition whose meaning reaches `HoleScalar` only through the wrapper. -/
def wrapUse : KicsLean.TypeCode := Cleap.E10Wrap.holeCode

-- The walk does not follow the wrapper: `HoleScalar` is not seen, and the wrapper is reported by name
-- as outside the walk's reach (A4: a pin for `HoleScalar`, not a general audit).
/-- info: (true, false, true) -/
#guard_msgs in
#eval show MetaM _ from do
  let r ← reachedConsts ``wrapUse
  return (r.complete, r.present isHoleScalar, r.unexpanded.contains ``Cleap.E10Wrap.holeCode)

end Cleap.Bridge.E10Tests
