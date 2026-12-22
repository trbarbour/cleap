import Cleap.Bridge.V23Class
import Cleap.Bridge.V23Lams
import Cleap.Bridge.V20Fixtures

/-!
# Cleap.Bridge.V23Fixtures: `#logic_occurrences`, and the regression against step V20 (steps V23.2, V23.3)

doc/TASK-V23.md W6, W8, H4. In an audited module, as `Cleap.Bridge.V20Fixtures`: the command's
registration check, its injected failures with a retry, its evidence for `List.filter`, a unit whose
two readings differ, and one outside the class.

`filter_inv` and `filter_g3Obl` prove step V20's invariant and step V21's obligation for `List.filter`
again, from the term: the statements are those that the commands of those steps emit.
-/

namespace Cleap.Bridge.V23Fixtures

open Cleap.Bridge.V20Filter (G3Inv Pred)

/--
info: rollback: command `Cleap.Bridge.V23Class.elabLogicOccurrences`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.V23Class.elabLogicOccurrences in
#logic_occurrences List.filter

/--
info: rollback: command `Cleap.Bridge.V23Class.elabLogicOccurrences`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.V23Class.elabLogicOccurrences at "decl" in
#logic_occurrences List.filter

/--
info: #logic_occurrences List.filter: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2))), with 3 runs; the arm written from it is production's, and reads back as it; List.filter.occObl (the obligation of G3), from List.filter.occTerm, List.filter.occOps and List.filter.occUnit
---
info: registration: command `Cleap.Bridge.V23Class.elabLogicOccurrences`: recorded 4, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded List.filter.occObl (Cleap.Meta.generatedProofExt)
  recorded List.filter.occOps (Cleap.Meta.generatedExt)
  recorded List.filter.occTerm (Cleap.Meta.generatedExt)
  recorded List.filter.occUnit (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.V23Class.elabLogicOccurrences in
#logic_occurrences List.filter

/--
info: @List.filter.occObl : ∀ {α : Type} [inst : KicsLean.NonDet α],
  V23Rec.Obl List.filter.L List.filter.G List.filter.M1.L List.filter.occOps List.filter.occTerm
-/
#guard_msgs in
#check @List.filter.occObl

/-- info: 'List.filter.occObl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms List.filter.occObl

/--
info: def List.filter.occTerm : V23Term.Tm [] [] V23Term.Ty.list :=
(V23Term.Tm.ask 0).bind
  ((V23Term.Tm.read V23Term.Ix.here).select (V23Term.Tm.call 1) (V23Term.Tm.op1 0 (V23Term.Tm.call 2)))
-/
#guard_msgs in
#print List.filter.occTerm

/--
info: def List.filter.occOps : {α : Type} → [KicsLean.NonDet α] → α → V21Occ.Ops (List.L α) :=
fun {α} [KicsLean.NonDet α] h => V21Occ.Ops.ofLists List.L.fail [] [fun r => List.L.cons h r] []
-/
#guard_msgs in
#print List.filter.occOps

/-! ## The regression -/

/-- V20's invariant, from the term. -/
theorem filter_inv {α : Type} [KicsLean.NonDet α] (n : Nat) (p : Pred α) (x : _root_.List.L α) :
    G3Inv List.filter.L 0 1 2 n p x :=
  V23Rec.filterTerm_inv List.filter.occObl n p x

/-- V21's obligation, with its invariant from the term. -/
theorem filter_g3Obl {α : Type} [KicsLean.NonDet α] :
    V21Occ.G3Obl (List.filter.L (α := α)) List.filter.G List.filter.M1.L List.filter.g3Ops
      List.filter.g3Body 0 1 2 :=
  V21Occ.g3Obl_of (fun _ _ _ _ _ _ => rfl) List.filter.occUnit.2.2.1 List.filter.occUnit.2.2.2
    (by decide) (by decide) filter_inv

-- the same statements as steps V20 and V21 emit
example : type_of% @filter_inv = type_of% @List.filter.g3Inv := rfl
example : type_of% @filter_g3Obl = type_of% @List.filter.g3Obl := rfl

/--
info: 'Cleap.Bridge.V23Fixtures.filter_g3Obl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms filter_g3Obl

/-! ## The other units -/

/--
info: #logic_occurrences Cleap.Bridge.V23Lams.early: bind (call 0) (bind (ask 1) (select (read 0) (read 1) (op1 0 (read 1)))), with 2 runs; the arm written from it is production's, and reads back as it; Cleap.Bridge.V23Lams.early.occObl (the obligation of G3), from Cleap.Bridge.V23Lams.early.occTerm, Cleap.Bridge.V23Lams.early.occOps and Cleap.Bridge.V23Lams.early.occUnit
-/
#guard_msgs in
#logic_occurrences Cleap.Bridge.V23Lams.early

/--
info: #logic_occurrences Cleap.Bridge.V23Lams.reject: bind (ask 0) (select (read 0) (op1 0 (call 1)) (call 2)), with 3 runs; the arm written from it is production's, and reads back as it; Cleap.Bridge.V23Lams.reject.occObl (the obligation of G3), from Cleap.Bridge.V23Lams.reject.occTerm, Cleap.Bridge.V23Lams.reject.occOps and Cleap.Bridge.V23Lams.reject.occUnit
-/
#guard_msgs in
#logic_occurrences Cleap.Bridge.V23Lams.reject

/--
info: #logic_occurrences Cleap.Bridge.V23Lams.unused: bind (call 0) (bind (ask 1) (select (read 0) (op0 0) (op0 1))), with 2 runs; the arm written from it is production's, and reads back as it; Cleap.Bridge.V23Lams.unused.occObl (the obligation of G3), from Cleap.Bridge.V23Lams.unused.occTerm, Cleap.Bridge.V23Lams.unused.occOps and Cleap.Bridge.V23Lams.unused.occUnit
-/
#guard_msgs in
#logic_occurrences Cleap.Bridge.V23Lams.unused

/--
info: #logic_occurrences Cleap.Bridge.V23Lams.inside: op1 0 (bind (ask 0) (select (read 0) (op0 0) (call 1))), with 2 runs; the arm written from it is production's, and reads back as it; Cleap.Bridge.V23Lams.inside.occObl (the obligation of G3), from Cleap.Bridge.V23Lams.inside.occTerm, Cleap.Bridge.V23Lams.inside.occOps and Cleap.Bridge.V23Lams.inside.occUnit
-/
#guard_msgs in
#logic_occurrences Cleap.Bridge.V23Lams.inside

/--
info: #logic_occurrences Cleap.Bridge.V23Lams.redex: bind (ask 0) (select (read 0) (call 1) (op1 0 (call 2))), with 3 runs; the arm written from it is production's, and reads back as it; Cleap.Bridge.V23Lams.redex.occObl (the obligation of G3), from Cleap.Bridge.V23Lams.redex.occTerm, Cleap.Bridge.V23Lams.redex.occOps and Cleap.Bridge.V23Lams.redex.occUnit
-/
#guard_msgs in
#logic_occurrences Cleap.Bridge.V23Lams.redex

-- the two readings differ: no evidence, and no error
/--
info: #logic_occurrences Cleap.Bridge.V23Lams.nested: no evidence is made. its arm can't be read: an operation in place of a Boolean: `Bool.L.true`.
From the source: bind (ask 0) (select (read 0) (call 1) (op1 0 (select (read 0) (op0 0) (call 2))))
-/
#guard_msgs in
#logic_occurrences Cleap.Bridge.V23Lams.nested

/-- error: Unknown identifier `V23Lams.nested.occTerm` -/
#guard_msgs in
#check V23Lams.nested.occTerm

-- outside the class: an error, and nothing is left
/--
error: #logic_occurrences: `Cleap.Bridge.V23Lams.listFirst` is outside the class: `Cleap.Bridge.V23Lams.listFirst.L` doesn't take a supply, a predicate and a list, in this order
-/
#guard_msgs in
#logic_occurrences Cleap.Bridge.V23Lams.listFirst

/-- error: Unknown identifier `V23Lams.listFirst.occTerm` -/
#guard_msgs in
#check V23Lams.listFirst.occTerm

/--
error: #logic_occurrences: `List.map` is outside the class: `List.map.G` doesn't take a supply, a predicate and a list of one element type to such a list
-/
#guard_msgs in
#logic_occurrences List.map

end Cleap.Bridge.V23Fixtures
