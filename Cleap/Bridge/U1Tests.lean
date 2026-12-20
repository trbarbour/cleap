import Cleap.Bridge.GraphGenPair
import Audit.Registration
import Cleap.Bridge.E8Rollback

/-!
# Cleap.Bridge.U1Tests: the user layer's tests (step U1, T1–T5, G3)

doc/TASK-U1.md. The two pages (`Cleap/Bridge/FirstPage.lean`, `Cleap/Bridge/G4Tutorial.lean`) pin
the short messages; this module pins the rest.

* **T1.** A shadowed binder gets a distinct name by the stated suffix rule (`x`, then `x_1`), and
  the same text on a second run.
* **T2.** The long mode, pinned once (`set_option cleap.messages.long true`).
* **T3.** A claim missing for want of the solver's progress along a leaf: the short message names
  the claim and the missing fact.
* **T5.** A private unknown `w` between the public ones: outside U1's fragment, refused by name.
  Since step U2 it is read (the one-point rule: `w` is the result), so `relW.graph_iff` and
  `relW.soundAtRead` are emitted; `relW.soundAt`'s statement is unchanged.
* **Registration, rollback.** The readable claims of the number route are recorded, and a failure
  injected after them leaves nothing.
* **G3.** A number query with an atom: `q.graph_iff`, `q.soundAtRead` and `q.coversAtRead`
  generated, their statements pinned.
-/

namespace Cleap.Bridge.U1Tests

open KicsLean Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Std (N)

/-! ## T1: shadowed binders, stable names -/

/-- `x` shadowed by a `let` of the same name. -/
@[logic] def sh : N :=
  let x : N := free; let x : N := N.succ x; let y : N := N.succ (N.succ N.zero); atom!(x ≤ y) &> x

/--
info: sh := let x := free; let x_1 := x + 1; let y := 2; atom!(x_1 ≤ y) &> x_1
-/
#guard_msgs in #logic_print sh

-- The second run prints the same text.
/--
info: sh := let x := free; let x_1 := x + 1; let y := 2; atom!(x_1 ≤ y) &> x_1
-/
#guard_msgs in #logic_print sh

-- The full term, by option: printed, not pinned (it is the elaborated source term).
#guard_msgs (drop info) in
set_option cleap.print.full true in
#logic_print sh

/-! ## G3: a number query with an atom -/

/-- `y` with `x + 1 ≤ y`; both public. -/
@[logic] def rel2 : N := let x : N := free; let y : N := free; atom!(x + 1 ≤ y) &> y

/--
info: #logic_graph Cleap.Bridge.U1Tests.rel2: public inputs x : N, y : N (in this order); private unknowns: none
observation: the result, of type N
rel2.graph: the graph, relating each public input to the results it admits
rel2.graph_iff: at the input x, y, the result v is in the graph exactly when x + 1 ≤ y ∧ v = Val.ofNat y
-/
#guard_msgs in #logic_graph rel2 public x y
/--
info: #logic_graph_sound Cleap.Bridge.U1Tests.rel2:
  rel2.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  rel2.soundAtRead: the same, read through rel2.graph_iff
-/
#guard_msgs in #logic_graph_sound rel2

/-! ## T2: the long mode, once -/

/--
info: #logic_graph_covers Cleap.Bridge.U1Tests.rel2 at Cleap.Bridge.defaultSchedule: public roots [[0], [1]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.U1Tests.rel2.cmpAt: 3 rule applications: Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.U1Tests.rel2.cmpF: derived from Cleap.Bridge.U1Tests.rel2.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.U1Tests.rel2.cmpAt,
 Cleap.Bridge.U1Tests.rel2.cmpF,
 Cleap.Bridge.U1Tests.rel2.graphCovers,
 Cleap.Bridge.U1Tests.rel2.coversAt,
 Cleap.Bridge.U1Tests.rel2.coversAtRead]
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_graph_covers rel2

/-- The readable graph. -/
example : type_of% @rel2.graph_iff = ∀ (x y : Nat) (v : Val .nat),
    selGraph rel2.sel rel2.body (Val.ofNat x, Val.ofNat y, ()) v ↔ x + 1 ≤ y ∧ v = Val.ofNat y :=
  rfl

/-- Soundness, read: at a valuation whose public roots decode to `x` and `y`. -/
example : type_of% @rel2.soundAtRead = ∀ (x y : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog [0])) = Val.ofNat x → PVal.gval (σ (.prog [1])) = Val.ofNat y →
    CandRep rel2.ctx rel2.L scalarView σ v → x + 1 ≤ y ∧ v = Val.ofNat y := rfl

/-- Coverage, read. -/
example : type_of% @rel2.coversAtRead = ∀ (x y : Nat) (v : Val .nat), x + 1 ≤ y ∧ v = Val.ofNat y →
    ∃ σ, Dom rel2.ctx (ifaceN rel2.pubs) σ ∧ σ (.prog [0]) = Cleap.Tests.AtomSurface.gn x ∧
      σ (.prog [1]) = Cleap.Tests.AtomSurface.gn y ∧
      LateRep rel2.ctx defaultSchedule rel2.L scalarView σ v := rfl

/--
info: 'Cleap.Bridge.U1Tests.rel2.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms rel2.coversAtRead

/-! ## T5: a private unknown (read since step U2); the claims unchanged -/

/-- A private unknown `w` between the public ones. -/
@[logic] def relW : N := let x : N := free; let w : N := free; let y : N := free;
  atom!(x + 1 ≤ y) &> atom!(w = x + y) &> w

/--
info: #logic_graph Cleap.Bridge.U1Tests.relW: public inputs x : N, y : N (in this order); private unknowns: w
observation: the result, of type N
relW.graph: the graph, relating each public input to the results it admits
relW.graph_iff: at the input x, y, the number v is in the graph exactly when x + 1 ≤ y ∧ v = x + y (on numbers: the private unknown is the result, removed by the one-point rule)
-/
#guard_msgs in #logic_graph relW public x y
/--
info: #logic_graph_sound Cleap.Bridge.U1Tests.relW:
  relW.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  relW.soundAtRead: the same, read through relW.graph_iff
-/
#guard_msgs in #logic_graph_sound relW

/-- The soundness stays over the source term. -/
example : type_of% @relW.soundAt = ∀ (x y : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog [0])) = Val.ofNat x → PVal.gval (σ (.prog [2])) = Val.ofNat y →
    CandRep relW.ctx relW.L scalarView σ v →
    selGraph relW.sel relW.body (Val.ofNat x, Val.ofNat y, ()) v := rfl

/-! ## Registration and rollback: the readable claims are recorded, and rolled back on failure

`#logic_graph` and its two evidence requests now also emit `q.graph_iff`, `q.soundAtRead` and
`q.coversAtRead` (the pair route's fixtures are in `Cleap/Bridge/G4Query.lean`). -/

/-- A number query in the fragment, for the fixtures. -/
@[logic] def regQ : N := let x : N := free; atom!(2 ≤ x) &> x

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regQ public x
/--
info: #logic_graph Cleap.Bridge.U1Tests.regQ: public input x : N; private unknowns: none
observation: the result, of type N
regQ.graph: the graph, relating each public input to the results it admits
regQ.graph_iff: at the input x, the result v is in the graph exactly when 2 ≤ x ∧ v = Val.ofNat x
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 12, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U1Tests.regQ.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U1Tests.regQ.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U1Tests.regQ.graph (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U1Tests.regQ.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.pub (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U1Tests.regQ.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.pubs (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U1Tests.regQ.pubsNodup (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.pubsTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.sel (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.U1Tests.regQ.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regQ public x
/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regQ
/--
info: #logic_graph_sound Cleap.Bridge.U1Tests.regQ:
  regQ.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  regQ.soundAtRead: the same, read through regQ.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U1Tests.regQ.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.sndAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regQ
/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regQ
/--
info: #logic_graph_covers Cleap.Bridge.U1Tests.regQ at `Cleap.Bridge.defaultSchedule`:
  regQ.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regQ.coversAtRead: the same, read through regQ.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.U1Tests.regQ.cmpAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.cmpF (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.U1Tests.regQ.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regQ

/-! ## T3: a claim missing for want of the solver's progress along a leaf -/

/-- The default schedule's stages, registered with resource growth only. -/
def resOnlyU1 : KicsLean.ISchedule := ⟨defaultSchedule.stage, defaultSchedule.solver⟩

@[logic_schedule_fact]
theorem resOnlyU1_resource : ResourceProgress resOnlyU1 := defaultSchedule_resource

/-- A pair query with a registered source theorem. -/
@[logic] def qt : N × N := let p : N × N := free; atom!(p.2 ≤ p.1) &> p

#guard_msgs (drop info) in #logic_pair_source qt

/--
info: #logic_derive_claims Cleap.Bridge.U1Tests.qt (from its source theorem qt.sourceA):
  certified: qt.certified
  sound: qt.sound
  covered: missing (the schedule `Cleap.Bridge.U1Tests.resOnlyU1` has no registered progress of its solver along a leaf)
  correct: missing (needs certified, sound and covered)
-/
#guard_msgs in #logic_derive_claims qt at resOnlyU1

end Cleap.Bridge.U1Tests
