import Cleap.Bridge.G12Claims
import Cleap.Bridge.GraphTele

/-!
# Cleap.Bridge.G16Matches: a `match` on a pair after the guards (step G16.4)

Tests of doc/TASK-G16.md E4, E7 and T7. The match stays where it stands: the key equation says behind which guard the
pair is opened, and the program is cut there, and not above the guard, at fuel 0. Opening a pair that a guard has read
already, or one that nothing has read, changes no result.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)

set_option guard_msgs.diff false

namespace Cleap.Bridge.G16Matches

/-! ## After one guard: on the pair it read, and on another -/

@[logic] def same1 : N × N :=
  let p : N × N := free; atom!(p.1 ≤ p.2) &> match p with | (x, y) => (y, x)

@[logic] def other1 : N × N :=
  let p : N × N := free; let q : N × N := free
  atom!(p.1 ≤ p.2) &> match q with | (x, y) => (y, x)

/--
info: Cleap.Bridge.G16Matches.same1.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Matches.same1.guard_shape; realisation: binding 1: free, the pair hole on [0]
opened: the pair on [0] behind guard 1, by a choice with one alternative, its constructor; the program is cut at fuel 0 and the same from fuel 1 on (layered_value_cut; step G16)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source same1

/--
info: same1.guard_shape : ∀ (n : Nat),
  same1.L n.succ KicsLean.Supply.root =
    G16Guards.below
      [G16Guards.Layer.guard (KicsLean.ID.prog [1])
          {
            terms :=
              [(KicsLean.ID.arg 0 (KicsLean.ID.prog [0]), Int.ofNat 1),
                (KicsLean.ID.arg 1 (KicsLean.ID.prog [0]), Int.negSucc 0)],
            const := Int.ofNat 0, rel := KicsLean.LinRel.le },
        G16Guards.Layer.opening [0]]
      (Prod.L.mk (L.hole (KicsLean.ID.arg 1 (KicsLean.ID.prog [0])))
        (L.hole (KicsLean.ID.arg 0 (KicsLean.ID.prog [0]))))
-/
#guard_msgs in #check @same1.guard_shape

/-- **The guard stands above the opening**, also at fuel 0, where the program is cut below both. -/
theorem same1_cut : same1.L 0 KicsLean.Supply.root =
    G16Guards.below [.guard (.prog [1]) ⟨[(.arg 0 (.prog [0]), 1), (.arg 1 (.prog [0]), -1)], 0, .le⟩, .opening [0]]
      KicsLean.NonDet.cut := rfl

/--
info: #logic_graph Cleap.Bridge.G16Matches.same1: no public input; private bindings: free p
observation: the result, of type N × N
same1.graph: the graph, the results the query admits
same1.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat p₂) (Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph same1

/--
info: #logic_graph_sound Cleap.Bridge.G16Matches.same1:
  same1.soundAt: every result the search represents is in the graph; it holds at every schedule
  same1.soundAtRead: the same, read through same1.graph_iff
  the closed soundness is `Cleap.Bridge.G16Matches.same1.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound same1

/--
info: #logic_graph_covers Cleap.Bridge.G16Matches.same1 at `Cleap.Bridge.defaultSchedule`:
  same1.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  same1.coversAtRead: the same, read through same1.graph_iff
  the closed coverage is `Cleap.Bridge.G16Matches.same1.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers same1

/--
info: #logic_derive_claims Cleap.Bridge.G16Matches.same1 (from its source theorem same1.sourceA):
  certified: same1.certified
  sound: same1.sound
  covered: same1.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: same1.correct
-/
#guard_msgs in #logic_derive_claims same1

/--
info: Cleap.Bridge.G16Matches.other1.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Matches.other1.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the pair hole on [1]
opened: the pair on [1] behind guard 1, by a choice with one alternative, its constructor; the program is cut at fuel 0 and the same from fuel 1 on (layered_value_cut; step G16)
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source other1

/--
info: #logic_graph Cleap.Bridge.G16Matches.other1: no public input; private bindings: free p, q
observation: the result, of type N × N
other1.graph: the graph, the results the query admits
other1.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ q₁ q₂, p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat q₂) (Val.ofNat q₁) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, the pair q as q₁, q₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph other1

/--
info: #logic_graph_sound Cleap.Bridge.G16Matches.other1:
  other1.soundAt: every result the search represents is in the graph; it holds at every schedule
  other1.soundAtRead: the same, read through other1.graph_iff
  the closed soundness is `Cleap.Bridge.G16Matches.other1.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound other1

/--
info: #logic_graph_covers Cleap.Bridge.G16Matches.other1 at `Cleap.Bridge.defaultSchedule`:
  other1.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  other1.coversAtRead: the same, read through other1.graph_iff
  the closed coverage is `Cleap.Bridge.G16Matches.other1.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers other1

/--
info: #logic_derive_claims Cleap.Bridge.G16Matches.other1 (from its source theorem other1.sourceA):
  certified: other1.certified
  sound: other1.sound
  covered: other1.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: other1.correct
-/
#guard_msgs in #logic_derive_claims other1

/-! ## After two guards -/

@[logic] def same2 : N × N :=
  let p : N × N := free; atom!(p.1 ≤ p.2) &> atom!(1 ≤ p.1) &> match p with | (x, y) => (y, x)

@[logic] def other2 : N × N :=
  let p : N × N := free; let q : N × N := free
  atom!(p.1 ≤ p.2) &> atom!(1 ≤ p.1) &> match q with | (x, y) => (x, y)

/--
info: same2.sourceA: the answers of `Cleap.Bridge.G16Matches.same2` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ p.2) &> (atom!(1 ≤ p.1) &> (match p with | (x, y) => (y, x)))
-/
#guard_msgs in #logic_pair_source same2

/--
info: #logic_graph Cleap.Bridge.G16Matches.same2: no public input; private bindings: free p
observation: the result, of type N × N
same2.graph: the graph, the results the query admits
same2.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ 1 ≤ p₁ ∧ v = Val.pair (Val.ofNat p₂) (Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph same2

/--
info: #logic_graph_sound Cleap.Bridge.G16Matches.same2:
  same2.soundAt: every result the search represents is in the graph; it holds at every schedule
  same2.soundAtRead: the same, read through same2.graph_iff
  the closed soundness is `Cleap.Bridge.G16Matches.same2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound same2

/--
info: #logic_graph_covers Cleap.Bridge.G16Matches.same2 at `Cleap.Bridge.defaultSchedule`:
  same2.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  same2.coversAtRead: the same, read through same2.graph_iff
  the closed coverage is `Cleap.Bridge.G16Matches.same2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers same2

/--
info: #logic_derive_claims Cleap.Bridge.G16Matches.same2 (from its source theorem same2.sourceA):
  certified: same2.certified
  sound: same2.sound
  covered: same2.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: same2.correct
-/
#guard_msgs in #logic_derive_claims same2

/--
info: other2.sourceA: the answers of `Cleap.Bridge.G16Matches.other2` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let q := free; atom!(p.1 ≤ p.2) &> (atom!(1 ≤ p.1) &> (match q with | (x, y) => (x, y)))
-/
#guard_msgs in #logic_pair_source other2

/--
info: #logic_graph Cleap.Bridge.G16Matches.other2: no public input; private bindings: free p, q
observation: the result, of type N × N
other2.graph: the graph, the results the query admits
other2.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ q₁ q₂, p₁ ≤ p₂ ∧ 1 ≤ p₁ ∧ v = Val.pair (Val.ofNat q₁) (Val.ofNat q₂) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, the pair q as q₁, q₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph other2

/--
info: #logic_graph_sound Cleap.Bridge.G16Matches.other2:
  other2.soundAt: every result the search represents is in the graph; it holds at every schedule
  other2.soundAtRead: the same, read through other2.graph_iff
  the closed soundness is `Cleap.Bridge.G16Matches.other2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound other2

/--
info: #logic_graph_covers Cleap.Bridge.G16Matches.other2 at `Cleap.Bridge.defaultSchedule`:
  other2.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  other2.coversAtRead: the same, read through other2.graph_iff
  the closed coverage is `Cleap.Bridge.G16Matches.other2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers other2

/--
info: #logic_derive_claims Cleap.Bridge.G16Matches.other2 (from its source theorem other2.sourceA):
  certified: other2.certified
  sound: other2.sound
  covered: other2.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: other2.correct
-/
#guard_msgs in #logic_derive_claims other2

/-! ## Between two guards, and one inside another -/

@[logic] def between : N × N :=
  let p : N × N := free
  atom!(p.1 ≤ p.2) &> match p with | (x, y) => atom!(1 ≤ x) &> (y, x)

@[logic] def nested : N × N :=
  let p : N × N := free; let q : N × N := free
  atom!(p.1 ≤ p.2) &> match q with
    | (x, y) => atom!(1 ≤ x) &> match p with | (a, _) => (y, a)

/-- A `match` before the first guard and another behind it: the pair is matched twice and has one root. -/
@[logic] def around : N × N :=
  let p : N × N := free
  match p with
  | (x, _) => atom!(1 ≤ x) &> match p with | (_, y) => atom!(y ≤ 2) &> (y, x)

/--
info: between.sourceA: the answers of `Cleap.Bridge.G16Matches.between` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ p.2) &> (match p with | (x, y) => atom!(1 ≤ x) &> (y, x))
-/
#guard_msgs in #logic_pair_source between

/--
info: between.guard_shape : ∀ (n : Nat),
  between.L n.succ KicsLean.Supply.root =
    G16Guards.below
      [G16Guards.Layer.guard (KicsLean.ID.prog [1])
          {
            terms :=
              [(KicsLean.ID.arg 0 (KicsLean.ID.prog [0]), Int.ofNat 1),
                (KicsLean.ID.arg 1 (KicsLean.ID.prog [0]), Int.negSucc 0)],
            const := Int.ofNat 0, rel := KicsLean.LinRel.le },
        G16Guards.Layer.opening [0],
        G16Guards.Layer.guard (KicsLean.ID.prog [2])
          { terms := [(KicsLean.ID.arg 0 (KicsLean.ID.prog [0]), Int.negSucc 0)], const := Int.ofNat 1,
            rel := KicsLean.LinRel.le }]
      (Prod.L.mk (L.hole (KicsLean.ID.arg 1 (KicsLean.ID.prog [0])))
        (L.hole (KicsLean.ID.arg 0 (KicsLean.ID.prog [0]))))
-/
#guard_msgs in #check @between.guard_shape

/--
info: #logic_graph Cleap.Bridge.G16Matches.between: no public input; private bindings: free p
observation: the result, of type N × N
between.graph: the graph, the results the query admits
between.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ 1 ≤ p₁ ∧ v = Val.pair (Val.ofNat p₂) (Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph between

/--
info: #logic_derive_claims Cleap.Bridge.G16Matches.between (from its source theorem between.sourceA):
  certified: between.certified
  sound: between.sound
  covered: between.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: between.correct
-/
#guard_msgs in #logic_derive_claims between

/--
info: Cleap.Bridge.G16Matches.nested.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Matches.nested.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the pair hole on [1]
opened: the pair on [1] behind guard 1, the pair on [0] behind guard 2, by a choice with one alternative, its constructor; the program is cut at fuel 0 and the same from fuel 1 on (layered_value_cut; step G16)
guards: 2, each with its own identity, taken one at a time (step G16)
  1. on [2]: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
  2. on [3]: an atom on field 0 of the pair on [1] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source nested

/--
info: #logic_graph Cleap.Bridge.G16Matches.nested: no public input; private bindings: free p, q
observation: the result, of type N × N
nested.graph: the graph, the results the query admits
nested.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ q₁ q₂, p₁ ≤ p₂ ∧ 1 ≤ q₁ ∧ v = Val.pair (Val.ofNat q₂) (Val.ofNat p₁) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, the pair q as q₁, q₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph nested

/--
info: #logic_graph_sound Cleap.Bridge.G16Matches.nested:
  nested.soundAt: every result the search represents is in the graph; it holds at every schedule
  nested.soundAtRead: the same, read through nested.graph_iff
  the closed soundness is `Cleap.Bridge.G16Matches.nested.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound nested

/--
info: #logic_graph_covers Cleap.Bridge.G16Matches.nested at `Cleap.Bridge.defaultSchedule`:
  nested.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  nested.coversAtRead: the same, read through nested.graph_iff
  the closed coverage is `Cleap.Bridge.G16Matches.nested.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers nested

/--
info: #logic_derive_claims Cleap.Bridge.G16Matches.nested (from its source theorem nested.sourceA):
  certified: nested.certified
  sound: nested.sound
  covered: nested.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: nested.correct
-/
#guard_msgs in #logic_derive_claims nested

/--
info: Cleap.Bridge.G16Matches.around.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Matches.around.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: another name of the pair 1 (its one root; step G15.1)
opened: the pairs on [[0]], each by a choice with one alternative, its constructor; the program is cut at fuel 0 and the same from fuel 1 on (layered_value_cut; step G16)
guards: 2, each with its own identity, taken one at a time (step G16)
  1. on [1]: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
  2. on [2]: an atom on field 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source around

/--
info: #logic_graph Cleap.Bridge.G16Matches.around: no public input; private bindings: free p
observation: the result, of type N × N
around.graph: the graph, the results the query admits
around.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 1 ≤ p₁ ∧ p₂ ≤ 2 ∧ v = Val.pair (Val.ofNat p₂) (Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph around

/--
info: #logic_derive_claims Cleap.Bridge.G16Matches.around (from its source theorem around.sourceA):
  certified: around.certified
  sound: around.sound
  covered: around.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: around.correct
-/
#guard_msgs in #logic_derive_claims around

/--
info: 'Cleap.Bridge.G16Matches.same1.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms same1.correct
/--
info: 'Cleap.Bridge.G16Matches.other2.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms other2.correct

end Cleap.Bridge.G16Matches
