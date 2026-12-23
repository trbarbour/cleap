import Cleap.Bridge.G12Claims
import Cleap.Bridge.GraphTele
import Cleap.Bridge.P11Surface

/-!
# Cleap.Bridge.G16Several: several guards before a pair, constants beside its fields, second names (step G16)

Tests of doc/TASK-G16.md, parts G16.1 to G16.3: T1, T4, T5, T6 and T8. The graph is the conjunction of the atoms in
the source's order, whatever the number of guards and whichever name of the pair each reads.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)

set_option guard_msgs.diff false

namespace Cleap.Bridge.G16Several

/-! ## T1: the programs of the brief, two guards and three -/

@[logic] def eq2 : N × N :=
  let p : N × N := free; atom!(p.1 = p.2) &> atom!(1 ≤ p.1) &> p

/--
info: Cleap.Bridge.G16Several.eq2.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Several.eq2.guard_shape; realisation: binding 1: free, the pair hole on [0]
guards: 2, each with its own identity, taken one at a time (step G16)
  1. on [1]: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
  2. on [2]: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source eq2

/--
info: eq2.guard_shape : ∀ (n : Nat),
  eq2.L n KicsLean.Supply.root =
    G16Guards.below
      [G16Guards.Layer.guard (KicsLean.ID.prog [1])
          {
            terms :=
              [(KicsLean.ID.arg 0 (KicsLean.ID.prog [0]), Int.ofNat 1),
                (KicsLean.ID.arg 1 (KicsLean.ID.prog [0]), Int.negSucc 0)],
            const := Int.ofNat 0, rel := KicsLean.LinRel.eq },
        G16Guards.Layer.guard (KicsLean.ID.prog [2])
          { terms := [(KicsLean.ID.arg 0 (KicsLean.ID.prog [0]), Int.negSucc 0)], const := Int.ofNat 1,
            rel := KicsLean.LinRel.le }]
      (Prod.L.hole (KicsLean.ID.prog [0]))
-/
#guard_msgs in #check @eq2.guard_shape

/--
info: #logic_graph Cleap.Bridge.G16Several.eq2: no public input; private bindings: free p
observation: the result, of type N × N
eq2.graph: the graph, the results the query admits
eq2.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ = p₂ ∧ 1 ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph eq2

/--
info: eq2.graph_iff : ∀ (v : Val (Source.Ty.nat.pair Source.Ty.nat)),
  Graph.selGraph eq2.sel eq2.body () v ↔ ∃ p₁ p₂, p₁ = p₂ ∧ 1 ≤ p₁ ∧ v = (Val.ofNat p₁).pair (Val.ofNat p₂)
-/
#guard_msgs in #check @eq2.graph_iff

/--
info: #logic_graph_sound Cleap.Bridge.G16Several.eq2:
  eq2.soundAt: every result the search represents is in the graph; it holds at every schedule
  eq2.soundAtRead: the same, read through eq2.graph_iff
  the closed soundness is `Cleap.Bridge.G16Several.eq2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound eq2

/--
info: #logic_graph_covers Cleap.Bridge.G16Several.eq2 at `Cleap.Bridge.defaultSchedule`:
  eq2.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  eq2.coversAtRead: the same, read through eq2.graph_iff
  the closed coverage is `Cleap.Bridge.G16Several.eq2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers eq2

/--
info: #logic_derive_claims Cleap.Bridge.G16Several.eq2 (from its source theorem eq2.sourceA):
  certified: eq2.certified
  sound: eq2.sound
  covered: eq2.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: eq2.correct
-/
#guard_msgs in #logic_derive_claims eq2

/--
info: #logic_graph_decide Cleap.Bridge.G16Several.eq2: Cleap.Bridge.G16Several.eq2.eq2_member: the result is in the graph, with p₁ = 3 (from the first field), p₂ = 3 (from the second field)
-/
#guard_msgs in #logic_graph_decide eq2 [] (.pair (.ofNat 3) (.ofNat 3)) as eq2_member

/--
info: #logic_graph_decide Cleap.Bridge.G16Several.eq2: Cleap.Bridge.G16Several.eq2.eq2_excluded: the result is not in the graph: the condition `1 ≤ p₁` fails at p₁ = 0 (from the first field)
-/
#guard_msgs in #logic_graph_decide eq2 [] (.pair (.ofNat 0) (.ofNat 0)) as eq2_excluded

-- The programs of the surface tests (step P11), in their own module.

/--
info: P11Surface.gEq.sourceA: the answers of `Cleap.Bridge.P11Surface.gEq` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 = p.2) &> (atom!(1 ≤ p.1) &> p)
-/
#guard_msgs in #logic_pair_source P11Surface.gEq

/--
info: #logic_graph Cleap.Bridge.P11Surface.gEq: no public input; private bindings: free p
observation: the result, of type N × N
P11Surface.gEq.graph: the graph, the results the query admits
P11Surface.gEq.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ = p₂ ∧ 1 ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph P11Surface.gEq

/--
info: P11Surface.gEq8.sourceA: the answers of `Cleap.Bridge.P11Surface.gEq8` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 = p.2) &> (atom!(1 ≤ p.1) &> (atom!(p.2 ≤ 0) &> p))
-/
#guard_msgs in #logic_pair_source P11Surface.gEq8

/--
info: #logic_graph Cleap.Bridge.P11Surface.gEq8: no public input; private bindings: free p
observation: the result, of type N × N
P11Surface.gEq8.graph: the graph, the results the query admits
P11Surface.gEq8.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ = p₂ ∧ 1 ≤ p₁ ∧ p₂ ≤ 0 ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph P11Surface.gEq8

/--
info: #logic_graph_sound Cleap.Bridge.P11Surface.gEq8:
  P11Surface.gEq8.soundAt: every result the search represents is in the graph; it holds at every schedule
  P11Surface.gEq8.soundAtRead: the same, read through P11Surface.gEq8.graph_iff
  the closed soundness is `Cleap.Bridge.P11Surface.gEq8.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound P11Surface.gEq8

/--
info: #logic_graph_covers Cleap.Bridge.P11Surface.gEq8 at `Cleap.Bridge.defaultSchedule`:
  P11Surface.gEq8.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  P11Surface.gEq8.coversAtRead: the same, read through P11Surface.gEq8.graph_iff
  the closed coverage is `Cleap.Bridge.P11Surface.gEq8.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers P11Surface.gEq8

/--
info: #logic_derive_claims Cleap.Bridge.P11Surface.gEq8 (from its source theorem P11Surface.gEq8.sourceA):
  certified: P11Surface.gEq8.certified
  sound: P11Surface.gEq8.sound
  covered: P11Surface.gEq8.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: P11Surface.gEq8.correct
-/
#guard_msgs in #logic_derive_claims P11Surface.gEq8

/-- **Three conditions that no pair meets**: the graph is empty. -/
theorem gEq8_none (v : Val (.pair .nat .nat)) : ¬ Graph.selGraph P11Surface.gEq8.sel P11Surface.gEq8.body () v := by
  rw [P11Surface.gEq8.graph_iff]
  rintro ⟨p₁, p₂, h, h₁, h₂, -⟩
  omega

/-! ## T4: two equal atoms, atoms on two pairs, an atom over constants first and last -/

@[logic] def twin : N × N :=
  let p : N × N := free; atom!(1 ≤ p.1) &> atom!(1 ≤ p.1) &> p

@[logic] def pairs2 : N × N :=
  let p : N × N := free; let q : N × N := free; atom!(1 ≤ p.1) &> atom!(q.2 ≤ 2) &> (p.1, q.2)

@[logic] def constFirst : N × N :=
  let p : N × N := free; let c : N := N.zero; atom!(c ≤ 1) &> atom!(1 ≤ p.1) &> p

@[logic] def constLast : N × N :=
  let p : N × N := free; let c : N := N.zero; atom!(1 ≤ p.1) &> atom!(1 ≤ c) &> p

/--
info: Cleap.Bridge.G16Several.twin.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Several.twin.guard_shape; realisation: binding 1: free, the pair hole on [0]
guards: 2, each with its own identity, taken one at a time (step G16)
  1. on [1]: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
  2. on [2]: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source twin

/--
info: #logic_graph Cleap.Bridge.G16Several.twin: no public input; private bindings: free p
observation: the result, of type N × N
twin.graph: the graph, the results the query admits
twin.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 1 ≤ p₁ ∧ 1 ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph twin

/-- Two equal atoms are two guards and one condition. -/
theorem twin_iff (v : Val (.pair .nat .nat)) :
    Graph.selGraph twin.sel twin.body () v ↔ ∃ p₁ p₂, 1 ≤ p₁ ∧ v = .pair (.ofNat p₁) (.ofNat p₂) := by
  rw [twin.graph_iff]
  exact ⟨fun ⟨a, b, h, _, e⟩ => ⟨a, b, h, e⟩, fun ⟨a, b, h, e⟩ => ⟨a, b, h, h, e⟩⟩

/--
info: pairs2.sourceA: the answers of `Cleap.Bridge.G16Several.pairs2` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let q := free; atom!(1 ≤ p.1) &> (atom!(q.2 ≤ 2) &> (p.1, q.2))
-/
#guard_msgs in #logic_pair_source pairs2

/--
info: #logic_graph Cleap.Bridge.G16Several.pairs2: no public input; private bindings: free p, q
observation: the result, of type N × N
pairs2.graph: the graph, the results the query admits
pairs2.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ q₁ q₂, 1 ≤ p₁ ∧ q₂ ≤ 2 ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat q₂) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, the pair q as q₁, q₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph pairs2

/--
info: #logic_graph_sound Cleap.Bridge.G16Several.pairs2:
  pairs2.soundAt: every result the search represents is in the graph; it holds at every schedule
  pairs2.soundAtRead: the same, read through pairs2.graph_iff
  the closed soundness is `Cleap.Bridge.G16Several.pairs2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound pairs2

/--
info: #logic_graph_covers Cleap.Bridge.G16Several.pairs2 at `Cleap.Bridge.defaultSchedule`:
  pairs2.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pairs2.coversAtRead: the same, read through pairs2.graph_iff
  the closed coverage is `Cleap.Bridge.G16Several.pairs2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers pairs2

/--
info: #logic_derive_claims Cleap.Bridge.G16Several.pairs2 (from its source theorem pairs2.sourceA):
  certified: pairs2.certified
  sound: pairs2.sound
  covered: pairs2.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: pairs2.correct
-/
#guard_msgs in #logic_derive_claims pairs2

/--
info: constFirst.sourceA: the answers of `Cleap.Bridge.G16Several.constFirst` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let c := 0; atom!(c ≤ 1) &> (atom!(1 ≤ p.1) &> p)
-/
#guard_msgs in #logic_pair_source constFirst

/--
info: #logic_graph Cleap.Bridge.G16Several.constFirst: no public input; private bindings: free p; deterministic c
observation: the result, of type N × N
constFirst.graph: the graph, the results the query admits
constFirst.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 0 ≤ 1 ∧ 1 ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph constFirst

/--
info: constLast.sourceA: the answers of `Cleap.Bridge.G16Several.constLast` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let c := 0; atom!(1 ≤ p.1) &> (atom!(1 ≤ c) &> p)
-/
#guard_msgs in #logic_pair_source constLast

/--
info: #logic_graph Cleap.Bridge.G16Several.constLast: no public input; private bindings: free p; deterministic c
observation: the result, of type N × N
constLast.graph: the graph, the results the query admits
constLast.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 1 ≤ p₁ ∧ 1 ≤ 0 ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph constLast

/-- A false atom over constants leaves no result, also behind a guard that can hold (E5). -/
theorem constLast_none (v : Val (.pair .nat .nat)) : ¬ Graph.selGraph constLast.sel constLast.body () v := by
  rw [constLast.graph_iff]
  rintro ⟨_, _, _, h, _⟩
  omega

/-! ## T5: a constant beside a field, as a literal and as a binding, in both orders, with successors -/

@[logic] def litR : N × N := let p : N × N := free; atom!(p.1 ≤ 2) &> p

@[logic] def litL : N × N := let p : N × N := free; atom!(1 ≤ p.2) &> p

@[logic] def boundR : N × N :=
  let p : N × N := free; let c : N := N.succ N.zero; atom!(p.1 ≤ c) &> p

@[logic] def boundL : N × N :=
  let p : N × N := free; let c : N := N.succ N.zero; atom!(c ≤ p.2) &> p

@[logic] def succField : N × N :=
  let p : N × N := free; let z : N := N.succ p.1; atom!(z ≤ 2) &> p

@[logic] def succBoth : N × N :=
  let p : N × N := free
  match p with
  | (x, y) => let z : N := N.succ x; let c : N := N.succ (N.succ N.zero); atom!(c + z ≤ y) &> (z, y)

@[logic] def falseBeside : N × N :=
  let p : N × N := free; let c : N := N.zero; atom!(1 ≤ c) &> atom!(p.1 ≤ c) &> p

/--
info: litR.sourceA: the answers of `Cleap.Bridge.G16Several.litR` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ 2) &> p
-/
#guard_msgs in #logic_pair_source litR

/--
info: #logic_graph Cleap.Bridge.G16Several.litR: no public input; private bindings: free p
observation: the result, of type N × N
litR.graph: the graph, the results the query admits
litR.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ 2 ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph litR

/--
info: litL.sourceA: the answers of `Cleap.Bridge.G16Several.litL` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(1 ≤ p.2) &> p
-/
#guard_msgs in #logic_pair_source litL

/--
info: #logic_graph Cleap.Bridge.G16Several.litL: no public input; private bindings: free p
observation: the result, of type N × N
litL.graph: the graph, the results the query admits
litL.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 1 ≤ p₂ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph litL

/--
info: Cleap.Bridge.G16Several.boundR.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Several.boundR.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: the numeral 1, no unknown (`Real.det`; step G14.1)
guard: an atom over the numbers [field 0, the numeral 1], fields of the pair on [0] (atom_reader_nums, num_field; keeps the realisation; step G16)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source boundR

/--
info: #logic_graph Cleap.Bridge.G16Several.boundR: no public input; private bindings: free p; deterministic c
observation: the result, of type N × N
boundR.graph: the graph, the results the query admits
boundR.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ 1 ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph boundR

/--
info: #logic_graph_sound Cleap.Bridge.G16Several.boundR:
  boundR.soundAt: every result the search represents is in the graph; it holds at every schedule
  boundR.soundAtRead: the same, read through boundR.graph_iff
  the closed soundness is `Cleap.Bridge.G16Several.boundR.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound boundR

/--
info: #logic_graph_covers Cleap.Bridge.G16Several.boundR at `Cleap.Bridge.defaultSchedule`:
  boundR.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  boundR.coversAtRead: the same, read through boundR.graph_iff
  the closed coverage is `Cleap.Bridge.G16Several.boundR.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers boundR

/--
info: #logic_derive_claims Cleap.Bridge.G16Several.boundR (from its source theorem boundR.sourceA):
  certified: boundR.certified
  sound: boundR.sound
  covered: boundR.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: boundR.correct
-/
#guard_msgs in #logic_derive_claims boundR

/--
info: boundL.sourceA: the answers of `Cleap.Bridge.G16Several.boundL` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let c := 1; atom!(c ≤ p.2) &> p
-/
#guard_msgs in #logic_pair_source boundL

/--
info: #logic_graph Cleap.Bridge.G16Several.boundL: no public input; private bindings: free p; deterministic c
observation: the result, of type N × N
boundL.graph: the graph, the results the query admits
boundL.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 1 ≤ p₂ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph boundL

-- A successor of a field opens the pair before the guard posts: a choice that is there at every fuel.

/--
info: Cleap.Bridge.G16Several.succField.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Several.succField.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: deterministic, succ of field 0 of the pair 1 (one shared term, `Real.det` with `DetT.proj`; step G16)
opened: the pairs on [[0]], each by a choice with one alternative, its constructor; the program is the same at every fuel (step G16)
guard: an atom over the numbers [field 0 and 1], fields of the pair on [0] (atom_reader_nums, num_field; keeps the realisation; step G16)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source succField

/--
info: succField.guard_shape : ∀ (n : Nat),
  succField.L n KicsLean.Supply.root =
    G16Guards.below
      [G16Guards.Layer.forced [0],
        G16Guards.Layer.guard (KicsLean.ID.prog [1])
          { terms := [(KicsLean.ID.arg 0 (KicsLean.ID.prog [0]), Int.ofNat 1)], const := Int.negSucc 0,
            rel := KicsLean.LinRel.le }]
      (Prod.L.hole (KicsLean.ID.prog [0]))
-/
#guard_msgs in #check @succField.guard_shape

/--
info: #logic_graph Cleap.Bridge.G16Several.succField: no public input; private bindings: free p; deterministic z
observation: the result, of type N × N
succField.graph: the graph, the results the query admits
succField.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ + 1 ≤ 2 ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph succField

/--
info: #logic_graph_sound Cleap.Bridge.G16Several.succField:
  succField.soundAt: every result the search represents is in the graph; it holds at every schedule
  succField.soundAtRead: the same, read through succField.graph_iff
  the closed soundness is `Cleap.Bridge.G16Several.succField.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound succField

/--
info: #logic_graph_covers Cleap.Bridge.G16Several.succField at `Cleap.Bridge.defaultSchedule`:
  succField.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  succField.coversAtRead: the same, read through succField.graph_iff
  the closed coverage is `Cleap.Bridge.G16Several.succField.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers succField

/--
info: #logic_derive_claims Cleap.Bridge.G16Several.succField (from its source theorem succField.sourceA):
  certified: succField.certified
  sound: succField.sound
  covered: succField.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: succField.correct
-/
#guard_msgs in #logic_derive_claims succField

/--
info: succBoth.sourceA: the answers of `Cleap.Bridge.G16Several.succBoth` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (x, y) => let z := x + 1; let c := 2; atom!(c + z ≤ y) &> (z, y)
-/
#guard_msgs in #logic_pair_source succBoth

/--
info: #logic_graph Cleap.Bridge.G16Several.succBoth: no public input; private bindings: free p
observation: the result, of type N × N
succBoth.graph: the graph, the results the query admits
succBoth.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 2 + (p₁ + 1) ≤ p₂ ∧ v = Val.pair (Val.ofNat (p₁ + 1)) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph succBoth

/--
info: falseBeside.sourceA: the answers of `Cleap.Bridge.G16Several.falseBeside` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let c := 0; atom!(1 ≤ c) &> (atom!(p.1 ≤ c) &> p)
-/
#guard_msgs in #logic_pair_source falseBeside

/--
info: #logic_graph Cleap.Bridge.G16Several.falseBeside: no public input; private bindings: free p; deterministic c
observation: the result, of type N × N
falseBeside.graph: the graph, the results the query admits
falseBeside.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 1 ≤ 0 ∧ p₁ ≤ 0 ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph falseBeside

theorem falseBeside_none (v : Val (.pair .nat .nat)) : ¬ Graph.selGraph falseBeside.sel falseBeside.body () v := by
  rw [falseBeside.graph_iff]
  rintro ⟨_, _, h, _⟩
  omega

/-! ## T6: a second name, and an inner binder that has the outer one's name -/

@[logic] def alias : N × N :=
  let p : N × N := free; let q := p; atom!(p.1 ≤ q.2) &> p

@[logic] def aliasBehind : N × N :=
  let p : N × N := free; atom!(p.1 ≤ p.2) &> (let q := p; atom!(1 ≤ q.1) &> q)

/-- The inner `p` names the outer `q`: resolved by identity, the second atom is on `q`'s root. -/
@[logic] def shadow : N × N :=
  let p : N × N := free
  let q : N × N := free
  atom!(p.1 ≤ 1) &> (let p := q; atom!(p.1 ≤ 2) &> p)

/--
info: Cleap.Bridge.G16Several.alias.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Several.alias.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: another name of the pair 1 (its one root; step G15.1)
guard: an atom over the numbers [field 0, field 1], fields of the pair on [0] (atom_reader_nums, num_field; keeps the realisation; step G16)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source alias

/--
info: #logic_graph Cleap.Bridge.G16Several.alias: no public input; private bindings: free p; deterministic q
observation: the result, of type N × N
alias.graph: the graph, the results the query admits
alias.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph alias

/--
info: #logic_graph_sound Cleap.Bridge.G16Several.alias:
  alias.soundAt: every result the search represents is in the graph; it holds at every schedule
  alias.soundAtRead: the same, read through alias.graph_iff
  the closed soundness is `Cleap.Bridge.G16Several.alias.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound alias

/--
info: #logic_graph_covers Cleap.Bridge.G16Several.alias at `Cleap.Bridge.defaultSchedule`:
  alias.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  alias.coversAtRead: the same, read through alias.graph_iff
  the closed coverage is `Cleap.Bridge.G16Several.alias.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers alias

/--
info: #logic_derive_claims Cleap.Bridge.G16Several.alias (from its source theorem alias.sourceA):
  certified: alias.certified
  sound: alias.sound
  covered: alias.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: alias.correct
-/
#guard_msgs in #logic_derive_claims alias

/--
info: aliasBehind.sourceA: the answers of `Cleap.Bridge.G16Several.aliasBehind` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ p.2) &> (let q := p; atom!(1 ≤ q.1) &> q)
-/
#guard_msgs in #logic_pair_source aliasBehind

/--
info: #logic_graph Cleap.Bridge.G16Several.aliasBehind: no public input; private bindings: free p
observation: the result, of type N × N
aliasBehind.graph: the graph, the results the query admits
aliasBehind.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ 1 ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph aliasBehind

/--
info: Cleap.Bridge.G16Several.shadow.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G16Several.shadow.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the pair hole on [1]
guards: 2, each with its own identity, taken one at a time (step G16)
  1. on [2]: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
  2. on [3]: an atom on field 0 of the pair on [1] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
set_option cleap.messages.long true in
#logic_pair_source shadow

/--
info: #logic_graph Cleap.Bridge.G16Several.shadow: no public input; private bindings: free p, q
observation: the result, of type N × N
shadow.graph: the graph, the results the query admits
shadow.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ q₁ q₂, p₁ ≤ 1 ∧ q₁ ≤ 2 ∧ v = Val.pair (Val.ofNat q₁) (Val.ofNat q₂) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, the pair q as q₁, q₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph shadow

/-- The result is the pair of the second atom. -/
theorem shadow_iff (v : Val (.pair .nat .nat)) :
    Graph.selGraph shadow.sel shadow.body () v ↔ ∃ q₁ q₂, q₁ ≤ 2 ∧ v = .pair (.ofNat q₁) (.ofNat q₂) := by
  rw [shadow.graph_iff]
  exact ⟨fun ⟨_, _, a, b, _, h, e⟩ => ⟨a, b, h, e⟩, fun ⟨a, b, h, e⟩ => ⟨0, 0, a, b, Nat.zero_le 1, h, e⟩⟩

/-! ## T8: a public number in the second guard only -/

@[logic] def pub : N × N :=
  let x : N := free; let p : N × N := free; atom!(p.1 ≤ p.2) &> atom!(x ≤ p.1) &> p

/--
info: pub.sourceA: the answers of `Cleap.Bridge.G16Several.pub` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let p := free; atom!(p.1 ≤ p.2) &> (atom!(x ≤ p.1) &> p)
-/
#guard_msgs in #logic_pair_source pub

/--
info: #logic_graph Cleap.Bridge.G16Several.pub: public input x : N; private bindings: free p
observation: the result, of type N × N
pub.graph: the graph, relating each public input to the results it admits
pub.graph_iff: at the input x, the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ x ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph pub public x

/--
info: #logic_graph_sound Cleap.Bridge.G16Several.pub:
  pub.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  pub.soundAtRead: the same, read through pub.graph_iff
  the closed soundness is `Cleap.Bridge.G16Several.pub.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_sound pub

/--
info: #logic_graph_covers Cleap.Bridge.G16Several.pub at `Cleap.Bridge.defaultSchedule`:
  pub.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pub.coversAtRead: the same, read through pub.graph_iff
  the closed coverage is `Cleap.Bridge.G16Several.pub.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in #logic_graph_covers pub

/--
info: #logic_derive_claims Cleap.Bridge.G16Several.pub (from its source theorem pub.sourceA):
  certified: pub.certified
  sound: pub.sound
  covered: pub.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: pub.correct
-/
#guard_msgs in #logic_derive_claims pub

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.G16Several.eq2.guard_shape' does not depend on any axioms
-/
#guard_msgs in #print axioms eq2.guard_shape
/--
info: 'Cleap.Bridge.G16Several.eq2.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms eq2.graph_iff
/--
info: 'Cleap.Bridge.G16Several.eq2.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms eq2.correct
/--
info: 'Cleap.Bridge.G16Several.succField.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms succField.correct
/--
info: 'Cleap.Bridge.G16Several.gEq8_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms gEq8_none

end Cleap.Bridge.G16Several
