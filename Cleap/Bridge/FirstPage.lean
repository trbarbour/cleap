import Cleap.Meta.PairEnvEmit

/-!
# A first page: a constrained pair, its source theorem and its claims (step V14.4)

doc/TASK-V14.md R6. A query, the two commands, and the statements they give, in one module that
imports only the library (`Cleap.Meta.PairEnvEmit`): no reference proof, no comparison.

**The query.** `ordered` is a free pair `p` of numbers under the constraint `p.1 ≤ p.2`, returning
`p`. Its answers are the ordered pairs.

**`#logic_pair_source ordered`** generates `ordered.sourceA`: the program's answers (under the
joint meaning, where a pair is one unknown) are exactly the observations of the source term
`source% ordered`, read with the faithful encoding. It registers the theorem as the query's
`source`.

**`#logic_derive_claims ordered`** derives, from that theorem and the default schedule's facts,
that the search is certified, that every candidate it returns is an observation (`sound`), that
every observation is reached (`covered`), and the two together (`correct`).
-/

namespace Cleap.Bridge.FirstPage

open KicsLean Cleap.Bridge
open Cleap.Tests (N)

/-- **The query**: an ordered pair of numbers. -/
@[logic] def ordered : N × N :=
  let p : N × N := free
  atom!(p.1 ≤ p.2) &> p

/--
info: Cleap.Bridge.FirstPage.ordered.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.FirstPage.ordered.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAs, GCAs; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source ordered

/--
info: #logic_derive_claims Cleap.Bridge.FirstPage.ordered at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.FirstPage.ordered.sourceA` (`SourceLevelA`)
  Cleap.Bridge.FirstPage.ordered.certified: added, registered as `certified`
  Cleap.Bridge.FirstPage.ordered.sound: added, registered as `sound`
  Cleap.Bridge.FirstPage.ordered.covered: added, registered as `covered`
  Cleap.Bridge.FirstPage.ordered.covered: at `Cleap.Bridge.defaultSchedule` (closer: Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.FirstPage.ordered.correct: added
-/
#guard_msgs in #logic_derive_claims ordered

/-! ## The statements a user reads -/

/-- The source term the specification is read from: `let p := free; guard (p.1 ≤ p.2) p`. -/
example : source% ordered =
    .let_ .free
      (.guard (.let_ (.fst (.var .here)) (.let_ (.snd (.var (.there .here)))
          (.atom .le [(1, .there .here), (-1, .here)] 0)))
        (.var .here)) := rfl

/-- The generated source theorem: answers and observations agree. -/
example : SourceLevelA ordered.ctx (source% ordered) Faithful.enc ordered.L := ordered.sourceA

/-- The search is certified. -/
example : Certified ordered.ctx ordered.L := ordered.certified

/-- Soundness: every candidate's represented value is an observation. -/
example : SourceSound ordered.ctx (source% ordered) scalarView ordered.L := ordered.sound

/-- Coverage at the default schedule: every observation is reached. -/
example : Covered ordered.ctx defaultSchedule (source% ordered) scalarView ordered.L :=
  ordered.covered

/-- Correctness at the default schedule: soundness and coverage. -/
example : Correct ordered.ctx defaultSchedule (source% ordered) scalarView ordered.L :=
  ordered.correct

/--
info: 'Cleap.Bridge.FirstPage.ordered.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ordered.correct

end Cleap.Bridge.FirstPage
