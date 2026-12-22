import Cleap.Std.Prod
import Cleap.Meta.PairEnvEmit

/-!
# A first page: a constrained pair, its source theorem and its claims (steps V14.4, U1.5)

A query, three commands and the statements they give, importing only the library
(`Cleap.Meta.PairEnvEmit`): no reference proof, no comparison, no test namespace.

**The query.** `ordered` is a free pair `p` of numbers with `p.1 ≤ p.2`, returning `p`: its answers
are the ordered pairs. `#logic_print` shows the source term the specification is read from, with
the query's own names.

**`#logic_pair_source ordered`** proves that the program's answers are exactly the observations of
that source term, and registers the theorem as the query's `source`.

**`#logic_derive_claims ordered`** derives from it, and from the default schedule's facts, that the
search is certified, sound (each result is an observation), covered (each observation is reached)
and correct (both). The messages are short; `set_option cleap.messages.long true` gives every lemma.
-/

namespace Cleap.Bridge.FirstPage

open KicsLean Cleap.Bridge
open Cleap.Std (N)

/-- **The query**: an ordered pair of numbers. -/
@[logic] def ordered : N × N :=
  let p : N × N := free
  atom!(p.1 ≤ p.2) &> p

/--
info: ordered := let p := free; atom!(p.1 ≤ p.2) &> p
-/
#guard_msgs in #logic_print ordered

/--
info: ordered.sourceA: the answers of `Cleap.Bridge.FirstPage.ordered` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ p.2) &> p
-/
#guard_msgs in #logic_pair_source ordered

/--
info: #logic_derive_claims Cleap.Bridge.FirstPage.ordered (from its source theorem ordered.sourceA):
  certified: ordered.certified
  sound: ordered.sound
  covered: ordered.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: ordered.correct
-/
#guard_msgs in #logic_derive_claims ordered

/-! ## The statements a user reads -/

/-- The source theorem: answers and observations agree. -/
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

/-! **A minimal client** (step E10.5, T7 of doc/TASK-E10.md): every module of this page's environment
is a library module of the inventory, or the toolchain's. Since step E10 the page needs no alias
(`Cleap.Tests.N` was removed) and no test namespace. -/

/-- info: [] -/
#guard_msgs in
#eval show Lean.CoreM _ from do
  let env ← Lean.getEnv
  let lib := Cleap.Meta.Inventory.librarySetOf env
  return env.header.moduleNames.toList.filter fun m =>
    (m.getRoot == `Cleap || m.getRoot == `KicsLean || m.getRoot == `Audit) && !lib.contains m

end Cleap.Bridge.FirstPage
