import Cleap.Meta.Capability
import Cleap.Tests.Evidence
import Cleap.Tests.Combinations
import Cleap.Tests.SumTo
import Cleap.Tests.Milestone
open Cleap.Std (N)

/-!
# Cleap.Tests.Capability: what is proved about a query (step E1, E1.0; T0, T9)

doc/TASK-E1.md. `#logic_capabilities q` lists one row per capability with its outcome (K3), the
rigid callees and the axioms; `#logic_outcomes q` gives only the outcome kinds, for pins where
the text can vary. A hand-written proof is registered with `@[logic_capability q cap]`, which
rejects a theorem that does not state exactly the capability (K2).
-/

namespace Cleap.Tests.Capability

open Cleap.Tests

/-! ## T0: the inventory of named queries -/

/--
info: Cleap.Tests.Constraints.q:
  iterates: proved by Cleap.Tests.Constraints.q.R (Refining.refines); axioms: none
  good: proved by Cleap.Tests.Constraints.q.good (generated); axioms: propext + Quot.sound
  exact: proved by KicsLean.Capability.exact_of (iterates, good); axioms: propext + Quot.sound
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: binding
  rigid callees: none
  axioms of Cleap.Tests.Constraints.q.R: none; computational: none
-/
#guard_msgs in #logic_capabilities Constraints.q

/--
info: Cleap.Tests.SumTo.sumTo:
  iterates: proved by Cleap.Tests.SumTo.sumTo.R (Refining.refines, for every argument); axioms: none
  good: proved by Cleap.Tests.SumTo.sumTo.R.good (generated, for every argument); axioms: propext + Quot.sound
  exact: proved by KicsLean.Capability.exact_of (iterates, good), for every argument; axioms: propext + Quot.sound
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: binding
  rigid callees: none
  axioms of Cleap.Tests.SumTo.sumTo.R: none; computational: none
-/
#guard_msgs in #logic_capabilities SumTo.sumTo

/-- Exactness for `sumTo k`, for every target `k`, from the generated bundle and its goodness
(E1.4, T4). -/
example (k : N) (rounds budget : Nat)
    (hex : ((SumTo.sumTo.R k).search rounds budget).flags.exhaustive = true) :=
  KicsLean.Capability.exact_of (SumTo.sumTo.R k).refines (SumTo.sumTo.R.good k) (fun t => (N.L.good_untyped t).1) rounds budget hex

-- A declaration that merely has the name `f.R` of a definition with parameters is no
-- evidence: the generated bundle is then not emitted, and the impostor is reported.
def twice.R (_k : N) : Nat := 0

@[logic] def twice (k : N) : N :=
  let x : N := free
  (x =:= k) &> x

/-- info: Cleap.Tests.Capability.twice: iterates internal error, good unsupported, exact unsupported, source unsupported -/
#guard_msgs in #logic_outcomes twice

-- A bundle over a narrower domain than the definition's own parameters proves nothing about
-- it (Codex on PR 50): here the evidence is starved, so no bundle is generated, and a hand
-- bundle over `Empty` (with an eliminating `Embed`) is not accepted.
-- Local since step E11.1 (doc/TASK-E11.md D3): an instance on the owned lift `N.L` from a test.
local instance : KicsLean.Embed Empty N.L := ⟨Empty.elim⟩

set_option logic.evidence.maxHeartbeats 1 in
@[logic] def narrowed (k : N) : N := let x : N := free
  (Boundaries.aliasH .zero x =:= k) &> (Boundaries.forward Sharing.h .zero x =:= Combinations.two) &> x

def narrowed.R (k : Empty) : KicsLean.Refining N.L :=
  ⟨fun n s => narrowed.L n s (KicsLean.embed k), fun _ _ => k.elim⟩

theorem narrowed.R.good : ∀ k : Empty, KicsLean.Capability.GoodAtEveryFuel (narrowed.R k).run :=
  fun k => k.elim

/-- info: Cleap.Tests.Capability.narrowed: iterates internal error, good unsupported, exact unsupported, source unsupported -/
#guard_msgs in #logic_outcomes narrowed

-- When the lifted function's own goodness fails, its reason is shown for the bundle too (Codex
-- on PR 50); a name already taken fails with a message rather than a panic of `addDecl`.
def lowReason.L.good : Nat := 0

@[logic] def lowReason (k : N) : N :=
  let x : N := free
  (x =:= k) &> x

/--
info: Cleap.Tests.Capability.lowReason:
  iterates: proved by Cleap.Tests.Capability.lowReason.R (Refining.refines, for every argument); axioms: none
  good: unsupported: `Cleap.Tests.Capability.lowReason.L.good` has already been declared
  exact: unsupported: needs `iterates` and `good`
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: binding
  rigid callees: none
  axioms of Cleap.Tests.Capability.lowReason.R: none; computational: none
-/
#guard_msgs in #logic_capabilities lowReason

-- When the bundle's goodness fails, its reason is kept (Codex on PR 50).
def withReason.R.good : Nat := 0

@[logic] def withReason (k : N) : N :=
  let x : N := free
  (x =:= k) &> x

/--
info: Cleap.Tests.Capability.withReason:
  iterates: proved by Cleap.Tests.Capability.withReason.R (Refining.refines, for every argument); axioms: none
  good: internal error: the bundle did not elaborate: `Cleap.Tests.Capability.withReason.R.good` has already been declared
  exact: unsupported: needs `iterates` and `good`
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: binding
  rigid callees: none
  axioms of Cleap.Tests.Capability.withReason.R: none; computational: none
-/
#guard_msgs in #logic_capabilities withReason

-- A rigid callee is listed, and its monotonicity no longer blocks `iterates` (E1.1, T2).
/--
info: Cleap.Tests.Combinations.c5:
  iterates: proved by Cleap.Tests.Combinations.c5.R (Refining.refines); axioms: propext + Quot.sound
  good: proved by Cleap.Tests.Combinations.c5.good (generated); axioms: propext + Quot.sound
  exact: proved by KicsLean.Capability.exact_of (iterates, good); axioms: propext + Quot.sound
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: binding
  rigid callees: Cleap.Tests.Rigid.addR
  axioms of Cleap.Tests.Combinations.c5.R: propext + Quot.sound; computational: none
-/
#guard_msgs in #logic_capabilities Combinations.c5

-- `e2b` now gets its evidence under the default heartbeats (E1.2, T1).
/-- info: Cleap.Tests.Combinations.e2b: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes Combinations.e2b

-- A resource outcome, kept deliberately (doc/ADOPTION.md, E1): the same body as `e2b` with a
-- heartbeat limit for its evidence alone that is far too small. Pinned by kind, since where the
-- limit stops varies.
set_option logic.evidence.maxHeartbeats 1 in
@[logic] def starved : N := let x : N := free
  (Boundaries.aliasH .zero x =:= Combinations.one) &> (Boundaries.forward Sharing.h .zero x =:= Combinations.two) &> x

/-- info: Cleap.Tests.Capability.starved: iterates resources, good proved, exact unsupported, source unsupported -/
#guard_msgs in #logic_outcomes starved

/-! ## T9: unsupported, deterministically -/

/--
info: Cleap.Tests.Shapes.mixed:
  iterates: unsupported: type `Cleap.Tests.Shapes.T.L` is not connected to the runtime
  good: unsupported: goodness: scrutinee type `Cleap.Tests.Shapes.T.L` has no goodness lemmas
  exact: unsupported: needs `iterates` and `good`
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: binding
  rigid callees: none
  axioms of Cleap.Tests.Shapes.mixed.L: none; computational: none
-/
#guard_msgs in #logic_capabilities Shapes.mixed

/-! ## K2: registering a hand-written proof -/

/-- R1's hand-written goodness proof of `positive`, registered. -/
@[logic_capability OpenAnswer.positive good]
theorem positive_good : KicsLean.Capability.GoodAtEveryFuel OpenAnswer.positive.L :=
  OpenAnswer.positive_good

-- With `iterates` generated and `good` registered, `exact` is derived.
/-- info: Cleap.Tests.OpenAnswer.positive: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes OpenAnswer.positive

-- Each proved capability reports the axioms of its own proof, a registered one included.
/--
info: Cleap.Tests.OpenAnswer.positive:
  iterates: proved by Cleap.Tests.OpenAnswer.positive.R (Refining.refines); axioms: none
  good: proved by Cleap.Tests.Capability.positive_good (registered); axioms: propext + Quot.sound
  exact: proved by KicsLean.Capability.exact_of (iterates, good); axioms: propext + Quot.sound
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: binding
  rigid callees: none
  axioms of Cleap.Tests.OpenAnswer.positive.R: none; computational: none
-/
#guard_msgs in #logic_capabilities OpenAnswer.positive

/-- Exactness for `positive`, from the two capabilities and nothing else. -/
example (k budget : Nat)
    (hex : (KicsLean.Capability.Iterates.refining (P := OpenAnswer.positive.L)
      OpenAnswer.positive.R.refines |>.search k budget).flags.exhaustive = true) :=
  KicsLean.Capability.exact_of OpenAnswer.positive.R.refines positive_good (fun t => (N.L.good_untyped t).1) k budget hex

-- A theorem about another query is rejected.
/--
error: logic: `Cleap.Tests.Capability.wrong` does not state the capability `good` of `Cleap.Tests.OpenAnswer.positive`; expected
  KicsLean.Capability.GoodAtEveryFuel OpenAnswer.positive.L
differs in: `P`
`P`, in the theorem's type:
  OpenAnswer.cyclic.L
and rebuilt here:
  OpenAnswer.positive.L
-/
#guard_msgs in
@[logic_capability OpenAnswer.positive good]
theorem wrong : KicsLean.Capability.GoodAtEveryFuel OpenAnswer.cyclic.L :=
  OpenAnswer.cyclic_good

-- `exact` is derived and can't be registered.
/--
error: logic: `exact` is derived from `iterates` and `good`; register those
-/
#guard_msgs in
@[logic_capability OpenAnswer.cyclic exact]
theorem wrong2 : KicsLean.Capability.GoodAtEveryFuel OpenAnswer.cyclic.L :=
  OpenAnswer.cyclic_good

/-! ## Codex on PR 45 -/

-- A parameterless query at an unconnected type: no approximation order, so no lawful probe;
-- the inventory reports it instead of failing.
/-- info: Cleap.Tests.Evidence.someT: iterates unsupported, good unsupported, exact unsupported, source unsupported -/
#guard_msgs in #logic_outcomes Evidence.someT

-- A declaration that merely has the name of a bundle is not evidence.
@[logic] def noBundle : Shapes.T := free
def noBundle.R : Nat := 0

/-- info: Cleap.Tests.Capability.noBundle: iterates internal error, good unsupported, exact unsupported, source unsupported -/
#guard_msgs in #logic_outcomes noBundle

/-! ## T3: generated goodness (E1.3)

The generator proves `q.good : GoodAtEveryFuel q.L` for queries; the hand proofs of steps 3i and
R1 state the same proposition, so they agree with it by proof irrelevance. -/

example : (OpenAnswer.positive.good : KicsLean.Capability.GoodAtEveryFuel OpenAnswer.positive.L) =
    positive_good := rfl

example : (Milestone.sumTwo.good : KicsLean.Capability.GoodAtEveryFuel Milestone.sumTwo.L) =
    fun n => Milestone.sumTwo_good n := rfl

-- `Refining.search_exact` for `sumTwo`, from generated hypotheses only: `sumTwo.R` (E1.1–E1.2)
-- and `sumTwo.good` (E1.3).
example (k budget : Nat)
    (hex : (KicsLean.Capability.Iterates.refining (P := Milestone.sumTwo.L)
      Milestone.sumTwo.R.refines |>.search k budget).flags.exhaustive = true) :=
  KicsLean.Capability.exact_of Milestone.sumTwo.R.refines Milestone.sumTwo.good (fun t => (N.L.good_untyped t).1) k budget hex

/-- info: 'Cleap.Tests.Milestone.sumTwo.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Milestone.sumTwo.good

/-- info: Cleap.Tests.Milestone.sumTwo: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes Milestone.sumTwo

end Cleap.Tests.Capability
