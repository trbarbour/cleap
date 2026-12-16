import Cleap.Meta.Capability
import Cleap.Tests.Evidence
import Cleap.Tests.Combinations
import Cleap.Tests.SumTo
import Cleap.Tests.Milestone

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
  good: unsupported: goodness is not generated yet (doc/TASK-E1.md, E1.3)
  exact: unsupported: needs `iterates` and `good`
  source: unsupported: no paired source theorem (step S2's bridge)
  rigid callees: none
  axioms of Cleap.Tests.Constraints.q.R: none; computational: none
-/
#guard_msgs in #logic_capabilities Constraints.q

/--
info: Cleap.Tests.SumTo.sumTo:
  iterates: unsupported: a definition with parameters has no `R` yet (doc/TASK-E1.md, E1.4)
  good: unsupported: goodness is not generated yet (doc/TASK-E1.md, E1.3)
  exact: unsupported: needs `iterates` and `good`
  source: unsupported: no paired source theorem (step S2's bridge)
  rigid callees: none
  axioms of Cleap.Tests.SumTo.sumTo.L: none; computational: none
-/
#guard_msgs in #logic_capabilities SumTo.sumTo

-- A rigid callee is listed, and its monotonicity no longer blocks `iterates` (E1.1, T2).
/--
info: Cleap.Tests.Combinations.c5:
  iterates: proved by Cleap.Tests.Combinations.c5.R (Refining.refines); axioms: propext + Quot.sound
  good: unsupported: goodness is not generated yet (doc/TASK-E1.md, E1.3)
  exact: unsupported: needs `iterates` and `good`
  source: unsupported: no paired source theorem (step S2's bridge)
  rigid callees: Cleap.Tests.Rigid.addR
  axioms of Cleap.Tests.Combinations.c5.R: propext + Quot.sound; computational: none
-/
#guard_msgs in #logic_capabilities Combinations.c5

-- `e2b` now gets its evidence under the default heartbeats (E1.2, T1).
/-- info: Cleap.Tests.Combinations.e2b: iterates proved, good unsupported, exact unsupported, source unsupported -/
#guard_msgs in #logic_outcomes Combinations.e2b

-- A resource outcome, kept deliberately (doc/ADOPTION.md, E1): the same body as `e2b` with a
-- heartbeat limit for its evidence alone that is far too small. Pinned by kind, since where the
-- limit stops varies.
set_option logic.evidence.maxHeartbeats 1 in
@[logic] def starved : N := let x : N := free
  (Boundaries.aliasH .zero x =:= Combinations.one) &> (Boundaries.forward Sharing.h .zero x =:= Combinations.two) &> x

/-- info: Cleap.Tests.Capability.starved: iterates resources, good unsupported, exact unsupported, source unsupported -/
#guard_msgs in #logic_outcomes starved

/-! ## T9: unsupported, deterministically -/

/--
info: Cleap.Tests.Shapes.mixed:
  iterates: unsupported: type `Cleap.Tests.Shapes.T.L` is not connected to the runtime
  good: unsupported: goodness is not generated yet (doc/TASK-E1.md, E1.3)
  exact: unsupported: needs `iterates` and `good`
  source: unsupported: no paired source theorem (step S2's bridge)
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
  rigid callees: none
  axioms of Cleap.Tests.OpenAnswer.positive.R: none; computational: none
-/
#guard_msgs in #logic_capabilities OpenAnswer.positive

/-- Exactness for `positive`, from the two capabilities and nothing else. -/
example (k budget : Nat)
    (hex : (KicsLean.Capability.Iterates.refining (P := OpenAnswer.positive.L)
      OpenAnswer.positive.R.refines |>.search k budget).flags.exhaustive = true) :=
  KicsLean.Capability.exact_of OpenAnswer.positive.R.refines positive_good k budget hex

-- A theorem about another query is rejected.
/--
error: logic: `Cleap.Tests.Capability.wrong` does not state the capability `good` of `Cleap.Tests.OpenAnswer.positive`; expected
  KicsLean.Capability.GoodAtEveryFuel OpenAnswer.positive.L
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

end Cleap.Tests.Capability
