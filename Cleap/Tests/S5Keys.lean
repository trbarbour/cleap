import Cleap
import Cleap.Tests.Derive
import Cleap.Tests.S5Evidence
import Cleap.Tests.EmptyLog
import Cleap.Bridge.PairUnifyGen
import Cleap.Bridge.LetFuelCall
open Cleap.Std (N)

/-!
# Pathwise key consistency, generated (step S5.2: C3, C4, V2)

doc/TASK-S5.md S5.2, with Fable's ruling (REPORT-S5). The derivation's key premise
`KeyCons σ t` is generated at every fuel (`q.keyCons`, `Cleap/Meta/Keys.lean`), from key
consistency in a frame and a region (`KicsLean.KeyS`, `KicsLean/KeyShape.lean`).

* **C3**: `t6`, `e12`, `call5` and `predQ` get `keyCons` at every fuel and every valuation. The
  run theorems of `t6` and `e12` use it (`Cleap/Bridge/T6Run.lean`, `Cleap/Tests/EmptyLog.lean`,
  `Cleap/Bridge/ClaimsTests.lean`); `t6_keysOK` and `e12_keysOK` stay as sufficient checks, unused.
* **C4**: `c4` lifts a choice out of an atom's operand: its two alternatives post two payloads
  under one key, so `KeysOK` over all guards is false (`c4_not_keysOK`), and the pathwise theorem
  holds (`c4.keyCons`): on a path only one alternative is taken.
* **C5**: `DemandBound` by transport is emitted for every connected type (`T.L.instDemandBound`),
  over the number reference's and the new Boolean reference's instance; `bq` (Boolean-valued)
  gets `keyCons` through it.
* **V2**: the generated rule on the hand terms of S4: K8 (a reused key, same payload) has a proof
  (`k8_keyCons'`, by `keycons`); K9 (the clash) has none, and the tactic names the key and the
  two payloads.
-/

namespace Cleap.Tests.S5Keys

open KicsLean

/-! ## C3: generated at every fuel -/

/-- info: Cleap.Bridge.PairUnifyGen.t6: keys: Cleap.Bridge.PairUnifyGen.t6.L.keys; key consistency: Cleap.Bridge.PairUnifyGen.t6.keyCons -/
#guard_msgs in #logic_keys Cleap.Bridge.PairUnifyGen.t6

/-- info: Cleap.Tests.EmptyLog.e12: keys: Cleap.Tests.EmptyLog.e12.L.keys; key consistency: Cleap.Tests.EmptyLog.e12.keyCons -/
#guard_msgs in #logic_keys Cleap.Tests.EmptyLog.e12

/-- info: Cleap.Bridge.LetFuelCall.call5: keys: Cleap.Bridge.LetFuelCall.call5.L.keys; key consistency: Cleap.Bridge.LetFuelCall.call5.keyCons -/
#guard_msgs in #logic_keys Cleap.Bridge.LetFuelCall.call5

/-- info: Cleap.Tests.S5Evidence.predQ: keys: Cleap.Tests.S5Evidence.predQ.L.keys; key consistency: Cleap.Tests.S5Evidence.predQ.keyCons -/
#guard_msgs in #logic_keys Cleap.Tests.S5Evidence.predQ

-- The match site's unit (structural induction on the scrutinee in the frame).
/-- info: Cleap.Tests.S5Evidence.predQ.M1: keys: Cleap.Tests.S5Evidence.predQ.M1.L.keys -/
#guard_msgs in #logic_keys Cleap.Tests.S5Evidence.predQ.M1

-- `call5`'s callee: the recursion `add` (no supply: the region is quantified).
/-- info: Cleap.Tests.Constraints.add: keys: Cleap.Tests.Constraints.add.L.keys -/
#guard_msgs in #logic_keys Cleap.Tests.Constraints.add

/-- The statement, at every fuel and valuation. -/
example : ∀ (n : Nat) (σ : Valuation),
    KeyCons (β := Cleap.Std.N) σ (Cleap.Bridge.LetFuelCall.call5.L n Supply.root) :=
  Cleap.Bridge.LetFuelCall.call5.keyCons

/-! ## C5: `DemandBound` emitted, for numbers and Booleans -/

example : DemandBound Cleap.Std.N.L (β := Cleap.Std.N) := inferInstance
example : DemandBound _root_.Bool.L (β := Bool) := inferInstance
example : DemandBound KicsLean.Bool.L (β := Bool) := inferInstance

/-- A Boolean query with an atom: its key premise is generated through the Boolean instance. -/
@[logic] def bq : Bool := let x : Cleap.Std.N := free; atom!(x ≤ 1) &> true

/-- info: bq: keys: bq.L.keys; key consistency: bq.keyCons -/
#guard_msgs in #logic_keys bq

/-! ## C4: `KeysOK` false, the pathwise theorem true -/

/-- info: Cleap.Tests.S5Evidence.c4: keys: Cleap.Tests.S5Evidence.c4.L.keys; key consistency: Cleap.Tests.S5Evidence.c4.keyCons -/
#guard_msgs in #logic_keys Cleap.Tests.S5Evidence.c4

theorem c4_pathwise : KeysOK (N.L.guards (Cleap.Tests.S5Evidence.c4.L 0 Supply.root).toRef) = false ∧
    ∀ n σ, KeyCons (β := Cleap.Std.N) σ (Cleap.Tests.S5Evidence.c4.L n Supply.root) :=
  ⟨Cleap.Tests.S5Evidence.c4_not_keysOK, Cleap.Tests.S5Evidence.c4.keyCons⟩

/-! ## V2: the rule on K8 and K9 -/

open Cleap.Tests.Derive (k8 k9)

/-- **K8**: the first guard is fresh (its payload joins the frame), the second reuses the key
with the frame's payload. -/
theorem k8_keyCons' (σ : Valuation) : KeyCons (β := Nat) σ k8 := by
  keycons [k8]

-- **K9**: no proof by the rule, and the tactic says which key and which payloads.
/--
error: keycons: key Branch.g1 is posted twice on one path with payloads
  { terms := [], const := 0, rel := LinRel.le }
and
  { terms := [], const := -1, rel := LinRel.le }
not shown equal
-/
#guard_msgs in
example (σ : Valuation) : KeyCons (β := Nat) σ k9 := by
  keycons [k9]

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.PairUnifyGen.t6.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairUnifyGen.t6.keyCons

/-- info: 'Cleap.Bridge.LetFuelCall.call5.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.LetFuelCall.call5.keyCons

/-- info: 'Cleap.Tests.S5Keys.c4_pathwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c4_pathwise

/-- info: 'Cleap.Tests.S5Keys.k8_keyCons'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k8_keyCons'

end Cleap.Tests.S5Keys
