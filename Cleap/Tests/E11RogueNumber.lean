import Cleap.Meta.Capability
import Cleap.Bridge.PairEnvKit
import Cleap.Std.Peano

/-!
# Cleap.Tests.E11RogueNumber: instances on the owned number lift outside its owner (step E11.1, T1; E11.2, T2)

doc/TASK-E11.md T1, T2, D4. A negative fixture (`Audit/Inventory.lean`, `fixtureModules`). Since step
E11.1 the lifted numbers `Cleap.Std.N.L` are an owned lift (`Cleap.Meta.liftOwners`, owner
`Cleap.Std.Peano`, bridge part `Cleap.Bridge.PeanoBridge`). This module exports two instances on `N.L`
from outside both:

* `rogueEmbed`, of the **runtime** class `KicsLean.Embed` (T1): refused by the owner scan;
* `rogueHoleN`, of the **bridge** class `HoleScalar`, a copy of the owner's bridge instance
  `Cleap.Bridge.PeanoBridge.instHoleScalarN` at the same priority (T2, D4): a competing instance. It
  imports the class's module, not the owner's bridge part, so a client can import the two in either
  order; `Cleap.Tests.E11ClientAB` and `Cleap.Tests.E11ClientBA` do, and the scan refuses both.

Kept out of the main environment, so the production scan doesn't meet it.
-/

namespace Cleap.Tests.E11RogueNumber

open KicsLean
open Cleap.Bridge.PairEnvKit
open Cleap.Std (N)
open KicsLean.Tests.Milestone (num)

/-- T1: a runtime-class instance on the owned number lift, from a module that is not the owner's. -/
instance rogueEmbed : KicsLean.Embed Empty Cleap.Std.N.L := ⟨Empty.elim⟩

/-- T2: a competing bridge-class instance on `N.L`, outside the owner's bridge part. -/
instance rogueHoleN : HoleScalar Cleap.Std.N.L N .nat where
  code := .nat
  hole := Cleap.Std.N.L.hole
  gr u := num (Cleap.Std.N.L.toVal u)
  gr_matches _ := num_matchesTypeCode _
  sem_hole σ₁ σ₂ i h := by
    show Sem.map Cleap.Std.N.L.ofVal (Sem.ofOption (N.L.decode (σ₁ i))) =
      Sem.map Cleap.Std.N.L.ofVal (Sem.ofOption (N.L.decode (σ₂ i)))
    rw [h]
  inst_hole σ i u h := by
    show Sem.map Cleap.Std.N.L.ofVal (Sem.ofOption (N.L.decode (σ i))) = _
    rw [h, KicsLean.N.L.decode_num]
    show Sem.value (Cleap.Std.N.L.ofVal (Cleap.Std.N.L.toVal u)) = _
    rw [Cleap.Std.N.L.ofVal_toVal]
  top w := peN (Cleap.Bridge.PairComplete.totN w)
  le_top := le_encN
  gr_onto g h := by
    obtain ⟨k, rfl⟩ := num_onto g h
    exact ⟨Cleap.Std.N.L.ofVal k, by rw [Cleap.Std.N.L.toVal_ofVal]⟩
  decode_gr u := by
    show (KicsLean.N.L.decode (num (Cleap.Std.N.L.toVal u))).map Cleap.Std.N.L.ofVal = some u
    rw [KicsLean.N.L.decode_num, Option.map_some, Cleap.Std.N.L.ofVal_toVal]

/--
error: owner scan: 103 instances of library classes on owned lifts (101 runtime, 2 bridge), 2 outside their owner (J4 of doc/TASK-E5.md)
OUTSIDE THE OWNER: `Cleap.Tests.E11RogueNumber.rogueEmbed`, a global instance of the runtime class `KicsLean.Embed` for the owned lift `Cleap.Std.N.L`, from the module `Cleap.Tests.E11RogueNumber`
OUTSIDE THE OWNER: `Cleap.Tests.E11RogueNumber.rogueHoleN`, a global instance of the bridge class `Cleap.Bridge.PairEnvKit.HoleScalar` for the owned lift `Cleap.Std.N.L`, from the module `Cleap.Tests.E11RogueNumber`
-/
#guard_msgs in
#logic_owner_scan

end Cleap.Tests.E11RogueNumber
