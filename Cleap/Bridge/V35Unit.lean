import Cleap.Bridge.V30Tests
import Cleap.Bridge.V31Check

/-!
# Cleap.Bridge.V35Unit: the units that step V35 asks production's repaired reader about

doc/TASK-LEAN-AFTER-526.md, V35. Test module. The units are written by hand as the lifter writes `List.filter`
(`Cleap.Bridge.V26Tests.same`), under names of their own, and declared here with their evidence. The settings are made
in modules that import this one, so no setting changes a unit.

* `honest`, and `named`, which is it with its predicate's type under a name that Lean doesn't unfold as reducible;
* `renamed`, right as well, whose theorem is offered for `honest` as **the wrong theorem**;
* `twice`: its matcher runs its first arm twice, **the duplicated arm**;
* `quiet`: its level asks the predicate once more on the empty list, and throws the answer away. Its predicate's type
  is under a name too: some readers find out by `whnf` whether a variable is a function, and don't watch it otherwise.

* `choosing`: its matcher's level uses `choosesTwice` for a choice, an instance for lists that runs each alternative
  twice. It is step V33's first failure.

The kernel takes the honest evidence for each, since no value differs. None is lifted.
-/

namespace Cleap.Bridge.V35Unit

open Lean Meta Elab
open Cleap.Bridge.V24Decide (Subject decideUnit)
open Cleap.Bridge.V26Tests (same bound0 declare)
open Cleap.Bridge.V30Tests (Edit edited predicate)

/-- A predicate's type under a name, which is not reducible. -/
def Named (α : Type) : Type := KicsLean.Supply → α → _root_.Bool.L

/-- The text of the unit `same`, for the unit `n` of this module. -/
def under (n : String) (cmds : List String) : List String := cmds.map (·.replace "same." s!"Cleap.Bridge.V35Unit.{n}.")

/-- Another instance for lists: a choice runs its alternative twice, and has the same value. No module finds it by
itself. A test may make it an instance of its own. -/
@[reducible] def choosesTwice {α : Type} : KicsLean.NonDet (_root_.List.L α) where
  choice i ars alts := .choice i ars fun j => let _r := alts j; alts j
  fail := .fail
  hole := .hole
  guard := .guard
  cut := .cut

/-- The predicate's type under its name. -/
def spelled : List Edit := predicate "Cleap.Bridge.V35Unit.Named α"

run_meta declare (under "honest" (same bound0 1 2))
run_meta declare (under "named" (← edited [] spelled))
run_meta declare (under "renamed" (← edited [] [⟨2, ".guard g c x => KicsLean.NonDet.guard g c (same.G k lvl s p x)",
  ".guard v w y => KicsLean.NonDet.guard v w (same.G k lvl s p y)"⟩]))
run_meta declare (under "twice" (same bound0 1 2 "let _r := c (); c ()"))
run_meta declare (under "quiet" (← edited [] (spelled ++ [⟨2, "| .nil => .nil",
  "| .nil => let _r := fun h => p (Cleap.Supply.site 0 s) h; .nil"⟩])))

run_meta declare (under "choosing" ((same bound0 1 2).map
  (·.replace "KicsLean.NonDet.choice i ars fun j => same.M1.G"
    "@KicsLean.NonDet.choice _ Cleap.Bridge.V35Unit.choosesTwice i ars fun j => same.M1.G")))

/-- A unit of this module, as a lift of `List.filter`'s source. -/
def subject (n : Name) : Subject := let u := `Cleap.Bridge.V35Unit ++ n; ⟨u, ``List.filter, u ++ `M1.L⟩

run_meta do
  let .ok f ← decideUnit (subject `honest) | throwError "the honest unit isn't in the class"
  for n in [`honest, `named, `renamed, `twice, `quiet, `choosing] do (V23Class.prove (subject n) f).run'

/-- info: 'Cleap.Bridge.V35Unit.honest.occObl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms honest.occObl

end Cleap.Bridge.V35Unit
