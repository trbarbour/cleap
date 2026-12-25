import Cleap.Bridge.V30Tests
import Cleap.Bridge.V31Check

/-!
# Cleap.Bridge.V34Unit: the units that every setting of step V34 is tried on

doc/TASK-LEAN-PARALLEL-501.md, V34. Test module. The units are `Cleap.Bridge.V26Tests.same`, a recursion written by
hand as the lifter writes `List.filter`, under names of their own. They are declared here, with their evidence, and
the settings are made in modules that import this one. So whatever a setting changes, it changes nothing about a unit.

* `honest` spells its predicate's type by the alias `Named`, which nothing else in the tree uses;
* `renamed` is it with other names for what is bound;
* `succ` has `Nat.succ n` for `n + 1`. It means the same, and the comparison of texts refuses it;
* `twice`, `shared` and `box` are negative controls of steps V26, V30 and V31, by their own texts: a matcher that runs
  its first arm twice, two calls at one site, and a fuel function whose result is in a box.

None is lifted, so production has no unit more than before.
-/

namespace Cleap.Bridge.V34Unit

open Lean Meta Elab
open Cleap.Bridge.V23Term
open Cleap.Bridge.V24Decide (Subject Found decideUnit)
open Cleap.Bridge.V26Tests (same bound0 declare)
open Cleap.Bridge.V30Tests (Edit edited boxed inBox predicate)

/-- A predicate's type under a name. The settings change whether Lean unfolds it. -/
def Named (α : Type) : Type := KicsLean.Supply → α → _root_.Bool.L

/-- The unit's text, for the unit `n` of this module. -/
def under (n : String) (cmds : List String) : List String := cmds.map (·.replace "same." s!"Cleap.Bridge.V34Unit.{n}.")

/-- `honest`'s predicate. -/
def named : List Edit := predicate "Cleap.Bridge.V34Unit.Named α"

run_meta declare (under "honest" (← edited [] named))
run_meta declare (under "renamed" (← edited [] (named ++ [
    ⟨2, ".guard g c x => KicsLean.NonDet.guard g c (same.G k lvl s p x)",
      ".guard v w y => KicsLean.NonDet.guard v w (same.G k lvl s p y)"⟩,
    ⟨3, "fun s p x => same.G (fun s p t => same.L n s p t) (n + 1) s p x",
      "fun u q y => same.G (fun a b c => same.L n a b c) (n + 1) u q y"⟩])))
run_meta declare (under "succ" (← edited [] (named ++ [⟨3, "(n + 1) s", "(Nat.succ n) s"⟩])))
run_meta declare (under "twice" (same bound0 1 2 "let _r := c (); c ()"))
run_meta declare (under "shared" (same bound0 1 1))
run_meta declare (boxed "b.list" ++ under "box" (← edited [] inBox))

/-- A unit of this module, as a lift of `List.filter`'s source. -/
def subject (n : Name) : Subject := let u := `Cleap.Bridge.V34Unit ++ n; ⟨u, ``List.filter, u ++ `M1.L⟩

/-- The obligation of `box`, from the text that elaborates it in this module: Lean puts the coercion from the box into it.
Its proof is the class's (`V23Class.prove`). -/
def proveBoxed : TermElabM Unit := do
  let ty ← V24Evidence.elabClosed (← `(term| ((∀ {α : Type} [inst : KicsLean.NonDet α],
    V23Rec.Obl (@box.L α inst) (@box.G α inst) (@box.M1.L α inst) (@$(mkIdent `box.occOps) α inst)
      $(mkIdent `box.occTerm)) : Prop))) (mkSort 0)
  let c := mkIdent `box.occUnit
  let val ← V24Evidence.elabClosed (← `(fun {α : Type} [inst : KicsLean.NonDet α] =>
    V23Rec.obl_of (@$c α inst).1 (@$c α inst).2.1 (@$c α inst).2.2.1 (@$c α inst).2.2.2 (by decide))) ty
  Cleap.Meta.PairGen.addGenTheorem ((subject `box).unit ++ `occObl) ty val

-- The evidence. What is wrong with `twice` and `box` is no value of theirs, so the honest term proves them too. The
-- obligation of `shared` is false: it has the data alone.
run_meta do
  let .ok f ← decideUnit (subject `honest) | throwError "the honest unit isn't in the class"
  for n in [`honest, `renamed, `succ, `twice] do (V23Class.prove (subject n) f).run'
  -- a class that states its obligation from names alone has none for `box`, whose types don't fit
  try (V23Class.prove (subject `box) f).run' catch _ => proveBoxed.run'
  let u := (subject `shared).unit
  let oneSite : Tm [] [] .list := .bind (.ask 0) (.select (.read .here) (.call 1) (.op1 0 (.call 1)))
  let opsTy := (← getConstInfo ((subject `honest).unit ++ `occOps)).type
  V24Evidence.addGenData (u ++ `occTerm) V23Class.termType (V23Arm.quoteTm oneSite)
  V24Evidence.addGenData (u ++ `occOps) opsTy f.ops

/--
info: 'Cleap.Bridge.V34Unit.honest.occObl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms honest.occObl

end Cleap.Bridge.V34Unit
