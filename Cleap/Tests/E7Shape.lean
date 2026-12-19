import Cleap.Std.ProdInst
import Cleap.Std.ProdGen
import Cleap.Meta.Capability

/-!
# Cleap.Tests.E7Shape: one product instance, no record of selections (steps E7.1, E7.5)

doc/TASK-E7.md T1, T5. With both `Cleap.Std.ProdInst` and `Cleap.Std.ProdGen` imported, synthesis of
`TypedShape (Prod.L α β)` finds the one instance, `Cleap.Std.ProdInst.instTypedShape`, and the
environment has no other instance of the class on the product (`Cleap.Tests.E7ShapeInst` and
`Cleap.Tests.E7ShapeGen` import one module each). T5: step E7.5 removed the record of selected
instances (`selectedInstExt`, step B7): no declaration of that name, so nothing can write it.
-/

namespace Cleap.Tests.E7Shape

open Lean Meta KicsLean

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α']
  [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β']

/-- info: Cleap.Std.ProdInst.instTypedShape -/
#guard_msgs in
set_option pp.fullNames true in
#synth TypedShape (Prod.L α β) (α' × β')

/-- The instances of `TypedShape` whose head is the product. -/
def prodShapeInstances : MetaM (List Name) := do
  let mut out : Array Name := #[]
  for (n, _) in (instanceExtension.getState (← getEnv)).instanceNames.toList do
    let ty ← inferType (← mkConstWithFreshMVarLevels n)
    let concl ← forallTelescopeReducing ty fun _ b => pure b
    if concl.isAppOf ``TypedShape && (concl.getArg! 0).getAppFn.isConstOf ``Prod.L then out := out.push n
  return (out.qsort Name.lt).toList

/-- info: [Cleap.Std.ProdInst.instTypedShape] -/
#guard_msgs in
run_meta logInfo m!"{← prodShapeInstances}"

-- T5: no writer of the record remains.
run_meta do
  if (← getEnv).contains `Cleap.Meta.selectedInstExt then
    throwError "the record of selected instances `Cleap.Meta.selectedInstExt` is still declared (doc/TASK-E7.md T5)"

end Cleap.Tests.E7Shape
