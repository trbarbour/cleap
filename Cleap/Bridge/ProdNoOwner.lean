import Cleap.Meta.Surface

/-!
# Cleap.Bridge.ProdNoOwner: an independent derivation of the product lift (step P2.1, O2)

doc/TASK-P2.md O2. This module imports the generator but not the owner of the product lift
(`Cleap.Std.Prod`). Deriving `Prod.L` here would make a second, independent lift, which could
not later be imported beside the owner's. It is refused, naming the owner; nothing is declared.
-/

/--
error: logic: `Prod` is lifted only by its owner `Cleap.Std.Prod`: import it instead of deriving `Prod.L` here; two modules that each derived it could not be imported together (doc/TASK-P2.md O2)
-/
#guard_msgs in
deriving instance Lifted for Prod

/-- Nothing was declared. -/
example : (Lean.Name.mkSimple "x") = (Lean.Name.mkSimple "x") := rfl

open Lean in
/-- info: false -/
#guard_msgs in #eval show CoreM Bool from do return (← getEnv).contains `Prod.L
