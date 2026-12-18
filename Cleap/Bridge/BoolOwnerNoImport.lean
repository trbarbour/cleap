import Cleap.Meta.Surface

/-!
# Cleap.Bridge.BoolOwnerNoImport: the lift of the bits outside its owner (step E3, C8)

doc/TASK-E3.md C8. This module doesn't import `Cleap.Std.Bool`. Deriving the lift here is refused
all the same, naming the owner: two modules that each derived it couldn't be imported together.
-/

/--
error: logic: `Bool` is lifted only by its owner `Cleap.Std.Bool`: import it instead of deriving `Bool.L` here; two modules that each derived it could not be imported together (doc/TASK-P2.md O2)
-/
#guard_msgs in
deriving instance Lifted for Bool
