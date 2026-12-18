import Cleap.Std.Bool

/-!
# Cleap.Bridge.BoolOwnerTests: a second lift of the bits is refused (step E3, C8)

doc/TASK-E3.md H8, C8; doc/DESIGN.md D42. `Bool`'s lift has one owner, `Cleap.Std.Bool`. With the
owner imported, a second `deriving Lifted` for `Bool` is refused as already lifted, naming the
owner. `Cleap.Bridge.BoolOwnerNoImport` pins the other branch: a module that doesn't import the
owner can't derive the lift either.
-/

/--
error: logic: `Bool` is already lifted: `Bool.L` comes from module `Cleap.Std.Bool`; its lift has one owner, `Cleap.Std.Bool`, which every client imports instead of deriving it again (doc/TASK-P2.md O2)
-/
#guard_msgs in
deriving instance Lifted for Bool
