import KicsLean.Meaning
theorem CleapLibraryModule.KicsLean.Numerals.runtime : True := trivial

/-!
# KicsLean.Numerals: the ground term of a number (step E3.1)

doc/TASK-E3.md H1, H4: `num` is a function of the runtime's encoding that the runtime's open-answer
theory (`KicsLean.OpenAnswer`) uses, and that mentions no query. Until step E3 it was declared in
the milestone's module (`KicsLean.ReferenceMilestone`), which imports the runtime's tests
(`KicsLean.GoodPrograms`, `KicsLean.Tests`). It kept its name (H3), `KicsLean.Tests.Milestone.num`,
until step E11.3 (doc/TASK-E11.md D5) moved it into the runtime's namespace: `KicsLean.num`. No alias
is left behind.
-/

namespace KicsLean

/-- A ground term for a number, in the encoding of `N.L.decode`. -/
def num : Nat → GTerm
  | 0 => .app 0 []
  | n + 1 => .app 1 [num n]

end KicsLean
