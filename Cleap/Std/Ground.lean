import KicsLean.Sorts

/-!
# Cleap.Std.Ground: ground numbers and valuations from their roots (step E3.1)

doc/TASK-E3.md H1, H4: functions of the runtime's encoding that the pairing theory states its
rules with, and that mention no query. Until step E3 they were declared in a test module
(`Cleap.Tests.AtomSurface`) and an example module (`Cleap.Bridge.AtomPaired`), which every rule
module imported to reach them. They keep their names (H3), so their namespaces don't match this
module's path (REPORT-E3 lists them).

* `Cleap.Std.gn`, `Cleap.Std.val`: the ground term of a number, and a coherent valuation from its
  values at the roots. Until step E10.5 (doc/TASK-E10.md A8) they were `Cleap.Tests.AtomSurface.gn` and
  `.val`: generated public statements reach them, so they left the test namespace.
* `Cleap.Bridge.AtomPaired.coherent_val`, `Cleap.Bridge.AtomPaired.matchesTypeCode_gn`.
-/

namespace Cleap.Std

open KicsLean (GTerm ID)

/-- The ground term of a number. -/
def gn : Nat → GTerm
  | 0 => .app 0 []
  | n + 1 => .app 1 [gn n]

/-- A coherent valuation from its values at the roots. -/
def val (r : List Nat → GTerm) : ID → GTerm
  | .prog p => r p
  | .arg t i => ((val r i).args[t]?).getD (gn 0)

end Cleap.Std

namespace Cleap.Bridge.AtomPaired

open KicsLean (Coherent)
open Cleap.Std (gn val)

theorem coherent_val (r : List Nat → KicsLean.GTerm) : Coherent (val r) := by
  intro i t h
  show _ = ((val r i).args[t]?).getD (gn 0)
  rw [List.getElem?_eq_getElem]
  rfl

theorem matchesTypeCode_gn : ∀ m, KicsLean.matchesTypeCode .nat (gn m) = true
  | 0 => rfl
  | m + 1 => matchesTypeCode_gn m

end Cleap.Bridge.AtomPaired
