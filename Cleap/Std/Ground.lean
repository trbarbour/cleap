import KicsLean.Sorts
import KicsLean.Numerals
theorem CleapLibraryModule.Cleap.Std.Ground.runtime : True := trivial

/-!
# Cleap.Std.Ground: ground numbers and valuations from their roots (step E3.1)

doc/TASK-E3.md H1, H4: functions of the runtime's encoding that the pairing theory states its
rules with, and that mention no query. Until step E3 they were declared in a test module
(`Cleap.Tests.AtomSurface`) and an example module (`Cleap.Bridge.AtomPaired`), which every rule
module imported to reach them. They keep their names (H3), so their namespaces don't match this
module's path (REPORT-E3 lists them).

* `Cleap.Std.val`: a coherent valuation from its values at the roots. Until step E10.5
  (doc/TASK-E10.md A8) it was `Cleap.Tests.AtomSurface.val`: generated public statements reach it, so it
  left the test namespace.
* `Cleap.Bridge.AtomPaired.coherent_val`, `Cleap.Bridge.AtomPaired.matchesTypeCode_num`.

## Compatibility note: the older numeral spelling (step E13.3)

The ground term of a number is `KicsLean.num`. Its older spelling `Cleap.Std.gn` was a second function
until step E12.2, then a synonym; step E13.3 (doc/TASK-E13.md S5) moved every statement to `num` in one
change. `gn` remains only as a deprecated synonym, with the compatibility theorem `gn_eq_num`; a client
that still writes `gn` gets Lean's deprecation warning (an error under `--wfail`) and replaces it by
`KicsLean.num`. Lemmas named after it were renamed in the same change: `matchesTypeCode_gn` to
`matchesTypeCode_num`, `gval_gn` to `gval_num`, `natOf_gn` to `natOf_num`, `gn_of_matches` to
`num_of_matches`; `decode_gn` (two copies) and `num_eq_gn` (two copies) were removed, being
`KicsLean.N.L.decode_num` and the compatibility theorem.
-/

namespace Cleap.Std

open KicsLean (GTerm ID)

/-- The older spelling of `KicsLean.num`, retired by step E13.3: see the compatibility note above. -/
@[deprecated KicsLean.num (since := "2026-12-21")]
abbrev gn : Nat → GTerm := KicsLean.num

set_option linter.deprecated false in
/-- **The compatibility theorem** (step E13.3): the older spelling is the numeral, definitionally. -/
theorem gn_eq_num : gn = KicsLean.num := rfl

/-- A coherent valuation from its values at the roots. -/
def val (r : List Nat → GTerm) : ID → GTerm
  | .prog p => r p
  | .arg t i => ((val r i).args[t]?).getD (KicsLean.num 0)

end Cleap.Std

namespace Cleap.Bridge.AtomPaired

open KicsLean (Coherent)
open Cleap.Std (val)
open KicsLean (num)

theorem coherent_val (r : List Nat → KicsLean.GTerm) : Coherent (val r) := by
  intro i t h
  show _ = ((val r i).args[t]?).getD (num 0)
  rw [List.getElem?_eq_getElem]
  rfl

theorem matchesTypeCode_num : ∀ m, KicsLean.matchesTypeCode .nat (num m) = true
  | 0 => rfl
  | m + 1 => matchesTypeCode_num m

end Cleap.Bridge.AtomPaired
