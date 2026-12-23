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

## Compatibility note: the older numeral spelling (steps E13.3, E14.2)

The ground term of a number is `KicsLean.num`. Its older spelling `Cleap.Std.gn` was a second function
until step E12.2, then a synonym; step E13.3 (doc/TASK-E13.md S5) moved every statement to `num` in one
change and deprecated `gn`. **Compatibility boundary (step E14.2, doc/TASK-E14.md S2):** from the pull
request of step E14 on, `Cleap.Std.gn` and its compatibility theorem `Cleap.Std.gn_eq_num` no longer
exist. A client replaces `gn` by `KicsLean.num`, and `gn_eq_num` by `rfl`. Written in full, the old name
gives Lean's "Unknown identifier `Cleap.Std.gn`" (in `open Cleap.Std (gn)`, "Unknown constant").
Written `gn` in a statement after `open Cleap.Std`, Lean may read it as an automatically bound variable
and say "Function expected" instead; `set_option autoImplicit false` gives the plain error.
Lemmas named after it were renamed by step E13.3:
`matchesTypeCode_gn` to `matchesTypeCode_num`, `gval_gn` to `gval_num`, `natOf_gn` to `natOf_num`,
`gn_of_matches` to `num_of_matches`; `decode_gn` is `KicsLean.N.L.decode_num`.
-/

namespace Cleap.Std

open KicsLean (GTerm ID)

/-- A coherent valuation from its values at the roots. -/
def val (r : List Nat → GTerm) : ID → GTerm
  | .prog p => r p
  | .arg t i => KicsLean.nthD (val r i).args t (KicsLean.num 0)

end Cleap.Std

namespace Cleap.Bridge.AtomPaired

open KicsLean (Coherent)
open Cleap.Std (val)
open KicsLean (num nthD nth_eq)

theorem coherent_val (r : List Nat → KicsLean.GTerm) : Coherent (val r) := by
  intro i t h
  show _ = nthD (val r i).args t (num 0)
  rw [nthD, nth_eq, List.getElem?_eq_getElem]
  rfl

theorem matchesTypeCode_num : ∀ m, KicsLean.matchesTypeCode .nat (num m) = true
  | 0 => rfl
  | m + 1 => matchesTypeCode_num m

end Cleap.Bridge.AtomPaired
