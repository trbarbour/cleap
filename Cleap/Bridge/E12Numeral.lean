import Cleap.Std.Ground
import KicsLean.Numerals

/-!
# Cleap.Bridge.E12Numeral: one numeral function (step E12.2, T4)

doc/TASK-E12.md F3, F4. `KicsLean.num` is the sole numeral function; `Cleap.Std.gn` is a transparent
synonym of it (an `abbrev`). The proof `Cleap.Bridge.E11Client.num_eq_gn` justifies the mathematics;
F4 asks for what equality doesn't give, each on its own:

* **Definitional reduction**: a `rfl` and a `decide` that passed before the switch, in the kernel and
  in the elaborator (`rfl`, `decide`, `by simp only` with the synonym's equations).
* **Equations and simplification**: `gn_zero`, `gn_succ` (the synonym's equations, by `rfl`), and
  `simp only [gn]` unfolding to `num`.
* **Generated names**: the constant a statement mentions stays `Cleap.Std.gn` where a generator or a
  hand statement wrote it (the delaborator prints the synonym, not its unfolding).
* **Elaboration cost**: the time of one representative client, measured before and after (reported in
  `doc/reports/REPORT-E12.md`, not pinned: a time is not a fact of the tree).
-/

open KicsLean (GTerm num)
open Cleap.Std (gn)

namespace Cleap.Bridge.E12Numeral

/-! ## Reduction: the checks that passed before the switch -/

/-- `rfl` through three successors. -/
example : gn 3 = .app 1 [.app 1 [.app 1 [.app 0 []]]] := rfl

/-- The kernel's `decide` on two numerals. -/
example : gn 4 ≠ gn 5 := by decide

/-- `decide` on equal numerals, and on `num` against `gn`. -/
example : gn 6 = num 6 := by decide

/-- A numeral's head and arity, by `rfl` at a variable successor (the equation lemma's shape). -/
example (n : Nat) : gn (n + 1) = .app 1 [gn n] := rfl

/-! ## The synonym's equations and simplification -/

theorem gn_zero : gn 0 = .app 0 [] := rfl

theorem gn_succ (n : Nat) : gn (n + 1) = .app 1 [gn n] := rfl

/-- `gn` is `num` (definitionally, since the switch). -/
theorem gn_eq_num : gn = num := rfl

/-- `simp only` with the synonym's equations rewrites a successor numeral. -/
example (n : Nat) : gn (n + 2) = .app 1 [.app 1 [gn n]] := by simp only [gn_succ]

/-- `simp only [gn]` unfolds the synonym to `num`, whose equations then apply. -/
example (n : Nat) : gn (n + 1) = .app 1 [num n] := by simp only [gn, num]

/-! ## Names: statements keep the spelling they were written with -/

/-- info: ∀ (n : Nat), gn (n + 1) = GTerm.app 1 [gn n] : Prop -/
#guard_msgs in #check ∀ n : Nat, gn (n + 1) = .app 1 [gn n]

end Cleap.Bridge.E12Numeral
