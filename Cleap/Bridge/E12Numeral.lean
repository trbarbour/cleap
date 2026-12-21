import Cleap.Std.Ground
import KicsLean.Numerals

/-!
# Cleap.Bridge.E12Numeral: one numeral function (step E12.2, T4; step E13.3)

doc/TASK-E12.md F3, F4; doc/TASK-E13.md S5. `KicsLean.num` is the sole numeral function. Step E12.2
made the older spelling a transparent synonym of it and tested what equality doesn't give: reduction,
simplification, the spelling statements keep, elaboration time. Step E13.3 retired the synonym: every
statement now says `num`, and the older spelling remains only deprecated, with the compatibility theorem
`Cleap.Std.gn_eq_num` (`Cleap/Std/Ground.lean`). The reduction checks of E12.2 stay, on `num`.
-/

open KicsLean (GTerm num)

namespace Cleap.Bridge.E12Numeral

/-! ## Reduction: the checks that passed before step E12.2 -/

/-- `rfl` through three successors. -/
example : num 3 = .app 1 [.app 1 [.app 1 [.app 0 []]]] := rfl

/-- The kernel's `decide` on two numerals. -/
example : num 4 ≠ num 5 := by decide

/-- A numeral's head and arity, by `rfl` at a variable successor. -/
example (n : Nat) : num (n + 1) = .app 1 [num n] := rfl

/-- `simp only [num]` unfolds a successor numeral by its equations. -/
example (n : Nat) : num (n + 2) = .app 1 [.app 1 [num n]] := by simp only [num]

/-! ## The compatibility theorem (step E13.3) -/

set_option linter.deprecated false in
/-- The older spelling is still the numeral: what a client that hasn't migrated relies on. -/
example (n : Nat) : Cleap.Std.gn n = num n := congrFun Cleap.Std.gn_eq_num n

/-- info: ∀ (n : Nat), num (n + 1) = GTerm.app 1 [num n] : Prop -/
#guard_msgs in #check ∀ n : Nat, num (n + 1) = .app 1 [num n]

end Cleap.Bridge.E12Numeral
