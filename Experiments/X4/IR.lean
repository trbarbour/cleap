import Experiments.X4.Skeletons

/-!
# X4, Q4: the compiler's intermediate form as a lifting source

Inspection only: no generator reads it. Lean 4.25 stores the base-phase LCNF of every compiled
definition, imported ones included. It has explicit case trees, direct recursion, no proofs,
and instances already resolved (`+` is `Nat.add`, `1` a literal), which would make `length`
liftable. But type arguments are erased (`@List.nil _`), it is the compiler's optimised output
(the `[] ↦ []` branch of `take` returns its input `x.2` instead of a new `nil`), and it does not
exist for `noncomputable` definitions, so not for skeletons. See REPORT-3x, Q4.
-/

open Lean Compiler LCNF

/-- Prints the base-phase LCNF of a declaration, or says there is none. -/
def showBase (n : Name) : CoreM Unit := do
  match ← getDeclAt? n .base with
  | some d => logInfo m!"{← ppDecl' d .base}"
  | none => logInfo m!"{n}: no base-phase declaration"

/--
info: def List.take α x.1 x.2 : List α :=
  cases x.1 : List α
  | Nat.zero =>
    let _x.3 := @List.nil _;
    return _x.3
  | Nat.succ n.4 =>
    cases x.2 : List α
    | List.nil =>
      return x.2
    | List.cons head.5 tail.6 =>
      let _x.7 := @List.take _ n.4 tail.6;
      let _x.8 := @List.cons _ head.5 _x.7;
      return _x.8
-/
#guard_msgs in
#eval showBase ``List.take

/--
info: def List.length α x.1 : Nat :=
  cases x.1 : Nat
  | List.nil =>
    let _x.2 := 0;
    return _x.2
  | List.cons head.3 tail.4 =>
    let _x.5 := @List.length _ tail.4;
    let _x.6 := 1;
    let _x.7 := Nat.add _x.5 _x.6;
    return _x.7
-/
#guard_msgs in
#eval showBase ``List.length

/-- info: LogicSkel.X4.add: no base-phase declaration -/
#guard_msgs in
#eval showBase `LogicSkel.X4.add
