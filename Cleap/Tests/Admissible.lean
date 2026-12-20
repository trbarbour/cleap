import Cleap.Tests.Shapes
open Cleap.Std (N)

/-!
# Cleap.Tests.Admissible: the types `free` may range over (REVIEW-3Y-2D-T2 §3; Q15)

Narrowing offers every constructor of a variable's type, with a fresh hole per field. `free`
is accepted only at a type all of whose reachable field types have a finite ground value
(`Cleap.Meta.checkAdmissible`), so that every offered branch has a ground instance.

* A1, A2: the review's two regressions, now rejected at the `free` site. Before the check,
  `hasElement free` at `List Empty` answered `true`, which no ground list justifies.
* A3: further rejections: `Empty` itself, a type whose only constructor is recursive, a type
  variable, and a function type reached through a product.
* A4: accepted types, with ordinary and nested recursion, and deterministic lists of
  functions and choices between known functions, which need no narrowing.
-/

namespace Cleap.Tests.Admissible

open Cleap.Tests Cleap.Tests.Shapes

deriving instance Lifted for Empty

/-! ## A1: an empty element type -/

@[logic] def hasElement (xs : List Empty) : Bool :=
  match xs with
  | [] => false
  | _ :: _ => true

/--
error: logic: `free` at type `List Empty` is not supported: narrowing `List Empty` offers constructor `List.cons`, whose field of type `Empty` has no finite ground value (Q15)
-/
#guard_msgs (whitespace := lax) in @[logic] def query : Bool := hasElement free

-- Deterministic uses of `List Empty` are unaffected.
@[logic] def queryNil : Bool := hasElement []
#guard answersAre (queryNil.L 4) [false]

/-! ## A2: function-valued elements -/

@[logic] def apps (xs : List (Bool → Bool)) : Bool × Bool :=
  match xs with
  | [] => failed
  | f :: _ => (f false, f true)

/--
error: logic: `free` at type `List (Bool → Bool)` is not supported: narrowing would build a logic variable at the function type `Bool → Bool` (D27 excludes free functions) (Q15)
-/
#guard_msgs (whitespace := lax) in @[logic] def queryF : Bool × Bool := apps free

-- An ordinary list of functions, and a choice between known functions, still work.
@[logic] def neg : Bool → Bool
  | true => false
  | false => true
@[logic] def queryFns : Bool × Bool := apps [neg]
#guard answersAre (queryFns.L 4 []) [(true, false)]
@[logic] def queryChoice : Bool × Bool := apps [(fun b => b) <|> neg]
#guard answersAre (queryChoice.L 4 []) [(false, true), (true, false)]

/-! ## A3: other rejections -/

-- `free : Empty` is already rejected by the placeholder's `[Nonempty α]` argument.

/-- Only a recursive constructor: no finite ground value. The check is run directly, since
`deriving Lifted` doesn't support a type without a finite value. -/
inductive Loop : Type where
  | more (l : Loop)

open Lean Elab Command in
/-- Runs the admissibility check of `free` on a type. -/
elab "#check_admissible " t:term : command => liftTermElabM do
  let τ ← Term.elabType t
  Cleap.Meta.checkAdmissible τ
  logInfo m!"admissible: {τ}"

/--
error: logic: `free` at type `Loop` is not supported: narrowing `Loop` offers constructor `Cleap.Tests.Admissible.Loop.more`, whose field of type `Loop` has no finite ground value (Q15)
-/
#guard_msgs (whitespace := lax) in #check_admissible Loop
/--
error: logic: `free` at type `Option Loop` is not supported: narrowing `Option Loop` offers constructor `Option.some`, whose field of type `Loop` has no finite ground value (Q15)
-/
#guard_msgs (whitespace := lax) in #check_admissible Option Loop
/-- A constructor with 70 fields of one type reaches only two distinct types: the bound counts
distinct types, not fields (review of this check). -/
inductive Wide : Type where
  | mk (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 b64 b65 b66 b67 b68 b69 : Bool)

/-- info: admissible: Wide -/
#guard_msgs (whitespace := lax) in #check_admissible Wide
/-- An indexed family: `yes` returns `OnlyTrue true`, so `OnlyTrue false` is empty although
`yes` has no fields (REVIEW-19-22 §5.2). Indexed families are rejected outright. -/
inductive OnlyTrue : Bool → Type where
  | yes : OnlyTrue true

/--
error: logic: `free` at type `OnlyTrue false` is not supported: `OnlyTrue false` is an indexed family, whose constructors may not produce its indices (D26) (Q15)
-/
#guard_msgs (whitespace := lax) in #check_admissible OnlyTrue false
/--
error: logic: `free` at type `List (OnlyTrue false)` is not supported: `OnlyTrue false` is an indexed family, whose constructors may not produce its indices (D26) (Q15)
-/
#guard_msgs (whitespace := lax) in #check_admissible List (OnlyTrue false)

open Lean Elab Command in
/-- Runs the admissibility check and prints only whether it accepts or why not, for types too
large to print. -/
elab "#admissible_verdict " t:term : command => liftTermElabM do
  let τ ← Term.elabType t
  let v := match ← Cleap.Meta.admissible τ with
    | none => "accepted"
    | some .tooLarge => "too large"
    | some _ => "rejected"
  logInfo m!"{v}"

-- The bound on distinct reachable types: `Option` nested 63 times over `Bool` reaches exactly
-- 64 types and is accepted; nested 64 times it reaches 65 and is rejected.
/-- info: accepted -/
#guard_msgs in #admissible_verdict Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Bool)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
/-- info: too large -/
#guard_msgs in #admissible_verdict Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Option (Bool))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- info: admissible: List (List T) × Option Bool -/
#guard_msgs (whitespace := lax) in #check_admissible List (List T) × Option Bool

/--
error: logic: `free` at type `List α` is not supported: `List α` mentions a type variable or local, so its instances can't be checked here (Q15)
-/
#guard_msgs (whitespace := lax) in @[logic] def qPoly {α : Type} [Nonempty α] (_x : α) : List α := free

/--
error: logic: `free` at type `N × (N → N)` is not supported: narrowing would build a logic variable at the function type `N → N` (D27 excludes free functions) (Q15)
-/
#guard_msgs (whitespace := lax) in @[logic] def qPairFn : N × (N → N) := free

/-! ## A4: accepted types -/

@[logic] def qN : N := free
@[logic] def qList : List N := free
@[logic] def qPair : N × Bool := free
instance : Nonempty T := ⟨.leaf⟩
@[logic] def qT : T := free
@[logic] def qListT : List (List T) := free

-- A free Peano number is narrowed when inspected: `isZero free` has both answers.
@[logic] def isZero : N → Bool
  | .zero => true
  | .succ _ => false
@[logic] def qIsZero : Bool := isZero free
#guard answersAre (qIsZero.L 4 []) [true, false]

-- A free list of numbers, inspected only at its spine.
@[logic] def isNil : List N → Bool
  | [] => true
  | _ :: _ => false
@[logic] def qIsNil : Bool := isNil free
#guard answersAre (qIsNil.L 4 []) [true, false]

end Cleap.Tests.Admissible
