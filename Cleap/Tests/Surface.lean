import Cleap.Tests.Basic
open Cleap.Std (N)

/-!
# Cleap.Tests.Surface: `@[logic] def`, tiers and the conservative surface (TASK-3y Y2, S1, S2,
S4, S5)

`logic` is not a reserved word: this module imports the whole surface and still uses `logic` as
an identifier (S1). Every declaration without `@[logic]` falls through to Lean unchanged.
-/

namespace Cleap.Tests.Surface

open Cleap.Tests

/-! ## S1: `logic` stays an identifier -/

def logic : Nat := 1
example : (fun logic => logic) 2 = 2 := rfl
structure HasLogic where
  logic : Nat
example : ({ logic := 3 } : HasLogic).logic = 3 := rfl
theorem logic_eq : logic = 1 := rfl
-- A declaration ending in a term, followed by a logic definition (the case that broke a
-- non-reserved command keyword in step 3x).
example : Nat := logic
@[logic] def coin : N := .zero <|> .succ .zero
#guard answersAre (coin.L 0 []) [n 0, n 1]

/-! ## S2: `<|>` outside logic definitions is unchanged -/

example : (none <|> some 1 : Option Nat) = some 1 := rfl
/--
error: failed to synthesize instance of type class
  HOrElse Nat Nat Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Nat := (0 <|> 1 : Nat)

/-! ## Y2: other attributes go to the lifted declaration (S5) -/

/-- Two, as a logic definition with `simp`. -/
@[logic, simp] def two : N := .succ (.succ .zero)
example : two.L 3 = .succ (.succ .zero) := by simp
-- Without `simp` on the lifted declaration, the same proof fails.
@[logic] def three : N := .succ (.succ (.succ .zero))
/--
error: `simp` made no progress
-/
#guard_msgs in
example : three.L 3 = .succ (.succ (.succ .zero)) := by simp
-- The doc comment goes to the lifted declaration.
open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let some d ← findDocString? (← getEnv) ``two.L | throwError "no doc string on two.L"
  unless d.trimAscii.copy == "Two, as a logic definition with `simp`." do throwError "doc string: {d}"

-- No public plain-typed declaration: `coin` is not a constant, only its skeleton and lift are.
/-- error: Unknown identifier `coin` -/
#guard_msgs in
#check (coin : N)
/-- info: LogicSkel.Cleap.Tests.Surface.coin : N -/
#guard_msgs in
#check LogicSkel.Cleap.Tests.Surface.coin

/-! ## S4: misuse is rejected with a message -/

/-- error: logic: `@[logic]` applies only to `def`, not to `theorem` -/
#guard_msgs in @[logic] theorem bad1 : True := trivial
/-- error: logic: `@[logic]` applies only to `def`, not to `instance` -/
#guard_msgs in @[logic] instance bad2 : Inhabited N := ⟨.zero⟩
/-- error: logic: `@[logic]` applies only to `def`, not to `abbrev` -/
#guard_msgs in @[logic] abbrev bad3 : N := .zero
/-- error: logic: `@[logic]` applies only to `def`, not to `opaque` -/
#guard_msgs in @[logic] opaque bad4 : N
/-- error: logic: `@[logic]` applies only to `def`, not to `structure` -/
#guard_msgs in @[logic] structure Bad5 where
  x : N
/-- error: logic: `logic` can't be `local` or `scoped` -/
#guard_msgs in @[local logic] def bad6 : N := .zero
/--
error: logic: in a `mutual` block with `@[logic]` definitions, every member needs `@[logic]`
-/
#guard_msgs in
mutual
  @[logic] def bad7 : N → Bool
    | .zero => true
    | .succ m => bad8 m
  def bad8 : N → Bool
    | .zero => false
    | .succ m => bad7 m
end
-- Nothing of the rejected group was declared.
/-- error: Unknown identifier `bad8` -/
#guard_msgs in #check bad8

/-! ## Everything else falls through unchanged -/

@[simp] theorem logic_one : logic = 1 := rfl
attribute [local simp] logic_eq
mutual
  def pe : Nat → Bool
    | 0 => true
    | k + 1 => po k
  def po : Nat → Bool
    | 0 => false
    | k + 1 => pe k
end
example : pe 4 = true := rfl

/-! ## Tiers (D20) -/

def neg : Bool → Bool
  | true => false
  | false => true
def ident (b : Bool) : Bool := b
def len : List Bool → Nat
  | [] => 0
  | _ :: t => len t + 1

/-- info: Cleap.Tests.Surface.coin: tier 1 (narrowing) -/
#guard_msgs in #logic_tier coin

attribute [logic_narrowing] neg
/-- info: Cleap.Tests.Surface.neg: tier 1 (narrowing) -/
#guard_msgs in #logic_tier neg
example : neg.L 2 .true = .false := rfl

attribute [logic_rigid] ident
/-- info: Cleap.Tests.Surface.ident: tier 2 (rigid) -/
#guard_msgs in #logic_tier ident

-- An undeclared existing function is tier 2; the message does not suggest tier 1 is a default.
/-- info: Cleap.Tests.Surface.pe: no tier declared, so logic code uses it as tier 2 (rigid) -/
#guard_msgs in #logic_tier pe

-- A recorded tier is never changed (S4).
/--
error: logic: `Cleap.Tests.Surface.neg` is already declared tier 1 (narrowing); a recorded tier is never changed (D20)
-/
#guard_msgs in attribute [logic_rigid] neg
/--
error: logic: `Cleap.Tests.Surface.ident` is already declared tier 2 (rigid); a recorded tier is never changed (D20)
-/
#guard_msgs in attribute [logic_narrowing] ident

-- A failed tier 1 derivation records nothing and declares nothing.
/--
error: logic: the tier 1 derivation of `Cleap.Tests.Surface.len` failed, so no tier is recorded: lift: type `Nat` has no lifted type (use `deriving instance Lifted for Nat`)
-/
#guard_msgs in attribute [logic_narrowing] len
/-- info: Cleap.Tests.Surface.len: no tier declared, so logic code uses it as tier 2 (rigid) -/
#guard_msgs in #logic_tier len

-- A call of a tier 2 function is a rigid call (TASK-3i I7): `ident` runs on the known value.
@[logic] def useIdent (b : Bool) : Bool := ident b
example : useIdent.L 0 _root_.Bool.L.true = _root_.Bool.L.true := rfl
-- A rigid call at a type that isn't connected is refused.
/--
error: logic: `Cleap.Tests.Surface.pe` is called rigidly (tier 2), but an argument type is not connected to the runtime (J1):
  Nat
-/
#guard_msgs in @[logic] def usePe : Bool := pe Nat.zero
-- A failed logic definition leaves nothing behind.
/-- error: Unknown identifier `LogicSkel.Cleap.Tests.Surface.usePe` -/
#guard_msgs in #check LogicSkel.Cleap.Tests.Surface.usePe

end Cleap.Tests.Surface
