import Experiments.Meta.Tier

/-!
# X1: the `logic` surface without a reserved word (D6, D7; review of PR 9)

`logic` is the syntax of an attribute, not a command keyword. The `attr` category reads a
leading identifier-like atom without reserving it, so this file, which imports the whole
surface, can still use `logic` and `rigid` as identifiers. `@[logic] def`, `mutual` blocks of
`@[logic] def`s and `attribute [logic …] xs` are intercepted by command elaborators before Lean's
own; every other declaration and `attribute` command falls through unchanged.

Alternatives that were tried and are not used (REPORT-3x, finding 1):

* a global keyword `logic`: every importing file loses `logic` as an identifier;
* a non-reserved `&"logic"` command: a command that ends in a term swallows the next line's
  `logic` as an argument (`… := rfl` then `logic def …` parses as `rfl logic`);
* a scoped keyword (`scoped syntax "logic " …`, active after `open Logic`): works, and
  reserves the word only where opened, but there it still breaks identifiers named `logic`.
-/

open Exp.Meta

namespace X1S

inductive N where
  | zero
  | succ (n : N)
  deriving Inhabited

/-! ## `logic` and `rigid` stay identifiers -/

def logic : Nat := 1
def rigid (logic : Nat) : Nat := logic + 1
theorem logic_eq : logic = 1 := rfl
example : rigid logic = 2 := rfl

-- The case that broke a non-reserved command keyword: a declaration ending in a term,
-- followed by a logic definition. Here `logic` is also a constant in scope.
example : Nat := logic
@[logic] def coin : N := .zero <|> .succ .zero

/-- info: coin ↦ LogicSkel.X1S.coin -/
#guard_msgs in #logic_skeleton coin

/-- A doc comment goes before the attribute, as on any declaration. -/
@[logic] def two : N := .succ (.succ .zero)

mutual
  @[logic] def ev : N → Bool
    | .zero => true
    | .succ n => od n
  @[logic] def od : N → Bool
    | .zero => false
    | .succ n => ev n
end

/-- info: od ↦ LogicSkel.X1S.od -/
#guard_msgs in #logic_skeleton od

/-! ## Everything else falls through unchanged -/

@[simp] theorem rigid_logic : rigid logic = 2 := rfl
attribute [local simp] logic_eq
mutual
  def pe : Nat → Bool
    | 0 => true
    | n + 1 => po n
  def po : Nat → Bool
    | 0 => false
    | n + 1 => pe n
end
example : pe 4 = true := rfl

/-! ## Misuse is rejected with a message -/

/-- error: logic: `logic` must be the only attribute here -/
#guard_msgs in @[logic, simp] def bad1 : N := .zero

/-- error: logic: `logic` can't be `local` or `scoped` -/
#guard_msgs in @[local logic] def bad2 : N := .zero

/--
error: logic: `@[logic rigid]` declares the tier of an existing function; use `attribute [logic rigid] f`
-/
#guard_msgs in @[logic rigid] def bad3 : N := .zero

/-- error: logic: only `def` is supported here -/
#guard_msgs in @[logic] theorem bad4 : True := trivial

/--
error: logic: in a mutual block with `@[logic]` definitions, every member needs `@[logic]`
-/
#guard_msgs in
mutual
  @[logic] def bad5 : N → Bool
    | .zero => true
    | .succ n => bad6 n
  def bad6 : N → Bool
    | .zero => false
    | .succ n => bad5 n
end

/-- error: logic: `logic` must be the only attribute here -/
#guard_msgs in attribute [simp, logic] logic_eq

/-- error: logic: `rigid` applies to functions, not types -/
#guard_msgs in attribute [logic rigid] N

end X1S
