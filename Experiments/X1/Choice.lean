import Experiments.Meta.Testing

/-!
# X1: placeholders and the scoped choice operator (D6, D7)

Every check below is either a `#guard_msgs` capturing the exact output (an expected error is
part of the result) or an assertion command that fails the build.
-/

open Exp.Meta

namespace X1

inductive N where
  | zero
  | succ (n : N)
  deriving Inhabited

/-! ## Outside `logic def`, `<|>` is unchanged (L1) -/

/-- info: some 0 <|> none : Option Nat -/
#guard_msgs in
#check (some 0 <|> none : Option Nat)

/--
error: failed to synthesize instance of type class
  HOrElse Nat Nat Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
---
info: 0 <|> 1 : Nat
-/
#guard_msgs in
#check (0 <|> 1 : Nat)

/-! ## The placeholder is opaque (D6)

`decide` and `rfl` cannot prove facts about a choice, and two sites are not definitionally
equal. The same site is (so `coin = coin` holds of a skeleton: no proof from a skeleton is
trusted, doc/DESIGN.md "Elaboration"). -/

/--
error: Tactic `decide` failed to reduce
  @decide ((Logic.choice 1 0 fun x => 1) = 0) (instDecidableEqNat (Logic.choice 1 0 fun x => 1) 0)
to `true` or `false`.

After unfolding the instances `instDecidableEqNat` and `Nat.decEq`, reduction got stuck at
  (Logic.choice 1 0 fun x => 1).beq 0
-/
#guard_msgs in
example : Logic.choice 1 (0 : Nat) (fun _ => 1) = 0 := by decide

/--
error: Type mismatch
  rfl
has type
  ?m.13 = ?m.13
but is expected to have type
  (Logic.choice 1 0 fun x => 1) = 0
-/
#guard_msgs in
example : Logic.choice 1 (0 : Nat) (fun _ => 1) = 0 := rfl

/--
error: Type mismatch
  rfl
has type
  ?m.21 = ?m.21
but is expected to have type
  (Logic.choice 1 0 fun x => 1) = Logic.choice 2 0 fun x => 1
-/
#guard_msgs in
example : Logic.choice 1 (0 : Nat) (fun _ => 1) = Logic.choice 2 0 (fun _ => 1) := rfl

example : Logic.choice 1 (0 : Nat) (fun _ => 1) = Logic.choice 1 0 (fun _ => 1) := rfl

/-! ## Inside `logic def`, every `<|>` is a logic choice with its own site (D7) -/

@[logic] def coin : N := .zero <|> .succ .zero
#assert_choice_sites coin 1

@[logic] def three : N := .zero <|> .succ .zero <|> .succ (.succ .zero)
#assert_choice_sites three 2

-- On `Option` values too: the scoped rule does not look at the type.
@[logic] def optC : Option N := some .zero <|> none
#assert_choice_sites optC 1

-- Inside nested `do` blocks: the `do` elaborator elaborates each term with macros active.
@[logic] def doC : Option N := do
  let x ← (some .zero <|> none)
  let y ← (do let z ← (some x <|> some (.succ x)); pure (.succ z))
  pure y
#assert_choice_sites doC 2

/-! ## `failed` and `free` -/

@[logic] def nothing : N := failed
@[logic] def someN : N := free

-- `failed` at an empty type is not expressible (a stated restriction, D6).
/--
error: failed to synthesize instance of type class
  Nonempty Empty

Hint: Adding the command `deriving instance Nonempty for Empty` may allow Lean to derive the missing instance.
-/
#guard_msgs in
@[logic] def nothingAtEmpty : Empty := failed

-- No plain-typed `coin` exists (D6).
/--
error: Unknown identifier `coin`

Note: It is not possible to treat `coin` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
---
error: Unknown identifier `coin`

Note: It is not possible to treat `coin` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
example : coin = coin := rfl

/-! ## Mechanism B, a scoped elaborator, never fires

Term elaboration expands macros before it tries elaborators (`Lean.Elab.Term.elabTermAux`), and
the core `<|>` macro always applies, so a scoped `elab_rules` for `<|>` is never consulted. The
log message below is absent from the output. -/

namespace SurfaceElab
open Lean Elab Term in
scoped elab_rules : term
  | `($a <|> $b) => do
      logInfo "scoped elaborator fired"
      elabTerm (← `(Logic.choice 0 $a (fun _ => $b))) none
end SurfaceElab

section
open SurfaceElab
/--
error: failed to synthesize instance of type class
  HOrElse Nat Nat Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
---
info: 0 <|> 1 : Nat
-/
#guard_msgs in
#check (0 <|> 1 : Nat)
end

end X1
