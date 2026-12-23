import Cleap.Tests.Rigid
open Cleap.Std (N)

/-!
# Cleap.Tests.RigidInstances: resolved instances of tier 2 calls (TASK-E1, E1.6, test T7)

A tier 2 call names only its callee; the generated code re-elaborates the implicit and instance
arguments, and the call is accepted only when they come out definitionally equal to the
source's (D31, `rebuiltMismatch` in `Cleap/Meta/Lift.lean`). Each case is pinned as accepted,
with its answers, or refused, with its message:

* T7a: a noncanonical `OfNat` instance: refused, as every numeric literal is until native
  numbers (D9).
* T7b: a local instance that is not the global default: accepted where it is in scope (the
  generated code is elaborated in the same scope), and the answers follow it; the same
  instance passed explicitly outside its scope is refused.
* T7c: a `BEq` that disagrees with `=`: accepted, and the answers follow the instance, not
  equality.
* T7d: two instances that unfold to the same term: accepted (D31 compares at default
  transparency).
-/

namespace Cleap.Tests.RigidInstances

open Cleap.Tests
open Cleap.Tests.Rigid (toNat mulN)

@[logic] def bcoin : Bool := true <|> false

/-! ## T7a: a noncanonical `OfNat` -/

/-- `2` means three. -/
instance : OfNat N 2 := ⟨.succ (.succ (.succ .zero))⟩

/--
error: logic: numeric literals are not supported yet (they need native numbers, D9)
-/
#guard_msgs in @[logic] def lit : N := 2

/-! ## T7b: a local, non-default `Mul` -/

/-- The global default on `Bool`: conjunction. -/
instance andMul : Mul Bool := ⟨(· && ·)⟩

@[logic] def mDefault : Bool := let a := bcoin; a * true
#guard answersAre (mDefault.L 4 []) [true, false]

section
/-- A local instance, preferred where it is in scope: disjunction. -/
local instance (priority := high) orMul : Mul Bool := ⟨(· || ·)⟩

@[logic] def mLocal : Bool := let a := bcoin; a * true
-- The answers follow the local instance: `true || true`, `false || true`.
#guard answersAre (mLocal.L 4 []) [true, true]
end

/-- The same instance, outside its scope, passed explicitly. -/
@[instance_reducible] def orMul' : Mul Bool := ⟨(· || ·)⟩

/--
error: logic: `HMul.hMul` is called rigidly (tier 2), but its instance argument
  instHMul
is not the one generated code would find:
  instHMul
-/
#guard_msgs in
@[logic] def mExplicit : Bool := let a := bcoin; @HMul.hMul _ _ _ (@instHMul _ orMul') a true

/-! ## T7c: a `BEq` that disagrees with `=` -/

namespace Parity
/-- Equality modulo two. -/
scoped instance parityBEq : BEq N := ⟨fun a b => toNat a % 2 == toNat b % 2⟩
end Parity

section
open Parity

@[logic] def zeroOrOne : N := .zero <|> .succ .zero

/-- `coin == 2`: `0 == 2` is `true` modulo two, `1 == 2` is `false`. -/
@[logic] def beqTwo : Bool := let c := zeroOrOne; c == .succ (.succ .zero)
#guard answersAre (beqTwo.L 4 []) [true, false]
end

-- With the derived `BEq` (from `DecidableEq`), equality: both `false`.
@[logic] def beqTwoEq : Bool := let c := zeroOrOne; c == .succ (.succ .zero)
#guard answersAre (beqTwoEq.L 4 []) [false, false]

/-! ## T7d: two instances that unfold to the same term -/

/-- An anonymous instance with the same field as the global `HMul N N N` of `Rigid`. -/
@[logic] def mulSame : N :=
  @HMul.hMul N N N ⟨mulN⟩ (.succ (.succ .zero)) (.succ (.succ .zero))
#guard answersAre (mulSame.L 4) [n 4]

end Cleap.Tests.RigidInstances
