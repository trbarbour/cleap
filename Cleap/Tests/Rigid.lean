import Cleap.Tests.Constraints
import Cleap.Tests.Sharing
open Cleap.Std (N)

/-!
# Cleap.Tests.Rigid: tier 2 calls from logic code (TASK-3i I7, J5)

A call of a function with no lift is emitted inline as `KicsLean.rigid1/2/3 f lvl x …`: the
arguments are made known (a hole is narrowed, at fuel `lvl`), `f` runs unchanged on plain
values, and the result is embedded (`Cleap/Meta/Lift.lean`, `liftRigid`). `Known` comes by
transport for connected types, and `KicsLean.Embed` is the generated `T.L.embed`
(`Cleap/Meta/Connect.lean`).

* RK1: a well-founded function on known arguments.
* RK2: `let x := coin; mul x x` gives equal factors only; `mul coin coin` all four.
* RK3: a free argument: the rigid call finds the answer but stays cut at every fuel, where the
  tier 1 version is exhaustive (K5, K7; REVIEW-3Y-2D-T2 section 5.2).
* RK4: a rigid call inside a closure, behind a logic alias, and behind a local alias (a
  call with a missing argument).
* RK5: a tier 1 function applied to a rigid result (K10).
* RK7: implicit and instance arguments: the ones generated code finds run; others are
  refused, not replaced (an instance other than the default, an implicit value the types
  don't determine).
* RK6: refusals: more than three value arguments, and a type that isn't connected. A proof
  argument, once refused, is now a checked precondition (TASK-E1 E1.5).
-/

namespace Cleap.Tests.Rigid

open Cleap.Tests

@[logic] def coin : N := .zero <|> .succ .zero

/-- Plain numbers, for the rigid functions' bodies. -/
def toNat : N → Nat
  | .zero => 0
  | .succ m => toNat m + 1

/-- RK1's function: Euclid's algorithm on `Nat` (well-founded), on Peano values. -/
def gcdN (a b : N) : N := n (Nat.gcd (toNat a) (toNat b))

def mulN (a b : N) : N := n (toNat a * toNat b)

/-- A plain `add`, declared tier 2. -/
def addR : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (addR x y)

attribute [logic_rigid] addR

@[logic] def four : N := .succ (.succ (.succ (.succ .zero)))
@[logic] def six : N := .succ (.succ four)

/-! ## RK1 -/

@[logic] def g46 : N := gcdN four six
#guard answersAre (g46.L 4) [n 2]

/-! ## RK2 -/

@[logic] def square : N := let x := coin; mulN x x
#guard answersAre (square.L 4 []) [n 0, n 1]

@[logic] def product : N := mulN coin coin
#guard answersAre (product.L 4 []) [n 0, n 0, n 0, n 1]

/-! ## RK3: free arguments, rigid against tier 1 -/

/-- `x + y =:= 2` with the rigid `addR`. -/
@[logic] def sumR : N :=
  let x : N := free
  let y : N := free
  (addR x y =:= .succ (.succ .zero)) &> x

/-- The same with the tier 1 `add`. -/
@[logic] def sumT : N :=
  let x : N := free
  let y : N := free
  (Cleap.Std.add x y =:= .succ (.succ .zero)) &> x

/-- Per fuel: (answers, exhaustive). -/
def profile (P : KicsLean.Program N.L) : List (Nat × Bool) :=
  [1, 2, 3, 4, 5].map fun k =>
    let r := KicsLean.searchAt P k
    (r.answers.length, r.flags.exhaustive)

-- The rigid lift enumerates the input grid before adding: cut at every fuel.
#guard profile sumR.L = [(0, false), (1, false), (3, false), (3, false), (3, false)]
-- The tier 1 lift rules out larger inputs from the equation's structure.
#guard profile sumT.L = [(1, false), (2, false), (3, true), (3, true), (3, true)]
-- Both find the same three values.
#guard Constraints.values (KicsLean.searchAt sumR.L 4) = [some (n 0), some (n 1), some (n 2)]

/-! ## RK4: closures and aliases -/

@[logic] def inClosure : N := let f := fun y => addR y .zero; f coin
#guard answersAre (inClosure.L 4 []) [n 0, n 1]

@[logic] def addA (a b : N) : N := addR a b
@[logic] def viaAlias : N := addA coin coin
#guard answersAre (viaAlias.L 4 []) [n 0, n 1, n 1, n 2]

@[logic] def viaLocal : N × N := let g := addR coin; (g .zero, g .zero)
#guard answersAre (viaLocal.L 4 []) [(n 0, n 0), (n 1, n 1)]

/-! ## RK5: tier 1 on a rigid result -/

@[logic] def onRigid : N := Cleap.Std.add (addR coin .zero) (.succ .zero)
#guard answersAre (onRigid.L 4 []) [n 1, n 2]

/-! ## RK6: refusals -/

def predN (a : N) (_h : a ≠ .zero) : N := match a with
  | .zero => .zero
  | .succ m => m

/-- Once refused here; since TASK-E1 E1.5 a decidable precondition is checked at run time
(`rigidDec`) and the source proof is erased. See `Cleap/Tests/Precondition.lean` (T6). -/
@[logic] def usePred : N := predN (.succ .zero) (fun h => N.noConfusion h)
#guard answersAre (usePred.L 4) [n 0]

def add4 (a b c d : N) : N := addR a (addR b (addR c d))

/--
error: logic: `Cleap.Tests.Rigid.add4` is called rigidly (tier 2), but it has 4 value arguments (at most 3)
-/
#guard_msgs in @[logic] def use4 : N := add4 coin coin coin coin

def lenN (xs : List N) : N := n xs.length

/--
error: logic: `Cleap.Tests.Rigid.lenN` is called rigidly (tier 2), but an argument type is not connected to the runtime (J1):
  List N
-/
#guard_msgs in @[logic] def useLen : N := lenN [coin]

/-! ## RK7: instance arguments are kept, or the call is refused

The generated call re-elaborates `f`'s instance arguments. A call with the default instance
runs; a call with another instance is refused rather than silently running the default. -/

instance : HMul N N N := ⟨mulN⟩

/-- Another multiplication: always zero. -/
@[instance_reducible] def zeroMul : HMul N N N := ⟨fun _ _ => .zero⟩

@[logic] def mulDefault : N := (.succ (.succ .zero) : N) * (.succ (.succ .zero) : N)
#guard answersAre (mulDefault.L 4) [n 4]

/--
error: logic: `HMul.hMul` is called rigidly (tier 2), but its instance argument
  zeroMul
is not the one generated code would find:
  instHMulN
-/
#guard_msgs in
@[logic] def mulOther : N := @HMul.hMul N N N zeroMul (.succ .zero) (.succ .zero)

/-- An implicit value argument that the argument and result types don't determine. -/
def pickI {b : Bool} (x : N) : N := if b then x else .zero

/--
error: logic: `Cleap.Tests.Rigid.pickI` is called rigidly (tier 2), but its implicit argument
  false
is not determined by the argument and result types, and generated code can't name it
-/
#guard_msgs in
@[logic] def pickOther : N := pickI (b := false) (.succ .zero)

end Cleap.Tests.Rigid
