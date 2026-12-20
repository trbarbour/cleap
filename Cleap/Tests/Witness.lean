import Cleap.Tests.Basic
open Cleap.Std (N)

/-!
# Cleap.Tests.Witness: ground-witness recipes (TASK-3i I8, J6, Q15)

The admissibility check of `free` (`Cleap/Meta/Admissible.lean`) computes, for each type
reachable from the variable's type, whether it has a finite ground value. It now also records
how: the first constructor whose fields are all inhabited, and a recipe for each field.
`#logic_witness T` follows the recipes to a value, declares `T.groundWitness : T` (checked by
the kernel) and shows it.

* W1: a single-constructor box.
* W2: a recursive type whose base constructor comes second.
* W3: a mutual pair with a base case in only one member.
* W4: a type with no finite ground value is refused, with the reason.
* W5: a type used by several fields is built once and `let`-bound, so a chain of types each
  with two fields of the previous one gives a value linear in the chain, not exponential
  (Codex review of PR 35).
* W6: a field of a universe-polymorphic type used at universe 1 gets its witness at universe 1
  (Codex review of PR 35).
-/

namespace Cleap.Tests.Witness

open Cleap.Tests

/-! ## W1: a box -/

structure Box where
  flag : Bool
  count : N

/-- info: Cleap.Tests.Witness.Box.groundWitness := { flag := false, count := N.zero } -/
#guard_msgs in #logic_witness Box

example : Box.groundWitness = ⟨false, .zero⟩ := rfl

/-! ## W2: the base constructor second -/

inductive Chain where
  | link (next : Chain) (b : Bool)
  | stop

/-- info: Cleap.Tests.Witness.Chain.groundWitness := Chain.stop -/
#guard_msgs in #logic_witness Chain

/-! ## W3: a mutual pair, base case in one member only -/

mutual
inductive Even where
  | succ (o : Odd)
inductive Odd where
  | one
  | succ (e : Even)
end

/-- info: Cleap.Tests.Witness.Even.groundWitness := Even.succ Odd.one -/
#guard_msgs in #logic_witness Even

/-- info: Cleap.Tests.Witness.Odd.groundWitness := Odd.one -/
#guard_msgs in #logic_witness Odd

/-! ## W4: no finite ground value -/

inductive Loop : Type where
  | again (l : Loop)

/-- error: logic: ground witness: `Loop` has no finite ground value -/
#guard_msgs in #logic_witness Loop

/-! ## W5: shared field types -/

structure D0 where
  b : Bool
structure D1 where
  (l r : D0)
structure D2 where
  (l r : D1)
structure D3 where
  (l r : D2)

/--
info: Cleap.Tests.Witness.D3.groundWitness := let w_0 := { b := false };
let w_1 := { l := w_0, r := w_0 };
let w_2 := { l := w_1, r := w_1 };
{ l := w_2, r := w_2 }
-/
#guard_msgs in #logic_witness D3

/-- Thirty levels: `2 ^ 30` leaves as a tree, thirty `let`s here. -/
inductive E0 where | e
structure E1 where (l r : E0)
structure E2 where (l r : E1)
structure E3 where (l r : E2)
structure E4 where (l r : E3)
structure E5 where (l r : E4)
structure E6 where (l r : E5)
structure E7 where (l r : E6)
structure E8 where (l r : E7)
structure E9 where (l r : E8)
structure E10 where (l r : E9)
structure E11 where (l r : E10)
structure E12 where (l r : E11)
structure E13 where (l r : E12)
structure E14 where (l r : E13)
structure E15 where (l r : E14)
structure E16 where (l r : E15)
structure E17 where (l r : E16)
structure E18 where (l r : E17)
structure E19 where (l r : E18)
structure E20 where (l r : E19)
structure E21 where (l r : E20)
structure E22 where (l r : E21)
structure E23 where (l r : E22)
structure E24 where (l r : E23)
structure E25 where (l r : E24)
structure E26 where (l r : E25)
structure E27 where (l r : E26)
structure E28 where (l r : E27)
structure E29 where (l r : E28)
structure E30 where (l r : E29)

-- The value is shown; only its declaration matters here.
#guard_msgs (drop info) in #logic_witness E30

example : E30.groundWitness.l.r.l.r.l = E30.groundWitness.r.l.r.l.r := rfl

/-! ## W6: universes of the reached types -/

universe u in
structure U where
  x : ULift.{u, 0} Bool

structure Wrap where
  w : U.{1}

/-- info: Cleap.Tests.Witness.Wrap.groundWitness := { w := { x := { down := false } } } -/
#guard_msgs in #logic_witness Wrap

end Cleap.Tests.Witness
