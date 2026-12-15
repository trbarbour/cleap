import Cleap.Tests.Basic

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

end Cleap.Tests.Witness
