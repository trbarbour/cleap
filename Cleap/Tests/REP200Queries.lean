import Cleap
import Cleap.Std.Bool
import Cleap.Std.Peano
import Cleap.Tests.REP178Queries

/-!
# Cleap.Tests.REP200Queries: recursive callers of joined matches (step REP200)

doc/TASK-LEAN-AFTER-1570.md, "REP200". Only queries. `Cleap/Tests/REP200Client.lean` imports them and reads them. The called definitions are those
of step REP178.
-/

namespace Cleap.Tests.REP200Queries

open Cleap.Std (N)
open Cleap.Tests.REP178Queries

/-- **A pair that is there**: the called definition opens it, and matches on both components, each in a match of its own. -/
@[logic] def pairDeep (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; (x &> branch (b, pairDeep k b))
/-- **The wrong component**: the same with the components exchanged. -/
@[logic] def pairSwapped (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; (x &> branch (pairSwapped k b, b))
/-- The called definition has a `let` in front of its match. -/
@[logic] def pairLead (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; (x &> leadBranch (b, pairLead k b))
/-- A pair in a pair, with a draw and a known bit in it. -/
@[logic] def pairThree (a : Bool) (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => deep a b
  | .succ k => let x : Bool := free; threefold (((match x with | true => a | false => b), true), pairThree x k b)

/-! ### Outside the fragment -/

/-- **An unknown pair.** -/
@[logic] def pairUnknown (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let p : Bool × Bool := free; (branch p &> pairUnknown k b)
/-- The same as the argument itself. -/
@[logic] def pairDrawn (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => (branch free &> pairDrawn k b)
/-- The called definition calls another one in a branch. -/
@[logic] def callsOther (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; (x &> other (b, callsOther k b))
/-- The called definition reads a number. -/
@[logic] def callsNumber (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; (x &> number .zero &> callsNumber k b)

end Cleap.Tests.REP200Queries
