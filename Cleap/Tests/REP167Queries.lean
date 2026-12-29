import Cleap
import Cleap.Std.Peano

/-!
# Cleap.Tests.REP167Queries: more definitions that call themselves, for the reader (step REP167)

doc/TASK-LEAN-AFTER-1379.md, "REP167". Only queries. `Cleap/Tests/REP167Client.lean` imports them and reads them.
-/

namespace Cleap.Tests.REP167Queries

open Cleap.Std (N)

/-- **Two bits that change places**, with the number between them. Each step draws two bits, at two places. The self-call gets the
second argument first, and a draw. -/
@[logic] def swap (a : Bool) (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => (match a with | true => b | false => a)
  | .succ k => let x : Bool := free; let y : Bool := free; ((match y with | true => x | false => b) &> swap b k x)

/-- **Arguments that aren't variables**: a match, and a known bit. The self-call gets the first one, and another definition gets
both. -/
@[logic] def flipIf (a b : Bool) : Bool :=
  let c : Bool := (match b with | true => false | false => true); (match a with | true => c | false => b)
@[logic] def feed (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; let r : Bool := feed k (match x with | true => b | false => false)
    flipIf (match r with | true => x | false => b) true

/-- No bit as an argument. Each step has a draw of its own, and the match puts its value into the self-call's guard. -/
@[logic] def alone (n : N) : Bool :=
  match n with
  | .zero => true
  | .succ k => let x : Bool := free; let r : Bool := alone k; (match x with | true => (x &> r) | false => x)

/-- An unknown number, and known ones. -/
@[logic] def anySwap : Bool := let n : N := free; swap true n true
@[logic] def anyAlone : Bool := let n : N := free; alone n
@[logic] def feedTwo : Bool := let b : Bool := free; (match feed (.succ (.succ .zero)) b with | true => true | false => false)

/-! ### Outside the fragment -/

/-- **A second number**, which the self-call passes on unchanged. -/
@[logic] def idle (n m : N) (b : Bool) : Bool := match n with | .zero => b | .succ k => idle k m b
/-- A step of two. -/
@[logic] def leap (n : N) (b : Bool) : Bool := match n with | .zero => b | .succ .zero => true | .succ (.succ k) => leap k b
/-- An equality. -/
@[logic] def equal (n : N) (b : Bool) : Bool :=
  match n with | .zero => b | .succ k => let x : Bool := free; ((x =:= b) &> equal k x)
/-- A called definition that begins with a match on its parameter. The generator makes it one match with a body of its own. -/
@[logic] def direct (a b : Bool) : Bool := match a with | true => b | false => false
@[logic] def calling (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; (x &> direct b (calling k b))
/-- No draw at all. -/
@[logic] def quiet (n : N) (b : Bool) : Bool := match n with | .zero => b | .succ k => quiet k b
/-- Another recursion inside. -/
@[logic] def nested (n : N) (b : Bool) : Bool := match n with | .zero => b | .succ k => (alone k &> nested k b)

end Cleap.Tests.REP167Queries
