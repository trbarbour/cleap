import Cleap
import Cleap.Std.Peano

/-!
# Cleap.Tests.REP157Queries: definitions that call themselves on an unknown number (step REP157)

doc/TASK-LEAN-AFTER-1314.md, "REP157". Only queries. `Cleap/Tests/REP157Client.lean` imports them and has their texts.
-/

namespace Cleap.Tests.REP157Queries

open Cleap.Std (N)

/-- A definition with a draw of its own and **a match inside another match**. -/
@[logic] def veiled (a b : Bool) : Bool :=
  let y : Bool := free
  match (match a with | true => y | false => b) with
  | true => b
  | false => y

/-- **The self-call of the brief.** Each step draws `x`, which has three uses: `veiled` reads it, the self-call gets it, and it can
be the result. The draw in `veiled` is another one. The answer `r` is named before the match, because the library's pairing
doesn't model a self-call inside a match on something else. -/
@[logic] def walk (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; let r := walk k x; match veiled x b with
    | true => r
    | false => x

/-- **Two self-calls**, so their draws are independent. If the first one says `false`, there is no value. -/
@[logic] def both (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => let y : Bool := free; y
  | .succ k => ((both k b) &> (both k b))

/-- The same with one self-call, whose answer is used twice. -/
@[logic] def once (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => let y : Bool := free; y
  | .succ k => let r := once k b; (r &> r)

/-- A step that can fail before the self-call: its draw must be `true`. -/
@[logic] def gated (n : N) (b : Bool) : Bool :=
  match n with
  | .zero => b
  | .succ k => let x : Bool := free; (x &> gated k b)

/-- An unknown number. -/
@[logic] def anyWalk : Bool := let n : N := free; let b : Bool := free; walk n b
@[logic] def anyGated : Bool := let n : N := free; gated n true

/-- Known numbers. The last two look at the result, because the runtime can't count an answer that is still unknown. -/
@[logic] def walkTwo : Bool := let b : Bool := free; walk (.succ (.succ .zero)) b
@[logic] def bothOne : Bool := match both (.succ .zero) true with | true => true | false => false
@[logic] def onceOne : Bool := match once (.succ .zero) true with | true => true | false => false

end Cleap.Tests.REP157Queries
