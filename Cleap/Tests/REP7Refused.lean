import Cleap.Bridge.REP7Read
import Cleap.Tests.REP7Read
import Cleap.Tests.Q16

/-!
# Cleap.Tests.REP7Refused: what the reader of written definitions refuses, and its limits (step REP7)

doc/TASK-LEAN-AFTER-451.md, REP7, item 3; `Cleap/Bridge/REP7Read.lean`. Each refusal names the place and the reason, and
leaves nothing behind. Many of these programs are good logic definitions. They are outside the written language,
and the reader doesn't guess what they mean from what Lean makes of them.
-/

namespace Cleap.Tests.REP7Refused

open Cleap.Trace Cleap.Tests.TraceCount

/-! ## Outside the language -/

/-- error: #logic_written: not read: a term of the kind `Lean.Parser.Term.app` isn't in the written language -/
#guard_msgs in
#logic_written
@[logic] def pickR : Bool := false <|> true
@[logic] def r1 : Bool × Bool := (fun r => (r, r)) pickR
#logic_written_end

/-- error: #logic_written: not read: a term of the kind `Lean.Parser.Term.match` isn't in the written language -/
#guard_msgs in
#logic_written
@[logic] def r2 : Bool := match (false <|> true) with | true => false | false => true
#logic_written_end

/-- error: #logic_written: not read: an argument of the definition isn't in the written language -/
#guard_msgs in
#logic_written
@[logic] def r3 (y : Bool) : Bool × Bool := (y, y)
#logic_written_end

/-- error: #logic_written: not read: a type on a `let` isn't in the written language -/
#guard_msgs in
#logic_written
@[logic] def r4 : Bool := let x : Bool := true; x
#logic_written_end

/-- error: #logic_written: not read: a term of the kind `Lean.Parser.Term.have` isn't in the written language -/
#guard_msgs in
#logic_written
@[logic] def r5 : Bool := have x := true; x
#logic_written_end

/-- error: #logic_written: not read: only pairs are read; write a longer tuple as nested pairs -/
#guard_msgs in
#logic_written
@[logic] def r6 : Bool × Bool × Bool := (true, false, true)
#logic_written_end

/-- error: #logic_written: not read: a term of the kind `Lean.Parser.Term.proj` isn't in the written language -/
#guard_msgs in
#logic_written
@[logic] def r7 : Bool := (true, false).1
#logic_written_end

/-- error: #logic_written: not read: only a name of one part is read -/
#guard_msgs in
#logic_written
@[logic] def r8 : Bool := Bool.true
#logic_written_end

/-- error: #logic_written: not read: `true` can't be bound: it is read as a value -/
#guard_msgs in
#logic_written
@[logic] def r9 : Bool := let true := false; true
#logic_written_end

/-- error: #logic_written: not read: a type of the kind `ident` isn't in the written language -/
#guard_msgs in
#logic_written
@[logic] def r10 : Nat := 0
#logic_written_end

/-- error: #logic_written: not read: only definitions marked `@[logic]` are read -/
#guard_msgs in
#logic_written
def r11 : Bool := true
#logic_written_end

/-- error: #logic_written: not read: only `@[logic]` alone is read -/
#guard_msgs in
#logic_written
@[logic, simp] def r12 : Bool := true
#logic_written_end

/-- error: #logic_written: not read: there is no declaration in the block -/
#guard_msgs in
#logic_written
#logic_written_end

/-! ## Names and types -/

/-- error: #logic_written: not read: no `let` and no earlier declaration of the block has the name `pick` -/
#guard_msgs in
#logic_written
@[logic] def n1 : Bool × Bool := (pick, pick)
#logic_written_end

/-- error: #logic_written: not read: no `let` and no earlier declaration of the block has the name `x` -/
#guard_msgs in
#logic_written
@[logic] def n2 : Bool := let x := x; x
#logic_written_end

/-- error: #logic_written: not read: the operands of the choice at byte 5 of its body have different types -/
#guard_msgs in
#logic_written
@[logic] def n3 : Bool := true <|> (true, true)
#logic_written_end

/-- error: #logic_written: not read: the body of `n4` isn't of the type that is written -/
#guard_msgs in
#logic_written
@[logic] def n4 : Bool := (true, true)
#logic_written_end

/-! ## Syntax with several readings, or with another meaning -/

section Ambiguous
/-- A second notation for the text of a pair: Lean then parses `(a, b)` in two ways. -/
local syntax (name := otherPair) "(" term ", " term ")" : term

/-- error: #logic_written: not read: Lean reads this term in several ways -/
#guard_msgs in
#logic_written
@[logic] def a1 : Bool × Bool := (true, false)
#logic_written_end
end Ambiguous

section Changed
/-- The same syntax, and a pair that is the other way round. **The reader can't see that**, since it knows the syntax
alone. The declared body shows it. -/
local macro_rules
  | `(($a, $b)) => `(Prod.mk $b $a)

/--
error: #logic_written: refused: Lean gave the text of `a2` another meaning. The text has the value `true`, and the declared body is
  (false, true)
A macro or another declaration of the same name can do that
-/
#guard_msgs in
#logic_written
@[logic] def a2 : Bool × Bool := (true, false)
#logic_written_end
end Changed

section Macro
/-- A block that a macro writes: its tokens aren't in the file. -/
local macro "written_by_macro" : command => `(command|
  #logic_written
  @[logic] def a3 : Bool := true
  #logic_written_end)

/-- error: #logic_written: not read: some of this isn't written in the file: a macro made it -/
#guard_msgs in
written_by_macro
end Macro

/-! ## What a refusal leaves, and a name that is taken -/

-- Nothing of the blocks above is there: neither texts nor definitions.
run_cmd do
  for x in [`pickR, `r1, `r2, `n1, `a1, `a2, `a3] do
    let n := `Cleap.Tests.REP7Refused ++ x
    for m in [n ++ `L, n ++ `written, `LogicSkel ++ n] do
      if (← Lean.getEnv).contains m then throwError "{m} was left behind"

/-! ## The boundary: a redex

Lean keeps a written redex (`Cleap/Tests/Q16.lean`), and the generator shares its argument. To the reader it is an
application, so there is no text to compare with, whatever the lift is. -/

@[logic] def pickB : Bool := false <|> true
@[logic] def redex : Bool × Bool := (fun r => (r, r)) pickB
@[logic] def called : Bool × Bool := (pickB, pickB)

/-- The lift is that of the shared call, and not that of the two calls. -/
example : redex.L = REP7Read.wOnce.L := rfl
example : called.L = REP7Read.wBoth.L := rfl
example (n : Nat) : Follows (Own.outputs Bits) (redex.L n KicsLean.Supply.root) REP7Read.wOnce.written.source n :=
  follows_of_eq _ n rfl

/-! ### Over a recursive call

`viaRedex`, `viaLet` and `twoCalls` of `Cleap/Tests/Q16.lean` differ in the same way over a recursion. They take an
argument and use `match`, so the reader refuses them, and what tells them apart is still their answers. -/

/-- error: #logic_written: not read: a type of the kind `Lean.Parser.Term.arrow` isn't in the written language -/
#guard_msgs in
#logic_written
@[logic] def viaRedexB : Bool → Bool := fun b => (fun r => r) b
#logic_written_end

open Cleap.Tests Cleap.Tests.Sharing Cleap.Tests.Q16 in
#guard answersAre (viaRedex.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2] &&
  answersAre (viaLet.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2] &&
  answersAre (twoCalls.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 1, n 1, n 2]

end Cleap.Tests.REP7Refused
