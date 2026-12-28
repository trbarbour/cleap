import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair

/-!
# Cleap.Tests.LU5Tests: where a choice ends the guards before it, and that both repairs mean what the message says (step LU5)

doc/reports/REPORT-LU5.md. The first half has the warning as every user gets it. In the second half it is switched off, and `guards_of` reports the guards alone. The pinned positions count lines from the line of the command.
-/

open Lean Elab Command
open Cleap.Std (N)
open Cleap.Meta.ChoiceScope

namespace Cleap.Tests.LU5Tests

/-! ## Step LU3's two queries: with the brackets that were meant, and without -/

#guard_msgs (positions := true) in
@[logic] def tight : N :=
  let need : N := free; let ma : N := free; let mb : N := free; let a : N := free; let b : N := free
  atom!(a ≤ ma) &> atom!(b ≤ mb) &> atom!(need ≤ a + b) &> ((atom!(1 ≤ a) &> b) <|> (atom!(4 ≤ b) &> b))

/--
@ +3:77...80
warning: these guards hold only for the alternative on the left of this `<|>`: `atom!(a ≤ ma)`, `atom!(b ≤ mb)`, `atom!(need ≤ a + b)`, `atom!(1 ≤ a)`
`<|>` binds more loosely than `&>`, so `g &> x <|> y` means `(g &> x) <|> y`.
• If one of them is meant for the other alternatives too, open a bracket after it, and give an alternative with guards of its own brackets too: `g &> ((h &> x) <|> y)`.
• If not, write brackets around each guarded alternative: `(g &> x) <|> y`.
Either way this message goes away.

Note: This linter can be disabled with `set_option linter.cleap.choiceScope false`
-/
#guard_msgs (positions := true) in
@[logic] def loose : N :=
  let need : N := free; let ma : N := free; let mb : N := free; let a : N := free; let b : N := free
  atom!(a ≤ ma) &> atom!(b ≤ mb) &> atom!(need ≤ a + b) &> atom!(1 ≤ a) &> b <|> atom!(4 ≤ b) &> b

/-! **The second repair is the same definition**, bracket for bracket. -/

#guard_msgs (positions := true) in
@[logic] def looseMeant : N :=
  let need : N := free; let ma : N := free; let mb : N := free; let a : N := free; let b : N := free
  (atom!(a ≤ ma) &> atom!(b ≤ mb) &> atom!(need ≤ a + b) &> atom!(1 ≤ a) &> b) <|> (atom!(4 ≤ b) &> b)

example : LogicSkel.Cleap.Tests.LU5Tests.loose = LogicSkel.Cleap.Tests.LU5Tests.looseMeant := rfl

/-! **The first repair puts the guards on both alternatives**, as the graphs say: `b ≤ 2` stands before the choice, or only in its first part. -/

set_option linter.cleap.choiceScope false in
@[logic] def shared : N := let b : N := free; atom!(b ≤ 2) &> (atom!(1 ≤ b) &> b <|> atom!(4 ≤ b) &> b)
set_option linter.cleap.choiceScope false in
@[logic] def notShared : N := let b : N := free; atom!(b ≤ 2) &> atom!(1 ≤ b) &> b <|> atom!(4 ≤ b) &> b
#guard_msgs (drop info) in
#logic_graph shared
#guard_msgs (drop info) in
#logic_graph notShared
/--
info: Cleap.Tests.LU5Tests.shared.graph_iff (v : Source.Val Source.Ty.nat) :
  Bridge.Graph.selGraph shared.sel shared.body () v ↔
    ∃ b, b ≤ 2 ∧ (1 ≤ b ∧ v = Source.Val.ofNat b ∨ 4 ≤ b ∧ v = Source.Val.ofNat b)
-/
#guard_msgs in
#check shared.graph_iff
/--
info: Cleap.Tests.LU5Tests.notShared.graph_iff (v : Source.Val Source.Ty.nat) :
  Bridge.Graph.selGraph notShared.sel notShared.body () v ↔
    ∃ b, b ≤ 2 ∧ 1 ≤ b ∧ v = Source.Val.ofNat b ∨ 4 ≤ b ∧ v = Source.Val.ofNat b
-/
#guard_msgs in
#check notShared.graph_iff

/-! ## Silent: brackets of either kind, and no guard before the choice -/

#guard_msgs (positions := true) in
@[logic] def quiet₁ (x y : N) : N := x <|> y
#guard_msgs (positions := true) in
@[logic] def quiet₂ (x y : N) : N := x <|> atom!(1 ≤ y) &> y
#guard_msgs (positions := true) in
@[logic] def quiet₃ (x y : N) : N := atom!(1 ≤ x) &> (x <|> y)
#guard_msgs (positions := true) in
@[logic] def quiet₄ (x y : N) : N := (atom!(1 ≤ x) &> x) <|> (atom!(1 ≤ y) &> y) <|> x

/-! ## The switch, and a `mutual` block -/

#guard_msgs (positions := true) in
set_option linter.cleap.choiceScope false in
@[logic] def off₁ (x y : N) : N := atom!(1 ≤ x) &> x <|> y
#guard_msgs (positions := true) in
set_option linter.all false in
@[logic] def off₂ (x y : N) : N := atom!(1 ≤ x) &> x <|> y

/--
@ +4:44...47
warning: this guard holds only for the alternative on the left of this `<|>`: `atom!(1 ≤ y)`
`<|>` binds more loosely than `&>`, so `g &> x <|> y` means `(g &> x) <|> y`.
• If it is meant for the other alternatives too, open a bracket after it, and give an alternative with guards of its own brackets too: `g &> ((h &> x) <|> y)`.
• If not, write brackets around each guarded alternative: `(g &> x) <|> y`.
Either way this message goes away.

Note: This linter can be disabled with `set_option linter.cleap.choiceScope false`
-/
#guard_msgs (positions := true) in
mutual
@[logic] def left : N → N → N
  | .zero, y => y
  | .succ x, y => atom!(1 ≤ y) &> right x y <|> y
@[logic] def right : N → N → N
  | .zero, y => y
  | .succ x, y => (atom!(1 ≤ y) &> left x y) <|> y
end

/-! ## The guards alone

From here on the warning is off, and its words aren't repeated. -/

set_option linter.cleap.choiceScope false

/-- The guards of each place, and then the definition as it is. -/
elab "guards_of " c:command : command => do
  for b in boundaries ``Logic.Surface.ensureStx c do logInfoAt b.token m!"{listed (b.guards.map written)}"
  elabCommand c

/-! Without the inner brackets the alternatives of `shared` are a row like any other: `1 ≤ b` holds in the first one only. -/

/--
@ +1:84...87
info: `atom!(1 ≤ b)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def sharedOnce (b : N) : N := atom!(b ≤ 2) &> (atom!(1 ≤ b) &> b <|> atom!(4 ≤ b) &> b)
#guard_msgs (positions := true) in
guards_of @[logic] def sharedBoth (b : N) : N := atom!(b ≤ 2) &> ((atom!(1 ≤ b) &> b) <|> (atom!(4 ≤ b) &> b))

/-! ## Rows of three: one report, at the first place -/

/--
@ +1:65...68
info: `atom!(1 ≤ x)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def row₁ (x y z : N) : N := atom!(1 ≤ x) &> x <|> y <|> z
/--
@ +1:65...68
info: `atom!(1 ≤ x)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def row₂ (x y z : N) : N := atom!(1 ≤ x) &> x <|> atom!(1 ≤ y) &> y <|> z
/--
@ +1:71...74
info: `atom!(1 ≤ y)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def row₃ (x y z : N) : N := x <|> atom!(1 ≤ y) &> y <|> z

/-! ## Nested: the message names the inner guard and not the outer one -/

/--
@ +1:83...86
info: `atom!(1 ≤ x)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def nested₁ (x y : N) : N := atom!(2 ≤ x) &> (atom!(1 ≤ x) &> x <|> y)
/--
@ +1:101...104
info: `atom!(z ≤ x)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def nested₂ (x y : N) : N := atom!(2 ≤ x) &> let z : N := free; atom!(z ≤ x) &> z <|> y
/--
@ +1:67...70
info: `atom!(2 ≤ x)`
---
@ +1:97...100
info: `atom!(1 ≤ y)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def nested₃ (x y : N) : N := (atom!(2 ≤ x) &> x <|> y) <|> (atom!(1 ≤ y) &> y <|> x)

/-! ## In a `match` and in an argument, and with `=:=` -/

/--
@ +3:33...36
info: `atom!(1 ≤ y)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def inMatch (x y : N) : N := match x with
  | .zero => y
  | .succ z => atom!(1 ≤ y) &> z <|> y
/--
@ +1:72...75
info: `x =:= y`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def inArgument (x y : N) : N := N.succ (x =:= y &> x <|> y)

/-! ## Comments, also with brackets in them, move nothing and aren't quoted -/

/--
@ +6:2...5
info: `atom!(1 ≤ x)`, `atom!(x ≤ 3)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def commented (x y : N) : N :=
  atom!(1 ≤ x) /- ( not a bracket -/ &> -- one hour at least
  atom!(x ≤ /- at most -/ 3) &>
  x -- the first
  /- <|> not this one -/
  <|> y

/-! ## Many guards are cut short -/

/--
@ +1:127...130
info: `atom!(1 ≤ x)`, `atom!(2 ≤ x)`, … (2 more), `atom!(5 ≤ x)`
-/
#guard_msgs (positions := true) in
guards_of @[logic] def many (x y : N) : N := atom!(1 ≤ x) &> atom!(2 ≤ x) &> atom!(3 ≤ x) &> atom!(4 ≤ x) &> atom!(5 ≤ x) &> x <|> y

/-! ## Ordinary Lean code -/

#guard_msgs (positions := true) in
guards_of def plain (x y : Option Nat) : Option Nat := x <|> y

end Cleap.Tests.LU5Tests
