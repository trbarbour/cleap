import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M219Reply

/-!
# Cleap.Tests.M219Tests: queries with a `match` on a `Bool` unknown (step M219)

doc/TASK-LEAN-AFTER-1635.md M219; doc/reports/REPORT-M219.md. After a changed input the query is asked again with the number that the reply names.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge
open Cleap.Bridge.M219Split

namespace Cleap.Tests.M219Tests

/-! ## Two matches on one unknown

A long shift has three hours of work and a break of one, a short one has one and no break. So 2 and 3 are never results. -/

@[logic] def shift (hours : N) : N :=
  let long : Bool := free
  let work : N := (match long with | true => .succ (.succ (.succ .zero)) | false => .succ .zero)
  atom!(work ≤ hours) &> Cleap.Std.add work (match long with | true => .succ .zero | false => .zero)

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 4 ≤ 1
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
hours, for the result 4: exactly 1 more is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 2 is the query with long = false
here alternative 2 of 2 is the query with long = true
-/
#guard_msgs in
#m219_find (changing := hours) shift 2 for 4

/--
info: has a result: 4, by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 2 is the query with long = false
here alternative 2 of 2 is the query with long = true
-/
#guard_msgs in
#m219_find shift 3 for 4

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 2 ≤ 1
alternative 2 of 2, since these can't hold together:
  the requested value: 4 ≤ 2
hours, for the result 2: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 2 is the query with long = false
here alternative 2 of 2 is the query with long = true
-/
#guard_msgs in
#m219_find (changing := hours) shift 5 for 2

/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 3 ≤ 0
hours: exactly 1 more is enough (1), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 2 is the query with long = false
here alternative 2 of 2 is the query with long = true
-/
#guard_msgs in
#m219_find (changing := hours) shift 0

/-! ## The control: an unknown for each `match`

The same query, where the break is drawn by itself. Then 2 is a result. So a reading that drew the unknown again for each `match` would answer this differently. -/

@[logic] def drawnTwice (hours : N) : N :=
  let long : Bool := free
  let rest : Bool := free
  let work : N := (match long with | true => .succ (.succ (.succ .zero)) | false => .succ .zero)
  atom!(work ≤ hours) &> Cleap.Std.add work (match rest with | true => .succ .zero | false => .zero)

/--
info: has a result: 2, by alternative 2 of 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 4 is the query with long = false and rest = false
here alternative 2 of 4 is the query with long = false and rest = true
here alternative 3 of 4 is the query with long = true and rest = false
here alternative 4 of 4 is the query with long = true and rest = true
-/
#guard_msgs in
#m219_find drawnTwice 5 for 2

/-- 0 or 2, and never 1. -/
def once : Tm [] .nat :=
  .let_ .free (.caseBit (.var .here) (.caseBit (.var .here) .nzero (.succ .nzero)) (.succ (.succ .nzero)))

/-- Each `match` draws its own. -/
def twice : Tm [] .nat :=
  .let_ (a := .bit) .free (.caseBit (.choice .zero .one) (.caseBit (.choice .zero .one) .nzero (.succ .nzero)) (.succ (.succ .nzero)))

theorem twice_one : Derives .nil twice (.succ .nzero) :=
  Derives.let_iff.mpr ⟨.bot, .bot, .caseZero (.choiceL .zero) (.caseOne (.choiceR .one) (.succ .nzero))⟩

theorem once_one : ¬ Derives .nil once (.succ .nzero) := fun h => by
  rw [← split_iff once (.succ .nzero)] at h
  obtain h | h := Derives.choice_iff.mp (show Derives .nil (.choice (.let_ .zero .nzero) (.let_ .one (.succ (.succ .nzero)))) _ from h)
  · obtain ⟨_, _, h⟩ := Derives.let_iff.mp h
    cases h
  · obtain ⟨_, _, h⟩ := Derives.let_iff.mp h
    cases h with | succ h => cases h

/-- **So there is no proof that the query with two draws is the query**, and the kernel would refuse a reply from it. -/
theorem not_same : ¬ M202Front.Same .nil once twice := fun h => once_one ((h _ (.succ .nzero)).mp twice_one)

/-! ## An unused branch, and an unknown that isn't looked at

The branch for `true` has no number that fits, and `spare` changes nothing. -/

@[logic] def unused (n : N) : N :=
  let _spare : Bool := free
  let full : Bool := free
  match full with
  | true => (atom!(n + 1 ≤ n) &> n)
  | false => .succ n

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 5 ≤ 3
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
n, for the result 5: exactly 2 more is enough (4), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 2 is the query with full = false
here alternative 2 of 2 is the query with full = true
-/
#guard_msgs in
#m219_find (changing := n) unused 2 for 5

/--
info: has a result: 5, by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 2 is the query with full = false
here alternative 2 of 2 is the query with full = true
-/
#guard_msgs in
#m219_find unused 4 for 5

/-! ## A name without a value

Where `long` holds and there are fewer than 3 hours, `work` has no value. The query doesn't use it there, so that does no harm. -/

@[logic] def idle (hours : N) : N :=
  let long : Bool := free
  let work : N := (match long with | true => (atom!(3 ≤ hours) &> hours) | false => .succ .zero)
  match long with
  | true => .zero
  | false => work

/--
info: has a result: 0, by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 2 is the query with long = false
here alternative 2 of 2 is the query with long = true
-/
#guard_msgs in
#m219_find idle 1 for 0

/-! ## Shadowing

The `b` of `x` is another one than the `b` outside. -/

@[logic] def hidden (n : N) : N :=
  let b : Bool := free
  let x : N := (let b : Bool := free; (match b with | true => n | false => .zero))
  atom!(1 ≤ n) &> Cleap.Std.add x (match b with | true => .succ (.succ .zero) | false => .zero)

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 4, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 4, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 3 of 4, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 4 of 4, since these can't hold together:
  guard 1: 1 ≤ 0
n, for the result 9: exactly 7 more is enough (7), by alternative 4 of 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 4 is the query with b = false and b#2 = false
here alternative 2 of 4 is the query with b = false and b#2 = true
here alternative 3 of 4 is the query with b = true and b#2 = false
here alternative 4 of 4 is the query with b = true and b#2 = true
-/
#guard_msgs in
#m219_find (changing := n) hidden 0 for 9

/--
info: has a result: 9, by alternative 4 of 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 4 is the query with b = false and b#2 = false
here alternative 2 of 4 is the query with b = false and b#2 = true
here alternative 3 of 4 is the query with b = true and b#2 = false
here alternative 4 of 4 is the query with b = true and b#2 = true
-/
#guard_msgs in
#m219_find hidden 7 for 9

/-! ## One alternative with a name of its own unknowns

The first alternative doesn't need `y`, so it has no cases. -/

@[logic] def team (hours : N) (extra : N) : N :=
  let x : N := free
  let y : N := (let long : Bool := free; let z : N := free; atom!(z ≤ hours) &> atom!(2 ≤ z) &> (match long with | true => Cleap.Std.add z z | false => .succ z))
  (atom!(x + 1 ≤ extra) &> x) <|> Cleap.Std.add y y

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: x ≤ 2
  the requested value: 16 ≤ x
alternative 2 of 3, since these can't hold together:
  guard 1: z ≤ 1
  guard 2: 2 ≤ z
alternative 3 of 3, since these can't hold together:
  guard 1: z ≤ 1
  guard 2: 2 ≤ z
hours, for the result 16: exactly 3 more is enough (4), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 3 is alternative 1 of the query
here alternative 2 of 3 is alternative 2 of the query with long = false
here alternative 3 of 3 is alternative 2 of the query with long = true
-/
#guard_msgs in
#m219_find (changing := hours) team 1 3 for 16

/--
info: has a result: 16, by alternative 3 of 3, with x = 0 and z = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 3 is alternative 1 of the query
here alternative 2 of 3 is alternative 2 of the query with long = false
here alternative 3 of 3 is alternative 2 of the query with long = true
-/
#guard_msgs in
#m219_find team 4 3 for 16

/-! ## A branch with more in it

A choice in a branch is two more alternatives. An unknown in a branch has no name here. -/

@[logic] def inner (n : N) : N :=
  let a : Bool := free
  match a with
  | true => (n <|> .succ n)
  | false => (let y : N := free; atom!(y ≤ 1) &> Cleap.Std.add y y)

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: unknown 1 ≤ 1
  the requested value: 7 ≤ 2·unknown 1
alternative 2 of 3, since these can't hold together:
  the requested value: 7 ≤ 5
alternative 3 of 3, since these can't hold together:
  the requested value: 7 ≤ 6
n, for the result 7: exactly 1 more is enough (6), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 3 is the query with a = false
here alternative 2 of 3 is the query with a = true
here alternative 3 of 3 is the query with a = true
-/
#guard_msgs in
#m219_find (changing := n) inner 5 for 7

/-! ## A name that matters only in a branch

`work` is used only where `open_` holds, so only that case has cases for `long`. -/

@[logic] def later (hours : N) : N :=
  let open_ : Bool := free
  let work : N := (let long : Bool := free; let x : N := free; atom!(x ≤ hours) &> (match long with | true => Cleap.Std.add x x | false => x))
  match open_ with
  | true => Cleap.Std.add work (match open_ with | true => .succ .zero | false => work)
  | false => .zero

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  the requested value: 7 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 1: x ≤ 2
  the requested value: 7 ≤ x + 1
alternative 3 of 3, since these can't hold together:
  guard 1: x ≤ 2
  the requested value: 7 ≤ 2·x + 1
hours, for the result 7: exactly 1 more is enough (3), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 3 is the query with open_ = false
here alternative 2 of 3 is the query with open_ = true and long = false
here alternative 3 of 3 is the query with open_ = true and long = true
-/
#guard_msgs in
#m219_find (changing := hours) later 2 for 7

/-! ## Eight alternatives, and a ninth

With a ninth nothing is split, and what the reading without cases says stays: the first alternative is excluded, or has the value. -/

@[logic] def eight (n : N) : N :=
  let a : Bool := free
  let b : Bool := free
  let c : Bool := free
  Cleap.Std.add (match a with | true => n | false => .zero) (Cleap.Std.add (match b with | true => n | false => .zero) (match c with | true => n | false => .zero))

@[logic] def nine (n : N) : N :=
  let a : Bool := free
  let b : Bool := free
  let c : Bool := free
  (atom!(n ≤ 3) &> n) <|>
    Cleap.Std.add (match a with | true => n | false => .zero) (Cleap.Std.add (match b with | true => n | false => .zero) (match c with | true => n | false => .zero))

example : (M219Reply.origins (source% eight)).length = 8 ∧ (M219Reply.origins (source% nine)).length = 9 := by decide +kernel

/--
info: has a result: 15, by alternative 8 of 8
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
here alternative 1 of 8 is the query with a = false and b = false and c = false
here alternative 2 of 8 is the query with a = false and b = false and c = true
here alternative 3 of 8 is the query with a = false and b = true and c = false
here alternative 4 of 8 is the query with a = false and b = true and c = true
here alternative 5 of 8 is the query with a = true and b = false and c = false
here alternative 6 of 8 is the query with a = true and b = false and c = true
here alternative 7 of 8 is the query with a = true and b = true and c = false
here alternative 8 of 8 is the query with a = true and b = true and c = true
-/
#guard_msgs in
#m219_find eight 5 for 15

/--
info: undecided by the fast search:
alternative 1 of 2 hasn't this value, since these can't hold together (checked by the kernel):
  guard 1: 2 ≤ 0
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
undecided: not every alternative is decided
-/
#guard_msgs in
#m219_find nine 5 for 5

/--
info: has a result: 3, by alternative 1 of 2
n: no change is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#m219_find (changing := n) nine 3 for 3

/--
info: undecided by the fast search:
alternative 1 of 2 hasn't this value, since these can't hold together (checked by the kernel):
  guard 1: 2 ≤ 0
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
undecided: not every alternative is decided
n, for the result 2: the fast search hasn't decided about 5 itself; whether more helps is undecided, since alternative 2 of 2 is open from 6 on (it isn't a plain list of guards with a sum as its result); 3 less is enough (2), by alternative 1 of 2; whether a smaller change is enough is undecided, since alternative 2 of 2 is open from 4 down to 3 (it isn't a plain list of guards with a sum as its result)
-/
#guard_msgs in
#m219_find (changing := n) nine 5 for 2

/-! ## A query without a `match` is read as before -/

example : M219Reply.origins (.let_ .free (.choice (.var .here) .nzero) : Tm [] .nat) = [(0, []), (1, [])] := by decide +kernel

/--
info: 'Cleap.Bridge.M219Split.split_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms split_iff
/--
info: 'Cleap.Bridge.M219Split.split_reading' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms split_reading
/--
info: 'Cleap.Bridge.M219Split.nearest' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms nearest
/--
info: 'Cleap.Bridge.M219Reply.origins_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M219Reply.origins_length
/--
info: 'Cleap.Tests.M219Tests.not_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms not_same

end Cleap.Tests.M219Tests
