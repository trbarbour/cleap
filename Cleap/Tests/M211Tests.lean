import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M211Tests: how an input has to change where names have unknowns of their own (steps M211 and M211A)

doc/TASK-LEAN-AFTER-1570.md M211; doc/reports/REPORT-M211.md, doc/reports/REPORT-M211A.md. After most replies the command is asked again with the number that it said, and with its neighbour.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Var Env Val)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M202Front (needs)
open Cleap.Bridge.M211Each (each)

namespace Cleap.Tests.M211Tests


/-! ## One name used twice

`y` is one number, so `y + y` is even, whatever `size` is. -/

/-- Twice a number from 3 to `size`. -/
@[logic] def twice : N :=
  let size : N := free
  let y : N := (let z : N := free; atom!(z ≤ size) &> atom!(3 ≤ z) &> z)
  Cleap.Std.add y y
#guard_msgs (drop info) in #logic_graph twice public size
#guard_msgs (drop info) in #logic_neg_table twice rules [guardAtom, letFree, alternatives, freeN]

/--
info: no result at this input, since these can't hold together:
  guard 1: z ≤ 1
  guard 2: 3 ≤ z
size: exactly 2 more is enough (3)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) twice.replyAny (Request.any (twice.input 1)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 6, with z = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.replyAny (Request.any (twice.input 3)) ⟨0, defaultSchedule, 2⟩

/--
info: no result at this input, since these can't hold together:
  guard 1: z ≤ 2
  guard 2: 3 ≤ z
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.replyAny (Request.any (twice.input 2)) ⟨0, defaultSchedule, 2⟩

/-! For one value, the nearest number is further. An odd one is never a result: two draws would give 7 = 3 + 4. -/

/--
info: this value is excluded, since these can't hold together:
  guard 1: z ≤ 1
  guard 2: 3 ≤ z
size, for the result 8: exactly 3 more is enough (4)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) twice.reply (Request.value (twice.input 1) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 8, with z = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 4) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since these can't hold together:
  guard 1: z ≤ 3
  the requested value: 8 ≤ 2·z
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 3) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since these can't hold together:
  the requested value: 2·z ≤ 7
  the requested value: 7 ≤ 2·z
size, for the result 7: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) twice.reply (Request.value (twice.input 5) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩

/-! ## Shadowing

The `z` of `y` hides the outer one, inside `y` only. -/

/-- An outer `z` from 5 to `size`, and another one, two below `size` at most. -/
@[logic] def hidden : N :=
  let size : N := free
  let z : N := free
  let y : N := (let z : N := free; atom!(z + 2 ≤ size) &> atom!(3 ≤ z) &> z)
  atom!(5 ≤ z) &> atom!(z ≤ size) &> Cleap.Std.add z y
#guard_msgs (drop info) in #logic_graph hidden public size
#guard_msgs (drop info) in #logic_neg_table hidden rules [guardAtom, letFree, alternatives, freeN]

/--
info: no result at this input, since these can't hold together:
  guard 1: z#2 ≤ 0
  guard 2: 3 ≤ z#2
size: exactly 3 more is enough (5)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) hidden.replyAny (Request.any (hidden.input 2)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 8, with z = 5 and z#2 = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.replyAny (Request.any (hidden.input 5)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since these can't hold together:
  guard 1: z#2 ≤ 0
  guard 2: 3 ≤ z#2
size, for the result 10: exactly 4 more is enough (6)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) hidden.reply (Request.value (hidden.input 2) (.ofNat 10)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 10, with z = 6 and z#2 = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.reply (Request.value (hidden.input 6) (.ofNat 10)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since these can't hold together:
  guard 1: z#2 ≤ 3
  guard 4: z ≤ 5
  the requested value: 10 ≤ z + z#2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.reply (Request.value (hidden.input 5) (.ofNat 10)) ⟨0, defaultSchedule, 2⟩

/-! ## A name that is used after a choice

Both alternatives need `team`. Step M202's `needs` says no wherever a choice follows, and `each` asks each alternative by itself. -/

/-- A team of 1 to `seats`, twice or with one more. -/
@[logic] def team : N :=
  let seats : N := free
  let team : N := (let n : N := free; atom!(1 ≤ n) &> atom!(n ≤ seats) &> n)
  Cleap.Std.add team team <|> .succ team
#guard_msgs (drop info) in #logic_graph team public seats
#guard_msgs (drop info) in #logic_neg_table team rules [guardAtom, letFree, alternatives, freeN]

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: n ≤ 3
  the requested value: 8 ≤ 2·n
alternative 2 of 2, since these can't hold together:
  guard 2: n ≤ 3
  the requested value: 8 ≤ n + 1
seats, for the result 8: exactly 1 more is enough (4), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := seats) team.reply (Request.value (team.input 3) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 8, by alternative 1 of 2, with n = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find team.reply (Request.value (team.input 4) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩

/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ n
  guard 2: n ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ n
  guard 2: n ≤ 0
seats: exactly 1 more is enough (1), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := seats) team.replyAny (Request.any (team.input 0)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 2, by alternative 1 of 2, with n = 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find team.replyAny (Request.any (team.input 1)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: n ≤ 3
  the requested value: 7 ≤ 2·n
alternative 2 of 2, since these can't hold together:
  guard 2: n ≤ 3
  the requested value: 7 ≤ n + 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find team.reply (Request.value (team.input 3) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩

/-! ## Used in one alternative only -/

/-- Twice a number from `size` to 4, or what is left of `size` after 6 were taken. -/
@[logic] def one : N :=
  let size : N := free
  let y : N := (let z : N := free; atom!(size ≤ z) &> atom!(z ≤ 4) &> z)
  Cleap.Std.add y y <|> (let x : N := free; atom!(x + 6 = size) &> x)
#guard_msgs (drop info) in #logic_graph one public size
#guard_msgs (drop info) in #logic_neg_table one rules [guardAtom, letFree, alternatives, freeN]

/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 5 ≤ z
  guard 2: z ≤ 4
alternative 2 of 2, since these can't hold together:
  guard 1: x + 1 ≤ 0
size: exactly 1 more is enough (6), by alternative 2 of 2; exactly 1 less is enough (4), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) one.replyAny (Request.any (one.input 5)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 0, by alternative 2 of 2, with x = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find one.replyAny (Request.any (one.input 6)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 8, by alternative 1 of 2, with z = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find one.replyAny (Request.any (one.input 4)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: 5 ≤ z
  guard 2: z ≤ 4
alternative 2 of 2, since these can't hold together:
  guard 1: x + 1 ≤ 0
size, for the result 3: exactly 4 more is enough (9), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) one.reply (Request.value (one.input 5) (.ofNat 3)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 3, by alternative 2 of 2, with x = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find one.reply (Request.value (one.input 9) (.ofNat 3)) ⟨0, defaultSchedule, 2⟩

/-! ## A guard that may not be moved

No result needs `y`, and its guard can't hold. If the guard were moved, no number would help. -/

/-- A number from `need` to 3. `y` isn't used. -/
@[logic] def lazy : N :=
  let need : N := free
  let _y : N := (let z : N := free; atom!(z + 1 ≤ z) &> z)
  let x : N := free
  atom!(need ≤ x) &> atom!(x ≤ 3) &> x
#guard_msgs (drop info) in #logic_graph lazy public need
#guard_msgs (drop info) in #logic_neg_table lazy rules [guardAtom, letFree, alternatives, freeN]

/--
info: no result at this input, since these can't hold together:
  guard 1: 5 ≤ x
  guard 2: x ≤ 3
need: exactly 2 less is enough (3)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) lazy.replyAny (Request.any (lazy.input 5)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 3, with x = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find lazy.replyAny (Request.any (lazy.input 3)) ⟨0, defaultSchedule, 2⟩

/-- As `lazy`, beside an alternative that needs the name and so has no result. -/
@[logic] def lazyBeside : N :=
  let need : N := free
  let y : N := (let z : N := free; atom!(z + 1 ≤ z) &> z)
  let x : N := free
  atom!(need ≤ x) &> atom!(x ≤ 3) &> (Cleap.Std.add x y <|> x)
#guard_msgs (drop info) in #logic_graph lazyBeside public need
#guard_msgs (drop info) in #logic_neg_table lazyBeside rules [guardAtom, letFree, alternatives, freeN]

/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 5 ≤ x
  guard 2: x ≤ 3
need: exactly 2 less is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) lazyBeside.replyAny (Request.any (lazyBeside.input 5)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 3, by alternative 2 of 2, with x = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find lazyBeside.replyAny (Request.any (lazyBeside.input 3)) ⟨0, defaultSchedule, 2⟩

/-! ## A name that only a match asks for

Whether `y` is needed depends on `b`. So nothing is moved, and the alternative isn't read. **The number of the other alternative is still enough**, and what is open is said. -/

/-- `y` where `b` is 0. Or a number from `need` to 2. -/
@[logic] def sometimes : N :=
  let need : N := free
  let b : N := free
  let y : N := (let z : N := free; atom!(z = 7) &> z)
  (atom!(b + 9 = need) &> (match b with | .zero => y | .succ w => w)) <|> (atom!(need ≤ b) &> atom!(b ≤ 2) &> b)
#guard_msgs (drop info) in #logic_graph sometimes public need
#guard_msgs (drop info) in #logic_neg_table sometimes rules [guardAtom, letFree, alternatives, freeN]

/--
info: undecided by the fast search:
alternative 1 of 2 is open, since it isn't a plain list of guards with a sum as its result
alternative 2 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 5 ≤ b
  guard 2: b ≤ 2
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
need: the fast search hasn't decided about 5 itself; whether more helps is undecided, since alternative 1 of 2 is open from 6 on (it isn't a plain list of guards with a sum as its result); 3 less is enough (2), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open from 4 down to 3 (it isn't a plain list of guards with a sum as its result)
-/
#guard_msgs in
#logic_neg_find (changing := need) sometimes.replyAny (Request.any (sometimes.input 5)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 2, by alternative 2 of 2, with b = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find sometimes.replyAny (Request.any (sometimes.input 2)) ⟨0, defaultSchedule, 2⟩

/--
info: undecided by the fast search:
alternative 1 of 2 is open, since it isn't a plain list of guards with a sum as its result
alternative 2 of 2 hasn't this value, since these can't hold together (checked by the kernel):
  guard 1: 5 ≤ b
  guard 2: b ≤ 2
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
need, for the result 2: the fast search hasn't decided about 5 itself; whether more helps is undecided, since alternative 1 of 2 is open from 6 on (it isn't a plain list of guards with a sum as its result); 3 less is enough (2), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open from 4 down to 3 (it isn't a plain list of guards with a sum as its result)
-/
#guard_msgs in
#logic_neg_find (changing := need) sometimes.reply (Request.value (sometimes.input 5) (.ofNat 2)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 2, by alternative 2 of 2, with b = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find sometimes.reply (Request.value (sometimes.input 2) (.ofNat 2)) ⟨0, defaultSchedule, 2⟩

/-- As the first alternative of `sometimes`, alone. -/
@[logic] def only : N :=
  let need : N := free
  let b : N := free
  let y : N := (let z : N := free; atom!(z = 7) &> z)
  atom!(b + 9 = need) &> (match b with | .zero => y | .succ w => w)
#guard_msgs (drop info) in #logic_graph only public need
#guard_msgs (drop info) in #logic_neg_table only rules [guardAtom, letFree, alternatives, freeN]

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
need: how it has to change isn't read for this query
-/
#guard_msgs in
#logic_neg_find (changing := need) only.replyAny (Request.any (only.input 5)) ⟨0, defaultSchedule, 2⟩

/-! ## Each alternative with the names that it uses

The second alternative never asks for `w`, so `x` isn't one of its unknowns. `z` keeps its name there (step M211A). -/

/-- Two numbers that differ by 2 or more, or twice the larger one. -/
@[logic] def apart : N :=
  let size : N := free
  let y : N := (let z : N := free; atom!(z ≤ size) &> atom!(3 ≤ z) &> z)
  let w : N := (let x : N := free; atom!(x + 2 ≤ y) &> x)
  Cleap.Std.add w y <|> Cleap.Std.add y y
#guard_msgs (drop info) in #logic_graph apart public size
#guard_msgs (drop info) in #logic_neg_table apart rules [guardAtom, letFree, alternatives, freeN]

/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: z ≤ 1
  guard 2: 3 ≤ z
alternative 2 of 2, since these can't hold together:
  guard 1: z ≤ 1
  guard 2: 3 ≤ z
size: exactly 2 more is enough (3), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) apart.replyAny (Request.any (apart.input 1)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: z ≤ 3
  guard 3: x + 2 ≤ z
  the requested value: 8 ≤ z + x
alternative 2 of 2, since these can't hold together:
  guard 1: z ≤ 3
  the requested value: 8 ≤ 2·z
size, for the result 8: exactly 1 more is enough (4), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) apart.reply (Request.value (apart.input 3) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩
/--
info: has a result: 8, by alternative 2 of 2, with z = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find apart.reply (Request.value (apart.input 4) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩

/-! ## What is moved, and what is proved -/

/-- Step M202 moves nothing in `team`, since a choice follows the name. -/
example : M202Front.front team.negQuery.body = team.negQuery.body := rfl
/-- Here each alternative has an unknown of its own in front. They are two alternatives, in their order. -/
example : M178Ways.ways (each team.negQuery.body) = (M178Ways.ways team.negQuery.body).map M202Front.front := M211Each.ways_each _
/-- `y` stays where it is, as no result needs it. -/
example : each lazy.negQuery.body = lazy.negQuery.body := rfl
/-- A name that is asked for in one case of a match only stays too. -/
example : each only.negQuery.body = only.negQuery.body := rfl

/-- **The number of a line is enough for the query as it was written**: 3 for `twice` at 1. -/
example {s : M198Gaps.Parts} (h : s.Means (twice.input 1).env twice.negQuery.body 0 .atLeast) (hp : s.plan = some (3, 0)) : M33First.Yes (M157Reached.put (twice.input 1).env 0 3) twice.negQuery.body .any := M211Each.again h hp

/-- info: 'Cleap.Bridge.M211Each.each_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M211Each.each_reading
/-- info: 'Cleap.Bridge.M211Each.same_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M211Each.same_each
/-- info: 'Cleap.Bridge.M211Each.again_for' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M211Each.again_for

end Cleap.Tests.M211Tests
