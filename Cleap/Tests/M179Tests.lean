import Cleap.Bridge.NegFind
import Cleap.Tests.M178Tests

/-!
# Cleap.Tests.M179Tests: asking a query with choices between sums for one value (steps M179 and M179A)

doc/TASK-LEAN-AFTER-1379.md M179; doc/reports/REPORT-M179.md, doc/reports/REPORT-M179A.md. `both`, `one`, `named`, `stops` and `inner` are step M178's.
-/

open Cleap.Std (N)
open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Tests.M178Tests

namespace Cleap.Tests.M179Tests

/-! ## A displayed number, asked back

For any result `one` displays 8, by its second alternative with `a = 4`. As a value it has the same reply. An odd number is excluded: the first alternative is too small, and the second is even. -/

/--
info: has a result: 8, by alternative 2 of 2, with a = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find one.replyAny (Request.any (one.input 7)) runO
/--
info: has a result: 8, by alternative 2 of 2, with a = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find one.reply (Request.value (one.input 7) (.ofNat 8)) runO
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: a ≤ 3
  guard 2: 7 ≤ a
alternative 2 of 2, since these can't hold together:
  the requested value: 2·a ≤ 9
  the requested value: 9 ≤ 2·a
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find one.reply (Request.value (one.input 7) (.ofNat 9)) runO

/-! How an input has to change is said for the requested value (step M188A). -/

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: a ≤ 3
  guard 2: 7 ≤ a
alternative 2 of 2, since these can't hold together:
  the requested value: 2·a ≤ 9
  the requested value: 9 ≤ 2·a
need, for the result 9: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) one.reply (Request.value (one.input 7) (.ofNat 9)) runO

/-! With 7 needed `both` has no result at all. Step M178's tests have the same request, and there the command asks the table in vain. -/

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: a ≤ 3
  guard 2: 7 ≤ a
alternative 2 of 2, since these can't hold together:
  guard 1: a ≤ 3
  guard 2: 7 ≤ 2·a
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find both.reply (Request.value (both.input 7) (.ofNat 6)) runB
/--
info: has a result: 6, by alternative 2 of 2, with a = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find both.reply (Request.value (both.input 6) (.ofNat 6)) runB

/-! ## Two alternatives with the same value

`2·a` and `3·a` are both 6, with different witnesses. The first one is said. With `a` at least 3, only the second one has 9, and none has 7. -/

@[logic] def twice : N :=
  let lo : N := free; let a : N := free
  atom!(lo ≤ a) &> (Cleap.Std.add a a <|> Cleap.Std.add a (Cleap.Std.add a a))
#guard_msgs (drop info) in #logic_graph twice public lo
#guard_msgs (drop info) in #logic_neg_table twice rules [guardAtom, letFree, guardsClash, alternatives]
def runT : RunReport twice.ctx twice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 6, by alternative 1 of 2, with a = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 2) (.ofNat 6)) runT
/--
info: has a result: 9, by alternative 2 of 2, with a = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 3) (.ofNat 9)) runT
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 2·a ≤ 7
  the requested value: 7 ≤ 2·a
alternative 2 of 2, since these can't hold together:
  guard 1: 3 ≤ a
  the requested value: 3·a ≤ 7
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 3) (.ofNat 7)) runT

/-! **Both witnesses are accepted**, each for its own alternative only. -/

open Lean Meta Elab in
/--
info: alternative 1, a = 3: accepted
alternative 2, a = 2: accepted
alternative 1, a = 2: refused
alternative 2, a = 2, said to be 7: refused
alternative 1, a = 2, which gives another number than the one that was asked for: refused
alternative 3: refused
---
info: both: accepted
the first only: refused
the second only: refused
exchanged: refused
the first twice: refused
one too many: refused
for another number: refused
-/
#guard_msgs in
run_elab do
  let a ← NegShow.ask (← `(twice.reply (Request.value (twice.input 2) (.ofNat 6)) runT)) NegFind.findCmd
  let t ← NegFind.Target.of a
  let k ← t.known
  let verdict (what : String) (c : MetaM NegShow.Claim) : MetaM String := do
    return s!"{what}: {match ← NegFind.confirms? (← c) with | none => "accepted" | some .refused => "refused" | some w => w.text}"
  let c := M179Find.claimYes t k
  logInfo ("\n".intercalate [← verdict "alternative 1, a = 3" (c 0 [3] 6), ← verdict "alternative 2, a = 2" (c 1 [2] 6), ← verdict "alternative 1, a = 2" (c 0 [2] 6), ← verdict "alternative 2, a = 2, said to be 7" (c 1 [2] 7),
    ← verdict "alternative 1, a = 2, which gives another number than the one that was asked for" (c 0 [2] 4), ← verdict "alternative 3" (c 2 [3] 6)])
  let b ← NegShow.ask (← `(twice.reply (Request.value (twice.input 3) (.ofNat 7)) runT)) NegFind.findCmd
  let t ← NegFind.Target.of b
  let k ← t.known
  let .done (.choice (.excluded m ps@([p, q]))) ← NegFind.respond b | throwError "no contradiction"
  let c := M179Find.claimNo t k
  logInfo ("\n".intercalate [← verdict "both" (c m ps), ← verdict "the first only" (c m [p]), ← verdict "the second only" (c m [q]), ← verdict "exchanged" (c m [q, p]), ← verdict "the first twice" (c m [p, p]),
    ← verdict "one too many" (c m [p, q, q]), ← verdict "for another number" (c 6 ps)])

/-! ## A name that two alternatives bind

Each has a `p` of its own, and one stands before the choice. -/

@[logic] def alike : N :=
  let lo : N := free; let p : N := free
  atom!(p ≤ lo) &> ((let p : N := free; atom!(p ≤ 2) &> p) <|> (let q : N := p; let p : N := free; atom!(3 ≤ p) &> atom!(p ≤ 4) &> Cleap.Std.add p q))
#guard_msgs (drop info) in #logic_graph alike public lo
#guard_msgs (drop info) in #logic_neg_table alike rules [guardAtom, letFree, guardsClash, alternatives]
def runL : RunReport alike.ctx alike.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 5, by alternative 2 of 2, with p = 1 and p#2 = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find alike.reply (Request.value (alike.input 1) (.ofNat 5)) runL
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: p#2 ≤ 2
  the requested value: 6 ≤ p#2
alternative 2 of 2, since these can't hold together:
  guard 1: p ≤ 1
  guard 3: p#2 ≤ 4
  the requested value: 6 ≤ p + p#2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find alike.reply (Request.value (alike.input 1) (.ofNat 6)) runL

/-! ## An alternative whose search stops

For any result the search in the first alternative of `stops` ends at its limits. The value 6 fixes `a`, and then it is decided. In `stuck` the value fixes `y` only, so that alternative stays open. Another one with the value is
enough. Without one nothing is said of the query, and what is known of each alternative comes before the table's reply. -/

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: 9·a + x ≤ 27·b + 3
  guard 3: 1 ≤ x
  guard 4: 27·b + x ≤ 9·a
  the requested value: a ≤ 6
  the requested value: 6 ≤ a
alternative 2 of 2, since these can't hold together:
  guard 2: a ≤ 5
  the requested value: 6 ≤ a
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find stops.reply (Request.value (stops.input 4) (.ofNat 6)) runS

@[logic] def stuck : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free; let y : N := free
  (atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> y) <|> (atom!(need ≤ y) &> atom!(y ≤ 5) &> y)
#guard_msgs (drop info) in #logic_graph stuck public need
#guard_msgs (drop info) in #logic_neg_table stuck rules [guardAtom, letFree, guardsClash, alternatives]
def runK : RunReport stuck.ctx stuck.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 5, by alternative 2 of 2, with a = 0, b = 0, x = 0 and y = 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find stuck.reply (Request.value (stuck.input 4) (.ofNat 5)) runK
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: 9·a + x ≤ 27·b + 3
  guard 3: 1 ≤ x
  guard 4: 27·b + x ≤ 9·a
alternative 2 of 2, since these can't hold together:
  guard 2: y ≤ 5
  the requested value: 6 ≤ y
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find stuck.reply (Request.value (stuck.input 4) (.ofNat 6)) runK

/-! Here the second search of step M182A stops too, so the alternative stays open. -/

@[logic] def stays : N :=
  let need : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free; let y : N := free
  (atom!(1981 * a + 182 * b + 315 * c + 354 * d = 6933) &> y) <|> (atom!(need ≤ y) &> atom!(y ≤ 5) &> y)
#guard_msgs (drop info) in #logic_graph stays public need
#guard_msgs (drop info) in #logic_neg_table stays rules [guardAtom, letFree, guardsClash, alternatives]
def runY : RunReport stays.ctx stays.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: undecided by the fast search:
alternative 1 of 2 is open, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
alternative 2 of 2 hasn't this value, since these can't hold together (checked by the kernel):
  guard 2: y ≤ 5
  the requested value: 6 ≤ y
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find stays.reply (Request.value (stays.input 4) (.ofNat 6)) runY

/-! ## Eight alternatives and nine -/

@[logic] def eight : N :=
  let lo : N := free; let a : N := free; let b : N := free
  let x : N := (a <|> b); let y : N := (a <|> b); let z : N := (a <|> b)
  atom!(a ≤ 1) &> atom!(b = 4) &> atom!(lo ≤ x) &> Cleap.Std.add x (Cleap.Std.add y z)
#guard_msgs (drop info) in #logic_graph eight public lo
#guard_msgs (drop info) in #logic_neg_table eight rules [guardAtom, letFree, guardsClash, alternatives]
def run8 : RunReport eight.ctx eight.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

@[logic] def nine : N :=
  let lo : N := free; let a : N := free; let b : N := free; let c : N := free
  let x : N := (a <|> (b <|> c)); let y : N := (a <|> (b <|> c))
  atom!(a ≤ 1) &> atom!(b = 4) &> atom!(c = 9) &> atom!(lo ≤ x) &> Cleap.Std.add x y
#guard_msgs (drop info) in #logic_graph nine public lo
#guard_msgs (drop info) in #logic_neg_table nine rules [guardAtom, letFree, guardsClash, alternatives]
def run9 : RunReport nine.ctx nine.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 9, by alternative 6 of 8, with a = 1 and b = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find eight.reply (Request.value (eight.input 2) (.ofNat 9)) run8
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 8, since these can't hold together:
  guard 1: a ≤ 1
  guard 3: 2 ≤ a
alternative 2 of 8, since these can't hold together:
  guard 1: a ≤ 1
  guard 3: 2 ≤ a
alternative 3 of 8, since these can't hold together:
  guard 1: a ≤ 1
  guard 3: 2 ≤ a
alternative 4 of 8, since these can't hold together:
  guard 1: a ≤ 1
  guard 3: 2 ≤ a
alternative 5 of 8, since these can't hold together:
  guard 1: a ≤ 1
  guard 2: b ≤ 4
  the requested value: 7 ≤ 2·a + b
alternative 6 of 8, since these can't hold together:
  guard 2: 4 ≤ b
  the requested value: a + 2·b ≤ 7
alternative 7 of 8, since these can't hold together:
  guard 2: 4 ≤ b
  the requested value: a + 2·b ≤ 7
alternative 8 of 8, since these can't hold together:
  guard 2: 4 ≤ b
  the requested value: 3·b ≤ 7
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find eight.reply (Request.value (eight.input 2) (.ofNat 7)) run8
/--
info: asked the query's table, as `#logic_neg_show` does, since its choices give 9 alternatives, more than the fast search takes:
has a result: 13, with a = 0, b = 4 and c = 9 (checked: every guard holds there, and the result is the requested value)
the result is alternative 6 of 9 (right, left, right, right)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find nine.reply (Request.value (nine.input 2) (.ofNat 13)) run9

/-! ## What stays with the command

A name for a choice is one choice for all its uses. Unknowns that are bound inside the value of a name aren't read. -/

/--
info: has a result: 4, by alternative 2 of 2, with a = 1 and b = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find named.reply (Request.value (named.input 4) (.ofNat 4)) runN
/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find inner.reply (Request.value (inner.input 6) (.ofNat 6)) runI

/-! ## No proof uses the axiom of choice -/

/--
info: 'Cleap.Bridge.M179Ways.no_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M179Ways.no_iff
/--
info: 'Cleap.Bridge.M179Ways.asked_back' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M179Ways.asked_back
/--
info: 'Cleap.Bridge.M179Ways.shows_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M179Ways.shows_sound
/--
info: 'Cleap.Bridge.M179Ways.excludes_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M179Ways.excludes_sound

end Cleap.Tests.M179Tests
