import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M178Tests: any result of a query with choices between sums (steps M178 and M178A)

doc/TASK-LEAN-AFTER-1314.md M178; doc/reports/REPORT-M178.md, doc/reports/REPORT-M178A.md.
-/

open Cleap.Std (N)
open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable

namespace Cleap.Tests.M178Tests

/-! ## A guard for both alternatives, or for the first one only

One box of `a`, or two of them. In `both` at most 3 fit into each, whichever way is taken. In `one` that holds for a single box only, so two boxes of 4 are enough for 7. -/

@[logic] def both : N :=
  let need : N := free; let a : N := free
  atom!(a ≤ 3) &> ((atom!(need ≤ a) &> a) <|> (let t : N := Cleap.Std.add a a; atom!(need ≤ t) &> t))
#guard_msgs (drop info) in #logic_graph both public need
#guard_msgs (drop info) in #logic_neg_table both rules [guardAtom, letFree, guardsClash, alternatives]
def runB : RunReport both.ctx both.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

@[logic] def one : N :=
  let need : N := free; let a : N := free
  (atom!(a ≤ 3) &> atom!(need ≤ a) &> a) <|> (let t : N := Cleap.Std.add a a; atom!(need ≤ t) &> t)
#guard_msgs (drop info) in #logic_graph one public need
#guard_msgs (drop info) in #logic_neg_table one rules [guardAtom, letFree, guardsClash, alternatives]
def runO : RunReport one.ctx one.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 3, by alternative 1 of 2, with a = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find both.replyAny (Request.any (both.input 3)) runB
/--
info: has a result: 6, by alternative 2 of 2, with a = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find both.replyAny (Request.any (both.input 6)) runB
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: a ≤ 3
  guard 2: 7 ≤ a
alternative 2 of 2, since these can't hold together:
  guard 1: a ≤ 3
  guard 2: 7 ≤ 2·a
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find both.replyAny (Request.any (both.input 7)) runB
/--
info: has a result: 8, by alternative 2 of 2, with a = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find one.replyAny (Request.any (one.input 7)) runO

/-! **Without the brackets it means `one`**, and the warning still says so. -/

/--
warning: these guards hold only for the alternative on the left of this `<|>`: `atom!(a ≤ 3)`, `atom!(need ≤ a)`
`<|>` binds more loosely than `&>`, so `g &> x <|> y` means `(g &> x) <|> y`.
• If one of them is meant for the other alternatives too, open a bracket after it, and give an alternative with guards of its own brackets too: `g &> ((h &> x) <|> y)`.
• If not, write brackets around each guarded alternative: `(g &> x) <|> y`.
Either way this message goes away.

Note: This linter can be disabled with `set_option linter.cleap.choiceScope false`
-/
#guard_msgs in
@[logic] def loose : N :=
  let need : N := free; let a : N := free
  atom!(a ≤ 3) &> atom!(need ≤ a) &> a <|> (let t : N := Cleap.Std.add a a; atom!(need ≤ t) &> t)
example : LogicSkel.Cleap.Tests.M178Tests.loose = LogicSkel.Cleap.Tests.M178Tests.one := rfl

/-! ## An alternative whose first search stops

`1 ≤ 9 · (a - 3b) ≤ 2` can't hold, but here it takes two guards to say so, and beside the long guard the search uses up its divisions (step M175). **The second search finds it** (step M182A). In `stops` the other alternative is easy. In `halts` there are
two of these, and a third one is easy. -/

@[logic] def stops : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free
  (atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> a) <|> (atom!(need ≤ a) &> atom!(a ≤ 5) &> a)
#guard_msgs (drop info) in #logic_graph stops public need
#guard_msgs (drop info) in #logic_neg_table stops rules [guardAtom, letFree, guardsClash, alternatives]
def runS : RunReport stops.ctx stops.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 4, by alternative 2 of 2, with a = 4, b = 0 and x = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find stops.replyAny (Request.any (stops.input 4)) runS
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: 9·a + x ≤ 27·b + 3
  guard 3: 1 ≤ x
  guard 4: 27·b + x ≤ 9·a
alternative 2 of 2, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find stops.replyAny (Request.any (stops.input 6)) runS

@[logic] def halts : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free
  (atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> a) <|> ((atom!(1000000000000 ≤ 200000000009 * b + 1000000000015 * a) &> atom!(9 * b + x ≤ 27 * a + 3) &> atom!(1 ≤ x) &> atom!(27 * a + x ≤ 9 * b) &> b) <|> (atom!(need ≤ a) &> atom!(a ≤ 5) &> a))
#guard_msgs (drop info) in #logic_graph halts public need
#guard_msgs (drop info) in #logic_neg_table halts rules [guardAtom, letFree, guardsClash, alternatives]
def runH : RunReport halts.ctx halts.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 5, by alternative 3 of 3, with a = 5, b = 0 and x = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find halts.replyAny (Request.any (halts.input 5)) runH
/--
info: no result at this input, since no alternative has one:
alternative 1 of 3, since these can't hold together:
  guard 2: 9·a + x ≤ 27·b + 3
  guard 3: 1 ≤ x
  guard 4: 27·b + x ≤ 9·a
alternative 2 of 3, since these can't hold together:
  guard 2: 9·b + x ≤ 27·a + 3
  guard 3: 1 ≤ x
  guard 4: 27·a + x ≤ 9·b
alternative 3 of 3, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find halts.replyAny (Request.any (halts.input 6)) runH

/-! ## An alternative that stays open

`1981a + 182b + 315c + 354d = 6933`: here the second search stops too. -/

@[logic] def stuck : N :=
  let need : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  (atom!(1981 * a + 182 * b + 315 * c + 354 * d = 6933) &> a) <|> (atom!(need ≤ a) &> atom!(a ≤ 5) &> a)
#guard_msgs (drop info) in #logic_graph stuck public need
#guard_msgs (drop info) in #logic_neg_table stuck rules [guardAtom, letFree, guardsClash, alternatives]
def runT : RunReport stuck.ctx stuck.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 4, by alternative 2 of 2, with a = 4, b = 0, c = 0 and d = 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find stuck.replyAny (Request.any (stuck.input 4)) runT
/--
info: undecided by the fast search:
alternative 1 of 2 is open, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
alternative 2 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 6 ≤ a
  guard 2: a ≤ 5
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: guard 1 pushes up three or more private unknowns, and fails at unknown 1 = 0, unknown 2 = 0, unknown 3 = 0 and unknown 4 = 0 (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find stuck.replyAny (Request.any (stuck.input 6)) runT

@[logic] def stuck3 : N :=
  let need : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  (atom!(1981 * a + 182 * b + 315 * c + 354 * d = 6933) &> a) <|> ((atom!(1981 * b + 182 * a + 315 * c + 354 * d = 6933) &> b) <|> (atom!(need ≤ a) &> atom!(a ≤ 5) &> a))
#guard_msgs (drop info) in #logic_graph stuck3 public need
#guard_msgs (drop info) in #logic_neg_table stuck3 rules [guardAtom, letFree, guardsClash, alternatives]
def runT3 : RunReport stuck3.ctx stuck3.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: undecided by the fast search:
alternative 1 of 3 is open, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
alternative 2 of 3 is open, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
alternative 3 of 3 has no result, since these can't hold together (checked by the kernel):
  guard 1: 6 ≤ a
  guard 2: a ≤ 5
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: guard 1 pushes up three or more private unknowns, and fails at unknown 1 = 0, unknown 2 = 0, unknown 3 = 0 and unknown 4 = 0 (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find stuck3.replyAny (Request.any (stuck3.input 6)) runT3

/-! Where the table stops too, the alternatives come first as well. -/

/--
info: undecided by the fast search:
alternative 1 of 2 is open
alternative 2 of 2 is open
undecided: the query's table was asked, since not every alternative is decided,
and it stopped at Lean's recursion depth limit (512), while its search round was read.
cuts of the round: not read
Use `set_option maxRecDepth <num>` to raise the limit that stopped the table.
-/
#guard_msgs in
#eval IO.println (M144Stops.bothText ⟨.alternatives ["alternative 1 of 2 is open", "alternative 2 of 2 is open"], .search, []⟩ ⟨.round, .depth 512, none⟩)

/-! ## `(changing := x)`: over all alternatives since step M180A -/

/--
info: has a result: 6, by alternative 2 of 2, with a = 3
need: no change is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) both.replyAny (Request.any (both.input 6)) runB
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: a ≤ 3
  guard 2: 7 ≤ a
alternative 2 of 2, since these can't hold together:
  guard 1: a ≤ 3
  guard 2: 7 ≤ 2·a
need: exactly 1 less is enough (6), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) both.replyAny (Request.any (both.input 7)) runB

/-! ## A name for a choice

`x` is one choice for both of its uses: `x + x` is `2a` or `2b`, never `a + b`. With `a = 1` and `b = 2` a sum of 3 has no result. -/

@[logic] def named : N :=
  let s : N := free; let a : N := free; let b : N := free
  atom!(a = 1) &> atom!(b = 2) &> (let x : N := (a <|> b); let t : N := Cleap.Std.add x x; atom!(t = s) &> t)
#guard_msgs (drop info) in #logic_graph named public s
#guard_msgs (drop info) in #logic_neg_table named rules [guardAtom, letFree, guardsClash, alternatives]
def runN : RunReport named.ctx named.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 4, by alternative 2 of 2, with a = 1 and b = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find named.replyAny (Request.any (named.input 4)) runN
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: a ≤ 1
  guard 3: 3 ≤ 2·a
alternative 2 of 2, since these can't hold together:
  guard 2: 2 ≤ b
  guard 3: 2·b ≤ 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find named.replyAny (Request.any (named.input 3)) runN

/-! ## What isn't read as it stands

A requested value has a search of its own for each alternative (step M179A, `M179Tests`). More than eight alternatives aren't searched, here sixteen. In `inner` the value of a name binds unknowns of its own, which step M163's reader doesn't take. The table is asked at once. -/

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

@[logic] def many : N :=
  let lo : N := free; let a : N := free; let b : N := free
  let x : N := (a <|> b); let y : N := (a <|> b); let z : N := (a <|> b); let u : N := (a <|> b)
  atom!(lo ≤ x + y + z + u) &> x
#guard_msgs (drop info) in #logic_graph many public lo
#guard_msgs (drop info) in #logic_neg_table many rules [guardAtom, letFree, guardsClash, alternatives]
def runM : RunReport many.ctx many.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since its choices give 16 alternatives, more than the fast search takes:
has a result: 1, with a = 1 and b = 0 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find many.replyAny (Request.any (many.input 2)) runM

@[logic] def inner : N :=
  let lo : N := free
  let x : N := ((let p : N := free; atom!(p ≤ 2) &> p) <|> (let q : N := free; atom!(3 ≤ q) &> q))
  let r : N := free
  atom!(lo ≤ x + r) &> atom!(r ≤ 1) &> atom!(x ≤ 5) &> Cleap.Std.add x r
#guard_msgs (drop info) in #logic_graph inner public lo
#guard_msgs (drop info) in #logic_neg_table inner rules [guardAtom, letFree, guardsClash, alternatives]
def runI : RunReport inner.ctx inner.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find inner.replyAny (Request.any (inner.input 6)) runI

/-! ## What the kernel refuses

A result under the other alternative's number, a result that is one too large, evidence against one alternative only, the two pieces of evidence in the wrong order, and one of them twice. -/

open Lean Meta Elab in
/--
info: alternative 2 has 8: accepted
alternative 1 has 8: refused
alternative 2 has 9: refused
alternative 3 has 8: refused
---
info: both: accepted
the first only: refused
the second only: refused
exchanged: refused
the first twice: refused
one too many: refused
-/
#guard_msgs in
run_elab do
  let a ← NegShow.ask (← `(one.replyAny (Request.any (one.input 7)) runO)) NegFind.findCmd
  let t ← NegFind.Target.of a
  let k ← t.known
  let verdict (what : String) (c : MetaM NegShow.Claim) : MetaM String := do
    return s!"{what}: {match ← NegFind.confirms? (← c) with | none => "accepted" | some .refused => "refused" | some w => w.text}"
  let c := M178Find.claimYes t k
  logInfo ("\n".intercalate [← verdict "alternative 2 has 8" (c 1 [4] 8), ← verdict "alternative 1 has 8" (c 0 [4] 8), ← verdict "alternative 2 has 9" (c 1 [4] 9), ← verdict "alternative 3 has 8" (c 2 [4] 8)])
  let b ← NegShow.ask (← `(both.replyAny (Request.any (both.input 7)) runB)) NegFind.findCmd
  let t ← NegFind.Target.of b
  let k ← t.known
  let .done (.choice (.no ps@([p, q]))) ← NegFind.respond b | throwError "no contradiction"
  let c := M178Find.claimNo t k
  logInfo ("\n".intercalate [← verdict "both" (c ps), ← verdict "the first only" (c [p]), ← verdict "the second only" (c [q]), ← verdict "exchanged" (c [q, p]), ← verdict "the first twice" (c [p, p]), ← verdict "one too many" (c [p, q, q])])

/-! ## No proof uses the axiom of choice -/

/--
info: 'Cleap.Bridge.M178Ways.yes_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M178Ways.yes_iff
/--
info: 'Cleap.Bridge.M178Ways.shows_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M178Ways.shows_sound
/--
info: 'Cleap.Bridge.M178Ways.excludes_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M178Ways.excludes_sound

end Cleap.Tests.M178Tests
