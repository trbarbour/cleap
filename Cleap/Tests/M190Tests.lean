import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind
import Cleap.Bridge.M190Ways

/-!
# Cleap.Tests.M190Tests: queries with choices where an alternative isn't read (steps M190 and M190A)

doc/TASK-LEAN-AFTER-1440.md M190; doc/reports/REPORT-M190.md, doc/reports/REPORT-M190A.md. `#logic_neg_find` searches the alternatives that it reads, and leaves the others open.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val Total Derives Rel)
open Cleap.Bridge
open Cleap.Bridge.NegTable

namespace Cleap.Tests.M190Tests

/-! ## A match beside an equation

The second alternative isn't read, and the first is searched all the same. -/

@[logic] def coins : N :=
  let sum : N := free; let a : N := free; let b : N := free
  (atom!(4 * a + 6 * b = sum) &> Cleap.Std.add a b) <|> (atom!(sum ≤ b) &> atom!(b ≤ 9) &> (match b with | .zero => a | .succ w => w))
#guard_msgs (drop info) in #logic_graph coins public sum
#guard_msgs (drop info) in #logic_neg_table coins rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]
def runC : RunReport coins.ctx coins.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 4, by alternative 1 of 2, with a = 1 and b = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find coins.replyAny (Request.any (coins.input 22)) runC

/-! One value: 4 is `a + b` with `a = 1` and `b = 3`. As 6 is none of the equation's results, the reply is the table's, and the first alternative is told. -/

/--
info: has a result: 4, by alternative 1 of 2, with a = 1 and b = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find coins.reply (Request.value (coins.input 22) (.ofNat 4)) runC
/--
info: undecided by the fast search:
alternative 1 of 2 hasn't this value, since these can't hold together (checked by the kernel):
  guard 1: 4·a + 6·b ≤ 22
  the requested value: 6 ≤ a + b
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
certified: this value is excluded, by the rule alternatives (tree alternatives(fibreCover(guard 1), guardsClash(guard 2, private numbers at least 0, 22)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): each of the 7 preimages fails a guard (v is the value):
    a from 0 to 6 and b from 6 to 0: guard 1, 4 * a + 6 * b = sum, fails (a from 0 to v)
  alternative 2 (right): no result, since guard 2 fails at private numbers 0, 22 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find coins.reply (Request.value (coins.input 22) (.ofNat 6)) runC

/-! An odd sum: the equation can't hold, and that is no "no result" of the query. For 7 the other alternative has some, and for 11 it has none. -/

/--
info: undecided by the fast search:
alternative 1 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 4·a + 6·b ≤ 7
  guard 1: 7 ≤ 4·a + 6·b
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: parity (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: alternative 2 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find coins.replyAny (Request.any (coins.input 7)) runC
/--
info: undecided by the fast search:
alternative 1 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 4·a + 6·b ≤ 11
  guard 1: 11 ≤ 4·a + 6·b
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
certified: no result at this input, by the rule alternatives (tree alternatives(guardsClash(tree of 4 nodes, 3 cases refuted), guardsClash(guard 2, private numbers at least 0, 11)); every total output excluded)
reason: none of the 2 alternatives has a result:
  alternative 1 (left): no result, since each way to share out what a guard lacks is refuted (tree of 4 nodes, 3 cases refuted)
  alternative 2 (right): no result, since guard 2 fails at private numbers 0, 11 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find coins.replyAny (Request.any (coins.input 11)) runC

/-! A changed input is asked for only where the query has no result. -/

/--
info: has a result: 4, by alternative 1 of 2, with a = 1 and b = 3
sum: no change is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := sum) coins.replyAny (Request.any (coins.input 22)) runC
/--
info: undecided by the fast search:
alternative 1 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 4·a + 6·b ≤ 11
  guard 1: 11 ≤ 4·a + 6·b
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
certified: no result at this input, by the rule alternatives (tree alternatives(guardsClash(tree of 4 nodes, 3 cases refuted), guardsClash(guard 2, private numbers at least 0, 11)); every total output excluded)
reason: none of the 2 alternatives has a result:
  alternative 1 (left): no result, since each way to share out what a guard lacks is refuted (tree of 4 nodes, 3 cases refuted)
  alternative 2 (right): no result, since guard 2 fails at private numbers 0, 11 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
sum: how it has to change is only said where the fast search answers
-/
#guard_msgs in
#logic_neg_find (changing := sum) coins.replyAny (Request.any (coins.input 11)) runC

/-! ## An answer that the table doesn't have

Two unknowns share out a number in the first alternative. The table looks for no witness here, since the second has a `match`. -/

@[logic] def split : N :=
  let need : N := free; let a : N := free; let b : N := free
  (atom!(need ≤ a + b) &> atom!(a + b ≤ 9) &> atom!(b ≤ 2 * a) &> atom!(2 * a ≤ b + 1) &> Cleap.Std.add a (Cleap.Std.add a b)) <|> (atom!(need ≤ b) &> (match b with | .zero => a | .succ w => w))
#guard_msgs (drop info) in #logic_graph split public need
#guard_msgs (drop info) in #logic_neg_table split rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]
def runP : RunReport split.ctx split.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 12, by alternative 1 of 2, with a = 3 and b = 6
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find split.replyAny (Request.any (split.input 8)) runP

/-! ## In the other order, and an unknown bound inside the value of a name

The places are those of the query as it is written. The inner unknown `z` isn't one of the alternatives that are read. -/

@[logic] def hidden : N :=
  let need : N := free; let a : N := free
  (let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y) <|>
    ((atom!(a ≤ 3) &> (match a with | .zero => a | .succ w => w)) <|> (let d : N := free; atom!(need ≤ a + d) &> atom!(a = 2 * d) &> atom!(d ≤ 4) &> Cleap.Std.add a a))
#guard_msgs (drop info) in #logic_graph hidden public need
#guard_msgs (drop info) in #logic_neg_table hidden rules [guardAtom, letFree, guardsClash, alternatives]
def runH : RunReport hidden.ctx hidden.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 16, by alternative 3 of 3, with a = 8 and d = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.replyAny (Request.any (hidden.input 7)) runH
/--
info: has a result: 16, by alternative 3 of 3, with a = 8 and d = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find hidden.reply (Request.value (hidden.input 7) (.ofNat 16)) runH
/--
info: undecided by the fast search:
alternative 1 of 3 is open, since it isn't a plain list of guards with a sum as its result
alternative 2 of 3 is open, since it isn't a plain list of guards with a sum as its result
alternative 3 of 3 has no result, since these can't hold together (checked by the kernel):
  guard 1: 13 ≤ a + d
  guard 2: a ≤ 2·d
  guard 3: d ≤ 4
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find hidden.replyAny (Request.any (hidden.input 13)) runH

/-! ## A search that stops, beside one that isn't read

Neither says anything, and the message has a reason for each. The equation is step M182A's. -/

@[logic] def stuck : N :=
  let need : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  (atom!(1981 * a + 182 * b + 315 * c + 354 * d = 6933) &> a) <|> (atom!(need ≤ b) &> (match b with | .zero => a | .succ w => w))
#guard_msgs (drop info) in #logic_graph stuck public need
#guard_msgs (drop info) in #logic_neg_table stuck rules [guardAtom, letFree, guardsClash, alternatives]
def runS : RunReport stuck.ctx stuck.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: undecided by the fast search:
alternative 1 of 2 is open, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts)
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: guard 1 pushes up three or more private unknowns, and fails at unknown 1 = 0, unknown 2 = 0, unknown 3 = 0 and unknown 4 = 0 (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find stuck.replyAny (Request.any (stuck.input 4)) runS

/-! ## The first thing that is missing: evidence in two parts

The search has evidence against the first alternative, and the table can't settle it. The table can settle the second, as `alone` shows, and the search doesn't read it. Nothing puts the two together, so the reply is open, although the
query has no result. -/

@[logic] def shared : N :=
  let need : N := free; let a : N := free; let b : N := free; let x : N := free
  (atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> a) <|> (atom!(need ≤ b) &> atom!(b ≤ 9) &> (match b with | .zero => a | .succ w => w))
#guard_msgs (drop info) in #logic_graph shared public need
#guard_msgs (drop info) in #logic_neg_table shared rules [guardAtom, letFree, guardsClash, alternatives]
def runA : RunReport shared.ctx shared.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

@[logic] def alone : N :=
  let need : N := free; let a : N := free; let b : N := free
  atom!(need ≤ b) &> atom!(b ≤ 9) &> (match b with | .zero => a | .succ w => w)
#guard_msgs (drop info) in #logic_graph alone public need
#guard_msgs (drop info) in #logic_neg_table alone rules [guardAtom, letFree, guardsClash, alternatives]
def runO : RunReport alone.ctx alone.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: undecided by the fast search:
alternative 1 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 2: 9·a + x ≤ 27·b + 3
  guard 3: 1 ≤ x
  guard 4: 27·b + x ≤ 9·a
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: alternatives (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: alternative 1 is undecided: still climbing after 200 steps towards numbers that satisfy the guards
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find shared.replyAny (Request.any (shared.input 11)) runA
/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
certified: no result at this input, by the rule guardsClash (tree guardsClash(guard 2, private numbers at least 0, 11); every total output excluded)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find alone.replyAny (Request.any (alone.input 11)) runO

/-! ## Nothing to search

No alternative is read, so the table is asked at once. -/

@[logic] def neither : N :=
  let need : N := free; let b : N := free
  (atom!(need ≤ b) &> (match b with | .zero => b | .succ w => w)) <|> (atom!(b ≤ need) &> (match b with | .zero => N.succ b | .succ w => w))
#guard_msgs (drop info) in #logic_graph neither public need
#guard_msgs (drop info) in #logic_neg_table neither rules [guardAtom, letFree, guardsClash, alternatives]
def runN : RunReport neither.ctx neither.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find neither.replyAny (Request.any (neither.input 4)) runN

/-! ## What the kernel refuses

A result under another place, another number, or from the alternative that isn't read. And "no result" with the evidence of the one alternative that has some. -/

open Lean Meta Elab in
/--
info: alternative 1 has 4 with 1 and 3: accepted
alternative 2 has it: refused
alternative 1 has 5: refused
alternative 3 has it: refused
alternative 1 has none: accepted
alternative 2 has none: refused
the query has none, by the first: refused
the query has none, by the first twice: refused
-/
#guard_msgs in
run_elab do
  let verdict (what : String) (c : MetaM NegShow.Claim) : MetaM String := do
    return s!"{what}: {match ← NegFind.confirms? (← c) with | none => "accepted" | some .refused => "refused" | some w => w.text}"
  let a ← NegShow.ask (← `(coins.replyAny (Request.any (coins.input 22)) runC)) NegFind.findCmd
  let t ← NegFind.Target.of a
  let k ← t.known
  let c := M178Find.claimYes t k
  let yes := [← verdict "alternative 1 has 4 with 1 and 3" (c 0 [1, 3] 4), ← verdict "alternative 2 has it" (c 1 [1, 3] 4), ← verdict "alternative 1 has 5" (c 0 [1, 3] 5), ← verdict "alternative 3 has it" (c 2 [1, 3] 4)]
  let a ← NegShow.ask (← `(coins.replyAny (Request.any (coins.input 7)) runC)) NegFind.findCmd
  let t ← NegFind.Target.of a
  let k ← t.known
  let .ok (.choice _ _ none [some w, none]) ← NegFind.problem a | throwError "another request"
  let asked := M178Find.anyResult t k
  let .no D := (M182Retry.look w.names.length w.rows NegFind.commandLimits ()).1 | throwError "no contradiction"
  let l : NegFind.Lacking := ⟨w.names, w.rows, D⟩
  logInfo ("\n".intercalate (yes ++ [← verdict "alternative 1 has none" (asked.claimPart 0 l), ← verdict "alternative 2 has none" (asked.claimPart 1 l), ← verdict "the query has none, by the first" (M178Find.claimNo t k [l]),
    ← verdict "the query has none, by the first twice" (M178Find.claimNo t k [l, l])]))

/-! ## The alternatives that are read can't speak for the query

The first alternative has no result, the second isn't read, and the query has one. -/

/-- `(1 ≤ 0 &> 0) <|> (match 0 with | 0 => 0 | w + 1 => w)`. -/
def blind : Tm [] .nat := .choice (.guard (.atom .le [] 1) .nzero) (.caseNat .nzero .nzero (.var .here))

theorem blind_open :
    M163Any.anyRows .nil (.guard (.atom .le [] 1) .nzero : Tm [] .nat) ≠ none ∧ ¬ M33First.Yes .nil (.guard (.atom .le [] 1) .nzero : Tm [] .nat) .any ∧
      M163Any.anyRows .nil (.caseNat .nzero .nzero (.var .here) : Tm [] .nat) = none ∧ M33First.Yes .nil blind .any := by
  refine ⟨by decide, fun ⟨v, ht, h⟩ => ?_, by decide, M190Ways.into (i := 1) rfl ⟨.nzero, .nzero, .caseNZero .nzero .nzero⟩⟩
  cases h with
  | bot => cases ht
  | guard hc _ => cases hc with | atom hs hr => cases hs; cases hr

/-! ## No proof uses the axiom of choice -/

/--
info: 'Cleap.Bridge.M190Ways.into' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M190Ways.into
/--
info: 'Cleap.Bridge.M190Ways.perm_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M190Ways.perm_iff
/--
info: 'Cleap.Bridge.M190Ways.unread_any' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M190Ways.unread_any
/--
info: 'Cleap.Bridge.M190Ways.unread_value' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M190Ways.unread_value
/--
info: 'Cleap.Tests.M190Tests.blind_open' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms blind_open

end Cleap.Tests.M190Tests
