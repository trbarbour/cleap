import Cleap.Bridge.M180Client
import Cleap.Bridge.M188Client
import Cleap.Bridge.M198Client
import Cleap.Bridge.M198Seek
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M198Tests: what an incomplete repair leaves open (step M198)

doc/TASK-LEAN-AFTER-1508.md M198; doc/reports/REPORT-M198.md, doc/reports/REPORT-M198A.md. `#logic_neg_find (changing := x)` has these words since step M198A. The replies are computed again in each build. `scripts/m198` has many more, judged without Lean.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M180Client Cleap.Bridge.M198Client Cleap.Bridge.M180Nearest Cleap.Bridge.M198Gaps
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (inputs)
open Cleap.Bridge.M167Repair (Works)
open Cleap.Bridge.M178Ways (ways)

namespace Cleap.Tests.M198Tests

section Replies

open Lean Meta Elab Command

/-- The line about input `x`, with every question of each alternative, upwards and downwards: how far it went, and `no`, the distance of a number, or `stop`. -/
def line (e : TermElabM Term) (x : Name) (shown : Bool := true) (lim : M92Joint.Limits := NegFind.commandLimits) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  let some c ← M198Seek.change a (← NegFind.Change.named a x) lim | logInfo "not read"
  let asked (xs : List M198Seek.Asking) := xs.reverse.map fun q => s!"{(q.range.map toString).getD "all"} {match q.ending with | .no => "no" | .yes d => s!"at {d}" | .stopped _ => "stop"}"
  logInfo s!"{c.text (toString x) shown}\n{c.asked.1.map asked}\n{c.asked.2.map asked}"

/-! **Two alternatives stop for different reasons**, and each has numbers of its own. The first one was asked down to 5 only, so nothing was asked about 4. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 3, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 3
need: 3 less is enough (3), by alternative 3 of 3; at least 1 less is needed (5), and whether a smaller change is enough is undecided, since alternative 1 of 3 is open from 5 down to 4 (asked down to 5, the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (500 steps; 300 divisions; 40 facts); beyond 5 it wasn't asked) and alternative 2 of 3 is open at 4 (asked down to 4, the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts))
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) twoStops.replyAny (Request.any (twoStops.input 6)) ⟨0, defaultSchedule, 2⟩
/--
info: need: 3 less is enough (3), by alternative 3 of 3; at least 1 less is needed (5), and whether a smaller change is enough is undecided, since alternative 1 of 3 is open from 5 down to 4 (asked down to 5, the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (500 steps; 300 divisions; 40 facts); beyond 5 it wasn't asked) and alternative 2 of 3 is open at 4 (asked down to 4, the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts))
[[all no], [all no], [all no]]
[[all stop, 0 no, 2 stop, 2 stop, 0 no, 1 stop], [all stop, 0 no, 2 stop, 2 stop, 0 no, 1 no, 2 stop], [all at 6, 0 no, 2 no, 4 at 4, 3 at 3]]
-/
#guard_msgs in
run_elab line `(twoStops.replyAny (Request.any (twoStops.input 6)) ⟨0, defaultSchedule, 2⟩) `need

/-! **A far number is found, and then a nearer question stops.** Until step M198A the command didn't mention the 0. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 3·w + 1 ≤ 0
need: 8 less is enough (0); at least 1 less is needed (7), and whether a smaller change is enough is undecided, since it is open from 7 down to 1 (asked down to 6, the first search reached its limits (2000 steps; 1000 divisions), and no second search is made after the limit for steps; beyond 6 it wasn't asked)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) farFirst.replyAny (Request.any (farFirst.input 8)) ⟨0, defaultSchedule, 2⟩
/--
info: need: 8 less is enough (0); at least 1 less is needed (7), and whether a smaller change is enough is undecided, since it is open from 7 down to 1 (asked down to 6, the first search reached its limits (2000 steps; 1000 divisions), and no second search is made after the limit for steps; beyond 6 it wasn't asked)
[[all no]]
[[all at 8, 0 no, 2 stop]]
-/
#guard_msgs in
run_elab line `(farFirst.replyAny (Request.any (farFirst.input 8)) ⟨0, defaultSchedule, 2⟩) `need

/-! **An alternative that isn't read** is open as a whole, and the other one still has a number. The plain reply knows nothing of today's 6 then, and the line says so first (step M211A). -/
/--
info: undecided by the fast search:
alternative 1 of 2 has no result, since these can't hold together (checked by the kernel):
  guard 1: 6 ≤ a
  guard 2: a ≤ 3
alternative 2 of 2 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 2 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
need: the fast search hasn't decided about 6 itself; whether more helps is undecided, since alternative 2 of 2 is open from 7 on (it isn't a plain list of guards with a sum as its result); 3 less is enough (3), by alternative 1 of 2; whether a smaller change is enough is undecided, since alternative 2 of 2 is open from 5 down to 4 (it isn't a plain list of guards with a sum as its result)
-/
#guard_msgs in
#logic_neg_find (changing := need) unread.replyAny (Request.any (unread.input 6)) ⟨0, defaultSchedule, 2⟩
/--
info: need: the fast search hasn't decided about 6 itself; whether more helps is undecided, since alternative 2 of 2 is open from 7 on (it isn't a plain list of guards with a sum as its result); 3 less is enough (3), by alternative 1 of 2; whether a smaller change is enough is undecided, since alternative 2 of 2 is open from 5 down to 4 (it isn't a plain list of guards with a sum as its result)
[[all no], []]
[[all at 6, 0 no, 2 no, 4 at 4, 3 at 3], []]
-/
#guard_msgs in
run_elab line `(unread.replyAny (Request.any (unread.input 6)) ⟨0, defaultSchedule, 2⟩) `need (shown := false)

/-! **A complete answer has the words that it had before**, for any result and for one number. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: 6·x ≤ 8
  guard 2: 8 ≤ 6·x
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ x
  guard 2: 10·x ≤ 8
size: exactly 2 more is enough (10), by alternative 2 of 2; exactly 2 less is enough (6), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) boxes.replyAny (Request.any (boxes.input 8)) M180Client.run
/--
info: size: exactly 2 more is enough (10), by alternative 2 of 2; exactly 2 less is enough (6), by alternative 1 of 2
[[all at 10, 0 no, 2 no, 6 at 4, 3 no], [3 at 2, 0 no, 1 no]]
[[all at 2, 0 no, 1 no], [1 no]]
-/
#guard_msgs in
run_elab line `(boxes.replyAny (Request.any (boxes.input 8)) M180Client.run) `size
/--
info: size, for the result 2: exactly 2 more is enough (10), by alternative 2 of 2
[[all at 4, 0 no, 2 no, 3 no], [3 at 2, 0 no, 1 no]]
[[all no], [all no]]
-/
#guard_msgs in
run_elab line `(boxes.reply (Request.value (boxes.input 8) (.ofNat 2)) M180Client.run) `size

/-! With a table of one bit nothing is known. Upwards the numbers have no end. -/
/--
info: size: whether more helps is undecided, since alternative 1 of 2 is open from 9 on (asked about 8 alone, the first search reached its limits (numbers of 1 bits in a table, where about 4 were needed), and no second search is made after the limit for the numbers in a table) and alternative 2 of 2 is open from 9 on (asked about 8 alone, the first search reached its limits (numbers of 1 bits in a table, where about 4 were needed), and no second search is made after the limit for the numbers in a table); whether less helps is undecided, since alternative 1 of 2 is open from 7 down to 0 (asked about 8 alone, the first search reached its limits (numbers of 1 bits in a table, where about 4 were needed), and no second search is made after the limit for the numbers in a table) and alternative 2 of 2 is open from 7 down to 0 (asked about 8 alone, the first search reached its limits (numbers of 1 bits in a table, where about 4 were needed), and no second search is made after the limit for the numbers in a table)
[[all stop, 0 stop], [all stop, 0 stop]]
[[all stop, 0 stop], [all stop, 0 stop]]
-/
#guard_msgs in
run_elab line `(boxes.replyAny (Request.any (boxes.input 8)) M180Client.run) `size (lim := { NegFind.limits with caps := { table := 1, rounds := 1, final := 1 } })

end Replies

/-! ## By hand, for `boxes` at 8 -/

local notation "boxes!" => boxes.negQuery.body
def at8 : Nums [.nat] := .cons (some 8) .nil

/-- As in step M180's tests: `x` is unknown 0 and `size` is unknown 1. From `6x ≤ 11` comes `x ≤ 1`, so `6x ≤ 6`. -/
def six : Derivation := ⟨[⟨.sum [(1, .row 5), (1, .row 1)], ([6, 0], -11)⟩, ⟨.div 6 (.line 0), ([1, 0], -1)⟩, ⟨.sum [(1, .row 2), (1, .row 4), (6, .line 1)], ([0, 0], 2)⟩], .line 2⟩
/-- `9 ≤ 10x = size ≤ 8`, for the second alternative only up to 8. -/
def ten : Derivation := ⟨[⟨.sum [(1, .row 5), (10, .row 0), (1, .row 1)], ([0, 0], 2)⟩], .line 0⟩

def parts : Parts := ⟨[.before 12, .before 9], some (12, 0)⟩

/-- **The parts keep both exclusions**: the first alternative up to 12, where it has a result, and the second one up to 9. -/
theorem parts_boxes : parts? at8 boxes! 0 .atLeast [some (.upTo 12 six none), some (.upTo 9 ten none)] (some ⟨0, 12, [2]⟩) = .ok parts := rfl

/-- **So the gap is 9 to 11, and it is the second alternative's.** -/
theorem gaps_boxes : parts.gaps .atLeast 8 = [none, some ⟨9, some 12⟩] := rfl

theorem at8_reads : Reads (Inp.env (boxes.input 8)) at8 := M50Numbers.Reads.number (ρ := .nil) (ns := .nil) (fun x => nomatch x) 8

/-- 12 is enough. That a number in the gap has a result, here 10, is all that keeps it from being the nearest. -/
theorem not_nearest : ¬ Least (Inp.env (boxes.input 8)) boxes! 0 .atLeast (some 12) := fun h =>
  have ten : Works (Inp.env (boxes.input 8)) boxes! 0 .atLeast 10 :=
    (nearest_ok at8_reads (fs := [none, none]) (plan := some ⟨1, 10, [1]⟩) (a := .enough 10 1 none) rfl).2.1.works
  absurd (h 10 ten) (by decide)

/-- **An open alternative leaves every other number open**, upwards without an end and downwards as far as 0. -/
theorem all_open : gap? .atLeast 8 none .unknown = some ⟨9, none⟩ ∧ gap? .atMost 8 none .unknown = some ⟨7, none⟩ ∧ gap? .atMost 0 none .unknown = none := ⟨rfl, rfl, rfl⟩

/-- Nothing is open where the exclusion reaches the number that is enough, goes beyond it, or has no end. -/
theorem closed : gap? .atLeast 8 (some 12) (.before 12) = none ∧ gap? .atLeast 8 (some 12) (.before 20) = none ∧ gap? .atMost 8 (some 3) (.before 2) = none ∧ gap? .atMost 8 none .all = none := ⟨rfl, rfl, rfl, rfl⟩

/-- **No number is left** below 0 or between neighbours. Then "exactly" may be said although nothing was excluded, and this is step M208's second point: `strongest`. -/
theorem none_left : (⟨[.unknown], some (7, 0)⟩ : Parts).gaps .atMost 8 = [none] ∧ (⟨[.unknown, .unknown], some (9, 1)⟩ : Parts).gaps .atLeast 8 = [none, none] ∧ (⟨[.unknown], none⟩ : Parts).gaps .atMost 0 = [none] := ⟨rfl, rfl, rfl⟩

/-- With one number between them there is a gap. -/
theorem one_left : (⟨[.unknown], some (6, 0)⟩ : Parts).gaps .atMost 8 = [some ⟨7, some 6⟩] := rfl

/-- **Refused**: evidence that doesn't reach so far, that is for the other alternative, or too little of it, and a number that isn't enough. -/
theorem refused : [parts? at8 boxes! 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none)] none, parts? at8 boxes! 0 .atLeast [some (.upTo 9 ten none), some (.upTo 9 ten none)] none,
    parts? at8 boxes! 0 .atLeast [some (.upTo 12 six none)] none, parts? at8 boxes! 0 .atLeast [none, none] (some ⟨0, 10, [1]⟩)].all (· matches .error _) = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M198Gaps.least_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms least_iff
/-- info: 'Cleap.Bridge.M198Gaps.parts_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parts_reading
/-- info: 'Cleap.Bridge.M198Gaps.no_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_gap
/-- info: 'Cleap.Bridge.M198Gaps.strongest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms strongest
/-- info: 'Cleap.Bridge.M198Gaps.gap_adjacent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gap_adjacent
/-- info: 'Cleap.Bridge.M198Seek.one_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M198Seek.one_same
/-- info: 'Cleap.Tests.M198Tests.not_nearest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms not_nearest

end Cleap.Tests.M198Tests
