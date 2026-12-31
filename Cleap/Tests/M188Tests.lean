import Cleap.Bridge.M188Client
import Cleap.Bridge.M188Seek
import Cleap.Bridge.M171Client
import Cleap.Bridge.M189Client

/-!
# Cleap.Tests.M188Tests: how an input has to change so that one requested number is a result (steps M188 and M188A)

doc/TASK-LEAN-AFTER-1440.md M188; doc/reports/REPORT-M188.md, doc/reports/REPORT-M188A.md. The replies are computed again in each build. `scripts/m188` has many more, judged without Lean.
-/

open Cleap.Source (Total Derives Val)
open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M180Client Cleap.Bridge.M188Client Cleap.Bridge.M180Nearest Cleap.Bridge.M188Fixed
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M167Repair (Found)

namespace Cleap.Tests.M188Tests

/-! ## Replies -/

/-! **Another number than for any result.** For any result the nearest sizes are 6 and 10. The result 2 is at 10, and the result 3 only at 18. -/
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: 6·x ≤ 8
  guard 2: 8 ≤ 6·x
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ x
  guard 2: 10·x ≤ 8
size, for the result 2: exactly 2 more is enough (10), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) boxes.reply (.value (boxes.input 8) (.ofNat 2)) run
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: 6·x ≤ 8
  guard 2: 8 ≤ 6·x
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ x
  guard 2: 10·x ≤ 8
size, for the result 3: exactly 10 more is enough (18), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) boxes.reply (.value (boxes.input 8) (.ofNat 3)) run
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
#logic_neg_find (changing := size) boxes.replyAny (Request.any (boxes.input 8)) run

/-! **Reversed alternatives**: the same numbers, by the other alternative. -/
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ x
  guard 2: 10·x ≤ 8
alternative 2 of 2, since these can't hold together:
  guard 2: 6·x ≤ 8
  guard 2: 8 ≤ 6·x
size, for the result 2: exactly 2 more is enough (10), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) turned.reply (.value (turned.input 8) (.ofNat 2)) run

/-! **An impossible target**, though other numbers are results at other sizes. -/
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: 6·x ≤ 8
  guard 2: 8 ≤ 6·x
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ x
  guard 2: 10·x ≤ 8
size, for the result 5: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) boxes.reply (.value (boxes.input 8) (.ofNat 5)) run

/-! **Zero**, as the requested number and as the new number of the input. From 4 the distance is 1 both ways, by two alternatives. -/
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: 1 ≤ r
  the requested value: r ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 1: r + 1 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 1: 4 ≤ 0
stock, for the result 0: exactly 1 more is enough (5), by alternative 2 of 3; exactly 1 less is enough (3), by alternative 1 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := stock) rest.reply (.value (rest.input 4) (.ofNat 0)) run
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: r + 2 ≤ 0
alternative 2 of 3, since these can't hold together:
  guard 1: r + 4 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 1: 1 ≤ 0
stock, for the result 0: exactly 2 more is enough (3), by alternative 1 of 3; exactly 1 less is enough (0), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := stock) rest.reply (.value (rest.input 1) (.ofNat 0)) run

/-! **A tie**: with at most 6, both alternatives have the cost 6. The first one is named. -/
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: v ≤ 3
  guard 2: 43 ≤ 7·v
alternative 2 of 2, since these can't hold together:
  guard 1: v ≤ 3
  guard 2: 43 ≤ 4·v
people, for the result 6: exactly 31 less is enough (12), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := people) ride.reply (.value (ride.input 43 3) (.ofNat 6)) run
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: v ≤ 6
  guard 2: 60 ≤ 7·v
alternative 2 of 2, since these can't hold together:
  guard 1: v ≤ 6
  guard 2: 60 ≤ 4·v
people, for the result 6: exactly 18 less is enough (42), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := people) ride.reply (.value (ride.input 60 6) (.ofNat 6)) run

/-! **A nearer alternative that is open**: 1 is enough, but it isn't called exact. The first search uses up its steps, and there is no second one. -/
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 3
need, for the result 1: exactly 5 less is enough (1), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) M189Client.parts.reply (.value (M189Client.parts.input 6) (.ofNat 1)) run

/-! Here only the second search closes the nearer alternative (step M189A). For the number 3 the first one does. Both answers are exact. -/
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 3
need, for the result 1: exactly 5 less is enough (1), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) nearer.reply (.value (nearer.input 6) (.ofNat 1)) run
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 3
need, for the result 3: exactly 3 less is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) nearer.reply (.value (nearer.input 6) (.ofNat 3)) run

/-! **Without a choice** no alternative is named. -/
/--
info: this value is excluded, since these can't hold together:
  guard 2: a ≤ 2
  guard 3: b ≤ 2
  the requested value: 7 ≤ a + b
cap, for the result 7: exactly 2 more is enough (4)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := cap) total.reply (.value (total.input 3 2) (.ofNat 7)) run
/--
info: this value is excluded, since these can't hold together:
  guard 5: 7 ≤ aMon + bMon
  guard 8: aMon + bMon ≤ aTue + bTue + 2
  the requested value: aMon + aTue + bMon + bTue ≤ 4
needMon, for the result 4: exactly 7 less is enough (0)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := needMon) M171Client.shared.reply (.value (M171Client.shared.input 7 13 2) (.ofNat 4)) run

/-! **Nothing is said about a change** where the number is a result already, and where the table was asked. **For any result** the line is another one: 10 has a result, and so has 6. -/
/--
info: has a result: 2, by alternative 1 of 2, with x = 2
size: no change is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) boxes.reply (.value (boxes.input 12) (.ofNat 2)) run
/--
info: asked the query's table, as `#logic_neg_show` does, since its choices give 9 alternatives, more than the fast search takes:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 1 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
lo: how it has to change is only said where the fast search answers
-/
#guard_msgs in
#logic_neg_find (changing := lo) nine.reply (.value (nine.input 14) (.ofNat 3)) run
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
#logic_neg_find (changing := size) boxes.replyAny (Request.any (boxes.input 8)) run

section Search

open Lean Meta Elab Command

/-- What the search and the kernel say about input `x`, and the searches in each alternative, upwards and downwards. -/
def line (e : TermElabM Term) (x : Name) (lim : M92Joint.Limits := NegFind.commandLimits) : TermElabM Unit := do
  let some w ← M188Seek.Wanted.of (← NegShow.ask (← e)) | logInfo "no requested value"
  match ← M188Seek.change w (← NegFind.Change.named (← NegShow.ask (← e)) x) lim with
  | some c => logInfo s!"{M188Seek.line (toString x) w.m c}. Searches: {c.cost.1.map (·.1)}, {c.cost.2.map (·.1)}"
  | none => logInfo "not read"

/-! Four and eight alternatives, more than eight, and searches that all stop. -/
/-- info: hi, for the result 10: exactly 10 more is enough (12), by alternative 3 of 4. Searches: [7, 1, 6, 1], [1, 1, 1, 1] -/
#guard_msgs in
run_elab line `(pairUp.reply (.value (pairUp.input 9 2) (.ofNat 10)) run) `hi
/-- info: lo, for the result 12: exactly 2 less is enough (12), by alternative 4 of 8. Searches: [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 4, 1, 1, 1, 1] -/
#guard_msgs in
run_elab line `(eight.reply (.value (eight.input 14) (.ofNat 12)) run) `lo
/-- info: not read -/
#guard_msgs in
run_elab line `(nine.reply (.value (nine.input 14) (.ofNat 3)) run) `lo
/-- info: size, for the result 2: whether more helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits) and alternative 2 of 2 is open (the fast search reached one of its own limits); whether less helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits) and alternative 2 of 2 is open (the fast search reached one of its own limits). Searches: [2, 2], [2, 2] -/
#guard_msgs in
run_elab line `(boxes.reply (.value (boxes.input 8) (.ofNat 2)) run) `size { NegFind.limits with caps := { table := 1, rounds := 1, final := 1 } }

end Search

/-! ## By hand, for `boxes` at 8 and the number 2 -/

local notation "boxes!" => boxes.negQuery.body
def at8 : Nums [.nat] := .cons (some 8) .nil

/-- `x` is unknown 0 and `size` is unknown 1. The rows 4 and 5 are the guard "the result is 2", then come `8 ≤ size` and `size ≤ 11`. `12 ≤ 6x = size ≤ 11`. -/
def six : Derivation := ⟨[⟨.sum [(1, .row 1), (6, .row 5), (1, .row 7)], ([0, 0], 1)⟩], .line 0⟩
/-- `10 ≤ 10x = size ≤ 9`. -/
def ten : Derivation := ⟨[⟨.sum [(10, .row 0), (1, .row 1), (1, .row 7)], ([0, 0], 1)⟩], .line 0⟩

/-- **The nearest over both**: the first alternative is excluded up to 12, the second one up to 10, and it has the result 2 there. -/
theorem nearest : nearest? at8 (pin 2 boxes!) 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none)] (some ⟨1, 10, [1]⟩) = .ok (.exactly 10 1) := by with_unfolding_all rfl

/-- What that says about the query itself. **The same value stands before and after the change.** -/
theorem nearest_means : Derives (put (Inp.env (boxes.input 8)) 0 10) boxes! (.ofNat 2) ∧ ∀ m, 8 ≤ m → Derives (put (Inp.env (boxes.input 8)) 0 m) boxes! (.ofNat 2) → 10 ≤ m :=
  have h := for_pin (nearest_ok (ρ := Inp.env (boxes.input 8)) (M50Numbers.Reads.number (ρ := .nil) (ns := .nil) (fun x => nomatch x) 8) nearest)
  ⟨h.2.1.2, fun m hm hv => h.1.2.2 m ⟨hm, hv⟩⟩

/-- **Asked again** at 10, the value is a result. -/
theorem again_at_10 : M33First.Yes (put (Inp.env (boxes.input 8)) 0 10) boxes! (.value (.ofNat 2) (Total.ofNat 2)) := nearest_means.1

/-- **Refused**: the plan of another number (at 6 the result is 1, at 12 it is 2 but not by this alternative), and the evidence for another number. -/
theorem refused : nearest? at8 (pin 2 boxes!) 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none)] (some ⟨1, 12, [2]⟩) = .error .plan ∧
    nearest? at8 (pin 2 boxes!) 0 .atMost [none, none] (some ⟨0, 6, [1]⟩) = .error .plan ∧
    (nearest? at8 (pin 1 boxes!) 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none)] (some ⟨1, 10, [1]⟩) matches .error (.way _)) = true := by with_unfolding_all exact ⟨rfl, rfl, rfl⟩

/-- **An open competitor takes "exactly" away.** -/
theorem competitor : nearest? at8 (pin 2 boxes!) 0 .atLeast [none, some (.upTo 10 ten none)] (some ⟨1, 10, [1]⟩) = .ok (.enough 10 1 none) := by with_unfolding_all rfl

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M188Fixed.pin_derives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pin_derives
/-- info: 'Cleap.Bridge.M188Fixed.ways_pin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ways_pin
/-- info: 'Cleap.Bridge.M188Fixed.fixed_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fixed_reading
/-- info: 'Cleap.Bridge.M188Fixed.no_nearer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms no_nearer
/-- info: 'Cleap.Tests.M188Tests.nearest_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nearest_means

end Cleap.Tests.M188Tests
