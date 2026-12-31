import Cleap.Bridge.M180Client
import Cleap.Bridge.M183Client
import Cleap.Bridge.M183Seek
import Cleap.Bridge.M200Client
import Cleap.Bridge.M200Seek
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M200Tests: a second change under a first one, over all alternatives (step M200)

doc/TASK-LEAN-AFTER-1508.md M200; doc/reports/REPORT-M200.md. The replies are computed again in each build. `scripts/m200` has many more, judged without Lean.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M200Client Cleap.Bridge.M180Nearest Cleap.Bridge.M200Choices
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M172Fixed (Given)

namespace Cleap.Tests.M200Tests

section Replies

open Lean Meta Elab Command

/-- Once input `x` is `b`, how input `y` has to change. -/
def line (e : TermElabM Term) (x : Name) (b : Nat) (y : Name) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  let (j, i) := (← NegFind.Change.named a x, ← NegFind.Change.named a y)
  logInfo (((← M200Seek.second a ⟨j, b⟩ i NegFind.commandLimits).map (·.text (toString x) b (toString y))).getD "not read")

/-! **A larger first change can need a larger second one, and then a smaller one again**: a size of 4 needs more weight than a size of 3, and a size of 5 less than 4, by the other alternative. -/
/-- info: with size = 3: weight: exactly 3 more is enough (9), by alternative 1 of 2 -/
#guard_msgs in
run_elab line `(parcel.replyAny (Request.any (parcel.input 2 6)) M180Client.run) `size 3 `weight
/-- info: with size = 4: weight: exactly 6 more is enough (12), by alternative 1 of 2 -/
#guard_msgs in
run_elab line `(parcel.replyAny (Request.any (parcel.input 2 6)) M180Client.run) `size 4 `weight
/-- info: with size = 5: weight: exactly 5 more is enough (11), by alternative 2 of 2 -/
#guard_msgs in
run_elab line `(parcel.replyAny (Request.any (parcel.input 2 6)) M180Client.run) `size 5 `weight

/-! Written again with a size of 4, the command says the same. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: 6 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
weight: exactly 6 more is enough (12), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := weight) parcel.replyAny (Request.any (parcel.input 4 6)) M180Client.run

/-! **The other way round.** With a weight of 12 a size of 3 is enough already, so nearer than the 4 that needed the 12. -/
/-- info: with weight = 12: size: exactly 1 more is enough (3), by alternative 1 of 2 -/
#guard_msgs in
run_elab line `(parcel.replyAny (Request.any (parcel.input 2 6)) M180Client.run) `weight 12 `size

/-! The first change alone is enough, or makes it impossible. -/
/-- info: with size = 3: no change of weight is needed, by alternative 1 of 2 -/
#guard_msgs in
run_elab line `(parcel.replyAny (Request.any (parcel.input 2 9)) M180Client.run) `size 3 `weight
/-- info: with size = 1: weight: no number helps while the other inputs stay as they are -/
#guard_msgs in
run_elab line `(parcel.replyAny (Request.any (parcel.input 2 9)) M180Client.run) `size 1 `weight

/-! **Two ties**: both directions are equally far, by different alternatives; and two alternatives have the same number, where the first one is named. -/
/-- info: with lid = 0: size: exactly 2 more is enough (10), by alternative 2 of 2; exactly 2 less is enough (6), by alternative 1 of 2. Both are equally far -/
#guard_msgs in
run_elab line `(crates.replyAny (Request.any (crates.input 8 1)) M180Client.run) `lid 0 `size
/-- info: with people = 12: most: exactly 1 more is enough (3), by alternative 1 of 2 -/
#guard_msgs in
run_elab line `(M180Client.ride.replyAny (Request.any (M180Client.ride.input 13 2)) M180Client.run) `people 12 `most

/-! **An alternative that isn't read** takes "exactly" away. The number of the other one is still enough. -/
/-- info: with most = 7: need: whether more helps is undecided, since alternative 2 of 2 is open (the alternative couldn't be read); 2 less is enough (7), by alternative 1 of 2; whether a smaller change is enough is undecided, since alternative 2 of 2 is open (the alternative couldn't be read) -/
#guard_msgs in
run_elab line `(unread.replyAny (Request.any (unread.input 9 2)) M180Client.run) `most 7 `need

/-! An alternative whose searches stop does too, and there is a bound. -/
/-- info: with cap = 4: need: 5 less is enough (3), by alternative 2 of 2; at least 3 less is needed (5), and whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits) -/
#guard_msgs in
run_elab line `(hard.replyAny (Request.any (hard.input 8 1)) M180Client.run) `cap 4 `need

/-! Without a choice the line is step M183's. -/
/-- info: with hours = 9: money: exactly 55 more is enough (155) -/
#guard_msgs in
run_elab line `(M183Client.shift.replyAny (Request.any (M183Client.shift.input 8 100)) M180Client.run) `hours 9 `money

end Replies

/-! ## By hand, for `parcel` at a size of 2 and a weight of 6 -/

local notation "parcel!" => parcel.negQuery.body
/-- The last input comes first: `weight` is input 0, and `size` is input 1. -/
def today : Nums [.nat, .nat] := .cons (some 6) (.cons (some 2) .nil)

theorem today_reads : Reads (Inp.env (parcel.input 2 6)) today :=
  M50Numbers.Reads.number (M50Numbers.Reads.number (ρ := .nil) (ns := .nil) (fun x => nomatch x) 2) 6

/-- Each alternative has two rows, then comes `6 ≤ weight`, and then that the weight is short of the number. The second row says how much is needed at least. -/
def short : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 3)], ([0], 1)⟩], .line 0⟩
/-- A bag for a size below 5. -/
def small (k : Int) : Derivation := ⟨[⟨.sum [(1, .row 0)], ([0], k)⟩], .line 0⟩

/-- **At a size of 3, 4 and 5 the nearest weight is 9, 12 and 11**, the last one by the other alternative. -/
theorem weights : chosen? today parcel! ⟨1, 3⟩ 0 .atLeast [some (.upTo 9 short none), some (.never (small 2))] (some ⟨0, 9, []⟩) = .ok (.exactly 9 0) ∧
    chosen? today parcel! ⟨1, 4⟩ 0 .atLeast [some (.upTo 12 short none), some (.never (small 1))] (some ⟨0, 12, []⟩) = .ok (.exactly 12 0) ∧
    chosen? today parcel! ⟨1, 5⟩ 0 .atLeast [some (.upTo 11 ⟨[⟨.sum [(1, .row 1), (1, .row 3)], ([0], 5)⟩], .line 0⟩ none), some (.upTo 11 short none)] (some ⟨1, 11, []⟩) = .ok (.exactly 11 1) := ⟨rfl, rfl, rfl⟩

/-- **So a larger first change can make the second one worse, and a still larger one better.** All three are about the query itself. -/
theorem worse : Given.Over ⟨1, 3⟩ (Inp.env (parcel.input 2 6)) parcel! 0 .atLeast (.exactly 9 0) ∧ Given.Over ⟨1, 4⟩ (Inp.env (parcel.input 2 6)) parcel! 0 .atLeast (.exactly 12 0) ∧
    Given.Over ⟨1, 5⟩ (Inp.env (parcel.input 2 6)) parcel! 0 .atLeast (.exactly 11 1) :=
  ⟨chosen_ok today_reads weights.1, chosen_ok today_reads weights.2.1, chosen_ok today_reads weights.2.2⟩

/-- **The other way round** the 4 isn't found again: with a weight of 12, any answer about the size is at 4 or nearer, whatever its evidence. -/
theorem back {k v : Nat} (h : Given.Over ⟨0, 12⟩ (Inp.env (parcel.input 2 6)) parcel! 1 .atLeast (.exactly k v)) : k ≤ 4 := reversed worse.2.1 (by decide) h

/-- **An open alternative takes "exactly" away**, whichever it is, also where it could never have a result. -/
theorem open_sibling : chosen? today parcel! ⟨1, 4⟩ 0 .atLeast [some (.upTo 12 short none), none] (some ⟨0, 12, []⟩) = .ok (.enough 12 0 none) ∧
    chosen? today parcel! ⟨1, 4⟩ 0 .atLeast [none, some (.never (small 1))] (some ⟨0, 12, []⟩) = .ok (.enough 12 0 none) := ⟨rfl, rfl⟩

/-- **Refused**: the same input twice, an input that isn't there, the evidence and the plan for another first number, and a plan of the other alternative. -/
theorem refused : [chosen? today parcel! ⟨0, 4⟩ 0 .atLeast [some (.upTo 12 short none), some (.never (small 1))] (some ⟨0, 12, []⟩),
    chosen? today parcel! ⟨2, 4⟩ 0 .atLeast [some (.upTo 12 short none), some (.never (small 1))] (some ⟨0, 12, []⟩),
    chosen? today parcel! ⟨1, 3⟩ 0 .atLeast [some (.upTo 12 short none), some (.never (small 1))] (some ⟨0, 12, []⟩),
    chosen? today parcel! ⟨1, 4⟩ 0 .atLeast [some (.upTo 9 short none), some (.never (small 1))] (some ⟨0, 9, []⟩),
    chosen? today parcel! ⟨1, 4⟩ 0 .atLeast [some (.upTo 12 short none), some (.never (small 1))] (some ⟨1, 12, []⟩)].all (· matches .error _) = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M200Choices.chosen_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chosen_reading
/-- info: 'Cleap.Bridge.M200Choices.reentered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reentered
/-- info: 'Cleap.Bridge.M200Choices.exact_every' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exact_every
/-- info: 'Cleap.Bridge.M200Choices.reversed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms reversed
/-- info: 'Cleap.Bridge.M200Choices.now_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms now_ok
/-- info: 'Cleap.Tests.M200Tests.worse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms worse

end Cleap.Tests.M200Tests
