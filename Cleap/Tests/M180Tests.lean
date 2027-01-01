import Cleap.Bridge.M180Client
import Cleap.Bridge.M189Client
import Cleap.Bridge.M171Client

/-!
# Cleap.Tests.M180Tests: the nearest change of an input over all alternatives (steps M180 and M180A)

doc/TASK-LEAN-AFTER-1379.md M180; doc/reports/REPORT-M180.md, doc/reports/REPORT-M180A.md. The replies are computed again in each build. `scripts/m180` has many more, judged without Lean.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M180Client Cleap.Bridge.M180Nearest
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M167Repair (Found)
open Cleap.Bridge.M178Ways (ways)

namespace Cleap.Tests.M180Tests

/-! ## Replies -/

/-! A larger number by one alternative, a smaller one by the other. -/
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

/-! With 3 at most both can take 9 people. That is a tie, and the first one is named. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: v ≤ 2
  guard 3: 3 ≤ v
alternative 2 of 2, since these can't hold together:
  guard 1: v ≤ 2
  guard 2: 9 ≤ 4·v
most: exactly 1 more is enough (3), by alternative 1 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := most) ride.replyAny (Request.any (ride.input 9 2)) run

/-! No alternative helps, for any number. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 2: 2·x ≤ 2·y + 1
  guard 2: 2·y + 1 ≤ 2·x
alternative 2 of 2, since these can't hold together:
  guard 2: 3·x ≤ 3·y + 1
  guard 2: 3·y + 1 ≤ 3·x
extra: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := extra) odd.replyAny (Request.any (odd.input 3)) run

/-! The first search leaves the first alternative open from 5 on. The second one closes it (step M189A), so 3 is exact. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 3
need: exactly 3 less is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) late.replyAny (Request.any (late.input 6)) run

/-! Here the first search leaves it open from 2 on. That is behind the 3, so 3 was exact without a second search. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 4 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 3
need: exactly 3 less is enough (3), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) behind.replyAny (Request.any (behind.input 6)) run

/-! Downwards only an alternative is left that the first search leaves open. The second one shows that it has no number. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 3 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
need: exactly 1 more is enough (9), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) alone.replyAny (Request.any (alone.input 8)) run

/-! **An open alternative.** Both searches stop on it from 5 on (since step M189A there is a second one). So 3 is enough, but **it isn't called exact**. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 6 ≤ a
  guard 2: a ≤ 3
need: 3 less is enough (3), by alternative 2 of 2; at least 1 less is needed (5), and whether a smaller change is enough is undecided, since alternative 1 of 2 is open from 5 down to 4 (asked down to 5, the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (500 steps; 300 divisions; 40 facts); beyond 5 it wasn't asked)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) M189Client.parts.replyAny (Request.any (M189Client.parts.input 6)) run

/-! Only the open alternative is left downwards: no number, but a bound. -/
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 1: 3 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: 1 ≤ 0
need: exactly 1 more is enough (9), by alternative 2 of 2; at least 3 less is needed (5), and whether that is enough is undecided, since alternative 1 of 2 is open from 5 down to 0 (asked down to 2, the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (500 steps; 300 divisions; 40 facts); beyond 2 it wasn't asked)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := need) M189Client.partsOnly.replyAny (Request.any (M189Client.partsOnly.input 8)) run

/-! Where nothing is said about a change: there is a result; there are more alternatives than are read; and a requested value. -/
/--
info: has a result: 2, by alternative 1 of 2, with x = 2
size: no change is needed
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) boxes.replyAny (Request.any (boxes.input 12)) run
/--
info: asked the query's table, as `#logic_neg_show` does, since its choices give 9 alternatives, more than the fast search takes:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: alternative 1 is undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
lo: how it has to change isn't read for this query
-/
#guard_msgs in
#logic_neg_find (changing := lo) nine.replyAny (Request.any (nine.input 17)) run
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  guard 2: 6·x ≤ 12
  the requested value: 7 ≤ x
alternative 2 of 2, since these can't hold together:
  guard 2: 10·x ≤ 12
  guard 2: 12 ≤ 10·x
size, for the result 7: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) boxes.reply (Request.value (boxes.input 12) (.ofNat 7)) run

section Search

open Lean Meta Elab Command

/-- What the search and the kernel say about input `x`, and the searches in each alternative, upwards and downwards. -/
def line (e : TermElabM Term) (x : Name) (lim : M92Joint.Limits := NegFind.commandLimits) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  match ← M180Seek.change a (← NegFind.Change.named a x) lim with
  | some c => logInfo s!"{c.text (toString x)}. Searches: {c.cost.1.map (·.1)}, {c.cost.2.map (·.1)}"
  | none => logInfo "not read"

/-! Four and eight alternatives. A later one is only asked about nearer numbers: once, if it has none. -/
/-- info: hi: exactly 9 more is enough (12), by alternative 3 of 4. Searches: [7, 1, 6, 1], [1, 1, 1, 1] -/
#guard_msgs in
run_elab line `(pairUp.replyAny (Request.any (pairUp.input 9 3)) run) `hi
/-- info: lo: exactly 2 less is enough (15), by alternative 8 of 8. Searches: [1, 1, 1, 1, 1, 1, 1, 1], [8, 6, 1, 5, 1, 1, 1, 4] -/
#guard_msgs in
run_elab line `(eight.replyAny (Request.any (eight.input 17)) run) `lo
/-- info: not read -/
#guard_msgs in
run_elab line `(nine.replyAny (Request.any (nine.input 17)) run) `lo

/-! **All searches stopped**, with one bit for each number: no number is offered. -/
/-- info: size: whether more helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits) and alternative 2 of 2 is open (the fast search reached one of its own limits); whether less helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits) and alternative 2 of 2 is open (the fast search reached one of its own limits). Searches: [2, 2], [2, 2] -/
#guard_msgs in
run_elab line `(boxes.replyAny (Request.any (boxes.input 8)) run) `size { NegFind.limits with caps := { table := 1, rounds := 1, final := 1 } }

/-! **Without a choice** the search is step M171's. -/
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 8
  guard 1: 8 ≤ 6·x
size: exactly 4 more is enough (12); exactly 2 less is enough (6)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) M171Client.crates.replyAny (Request.any (M171Client.crates.input 8)) run
/--
info: no result at this input, since these can't hold together:
  guard 1: 6·x ≤ 8
  guard 1: 8 ≤ 6·x
size: exactly 4 more is enough (12); exactly 2 less is enough (6)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := size) M171Client.crates.replyAny (Request.any (M171Client.crates.input 8)) run

end Search

/-! ## By hand, for `boxes` at 8 -/

local notation "boxes!" => boxes.negQuery.body
def at8 : Nums [.nat] := .cons (some 8) .nil

/-- `x` is unknown 0 and `size` is unknown 1. The first four rows are the guards, then `8 ≤ size` and `size ≤ 11`. From `6x ≤ 11` comes `x ≤ 1`, so `6x ≤ 6`. -/
def six : Derivation := ⟨[⟨.sum [(1, .row 5), (1, .row 1)], ([6, 0], -11)⟩, ⟨.div 6 (.line 0), ([1, 0], -1)⟩, ⟨.sum [(1, .row 2), (1, .row 4), (6, .line 1)], ([0, 0], 2)⟩], .line 2⟩
/-- `10 ≤ 10x = size ≤ 9`. -/
def ten : Derivation := ⟨[⟨.sum [(1, .row 5), (10, .row 0), (1, .row 1)], ([0, 0], 1)⟩], .line 0⟩

/-- **The nearest over both**: the first alternative is excluded up to 12, the second one up to 10, and it has a result there. -/
theorem nearest : nearest? at8 boxes! 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none)] (some ⟨1, 10, [1]⟩) = .ok (.exactly 10 1) := rfl

/-- What that says about the query itself. -/
theorem nearest_means : (∃ v, Total v ∧ Derives (put (Inp.env (boxes.input 8)) 0 10) boxes! v) ∧
    ∀ m, 8 ≤ m → (∃ v, Total v ∧ Derives (put (Inp.env (boxes.input 8)) 0 m) boxes! v) → 10 ≤ m :=
  have h := nearest_ok (ρ := Inp.env (boxes.input 8)) (M50Numbers.Reads.number (ρ := .nil) (ns := .nil) (fun x => nomatch x) 8) nearest
  ⟨h.1.2.1.2, fun m hm hv => h.1.2.2 m ⟨hm, hv⟩⟩

/-! ## What is withheld -/

/-- **An open competitor takes "exactly" away**, whichever of the two it is. 10 is still enough. -/
theorem competitor : nearest? at8 boxes! 0 .atLeast [none, some (.upTo 10 ten none)] (some ⟨1, 10, [1]⟩) = .ok (.enough 10 1 none) ∧
    nearest? at8 boxes! 0 .atLeast [some (.upTo 12 six none), none] (some ⟨1, 10, [1]⟩) = .ok (.enough 10 1 none) := ⟨rfl, rfl⟩

/-- **A farther plan isn't exact either**: 12 is enough, by the first alternative, but only the numbers before 10 are excluded for both. -/
theorem farther : nearest? at8 boxes! 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none)] (some ⟨0, 12, [2]⟩) = .ok (.enough 12 0 (some 10)) := rfl

/-- **A competitor that is excluded less far is a bound**: here the second one only up to 9. -/
theorem shorter : nearest? at8 boxes! 0 .atLeast [some (.upTo 12 six none), some (.upTo 9 ⟨[⟨.sum [(1, .row 5), (10, .row 0), (1, .row 1)], ([0, 0], 2)⟩], .line 0⟩ none)] (some ⟨1, 10, [1]⟩) = .ok (.enough 10 1 (some 9)) := rfl

/-- Without a plan there is a bound, or nothing at all. -/
theorem no_plan : nearest? at8 boxes! 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none)] none = .ok (.atLeast 10) ∧
    nearest? at8 boxes! 0 .atLeast [none, some (.upTo 10 ten none)] none = .error .nothing := ⟨rfl, rfl⟩

/-- **Refused**: the plan under the other alternative's number, for another number, for today's number, in the other direction, and for an alternative that isn't there. -/
theorem bad_plan : [(⟨0, 10, [1]⟩ : Plan), ⟨1, 11, [1]⟩, ⟨1, 8, [1]⟩, ⟨0, 6, [1]⟩, ⟨2, 10, [1]⟩].all (fun p =>
    nearest? at8 boxes! 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none)] (some p) matches .error .plan) = true := by decide +kernel

/-- **Refused**: evidence for one alternative only, one piece too many, the two exchanged, and evidence that doesn't reach so far. -/
theorem bad_evidence : nearest? at8 boxes! 0 .atLeast [some (.upTo 12 six none)] (some ⟨1, 10, [1]⟩) = .error .length ∧
    nearest? at8 boxes! 0 .atLeast [some (.upTo 12 six none), some (.upTo 10 ten none), none] (some ⟨1, 10, [1]⟩) = .error .length ∧
    [[some (Found.upTo 10 ten none), some (.upTo 12 six none)], [some (.upTo 12 six none), some (.upTo 11 ten none)], [some (.upTo 12 six none), some (.never ten)]].all (fun fs =>
      nearest? at8 boxes! 0 .atLeast fs (some ⟨1, 10, [1]⟩) matches .error (.way _)) = true := ⟨rfl, rfl, rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M180Nearest.works_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms works_iff
/-- info: 'Cleap.Bridge.M180Nearest.nearest_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nearest_ok
/-- info: 'Cleap.Bridge.M180Nearest.nearest_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nearest_reading
/-- info: 'Cleap.Bridge.M180Nearest.open_inexact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms open_inexact
/-- info: 'Cleap.Tests.M180Tests.nearest_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nearest_means

end Cleap.Tests.M180Tests
