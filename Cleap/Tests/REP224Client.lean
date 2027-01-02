import Cleap.Bridge.REP224Drawn
import Cleap.Tests.REP224Queries

/-!
# Cleap.Tests.REP224Client: counts for definitions that draw pairs (step REP224)

doc/TASK-LEAN-AFTER-1702.md, "REP224"; `Cleap/Bridge/REP224Drawn.lean`; doc/reports/REPORT-REP224.md. Every text comes from its definition, by the
reader of step REP211.

1. **`unknown_query`** and the other queries: each generated query is the program of its text. **`exact`**: the counts of `pairUnknown` for 0 to 2.
2. **`bounds`**: for every number, with any fuels and budget. `short`: each fuel one short. `enough`: what suffices for any number.
3. `unused`, **`shared`**: components that aren't used, one component used twice, two pairs, and a pair in a pair.
4. `swapped`, `own_bit`, `same_counts`: wrong labels, and what the counts don't see.
-/

namespace Cleap.Tests.REP224Client

open Cleap.REP224
open Cleap.REP201 (says fails cuts opens)
open Cleap.Tests.REP200Queries Cleap.Tests.REP211Queries Cleap.Tests.REP224Queries
open Cleap.REP76 (isTest IsTest)
open KicsLean (ID Supply)

/-! ## The queries -/

/-- **A call on the unknown number at the label 0 and the unknown bit at the label 1**. The call is at the label 2. -/
def one (r : REP211.Rec 1) : Ask 1 := ⟨r, 0, [1], 2, fun _ => .inr 1⟩

theorem one_apart (r : REP211.Rec 1) : Ask.Apart (one r) := Ask.apart_sound rfl

/-- **Each generated query is the program of its text**, at every fuel. -/
theorem unknown_query (n : Nat) : (anyUnknown.L n Supply.root).toRef = (one (pairs% pairUnknown)).run (fun j => (j, j)) n n :=
  Ask.query_ask (pairs_agreement% pairUnknown) (isTest anyUnknown.M1.G : IsTest anyUnknown.M1.L) 0 2 _ _ (e := fun _ => .hole (.prog [1]))
    (fun _ => rfl) n
theorem first_query (n : Nat) : (anyFirst.L n Supply.root).toRef = (one (pairs% onlyFirst)).run (fun j => (j, j)) n n :=
  Ask.query_ask (pairs_agreement% onlyFirst) (isTest anyFirst.M1.G : IsTest anyFirst.M1.L) 0 2 _ _ (e := fun _ => .hole (.prog [1]))
    (fun _ => rfl) n
theorem idle_query (n : Nat) : (anyIdle.L n Supply.root).toRef = (one (pairs% idlePair)).run (fun j => (j, j)) n n :=
  Ask.query_ask (pairs_agreement% idlePair) (isTest anyIdle.M1.G : IsTest anyIdle.M1.L) 0 2 _ _ (e := fun _ => .hole (.prog [1]))
    (fun _ => rfl) n
theorem clashing_query (n : Nat) : (anyClashing.L n Supply.root).toRef = (one (pairs% clashing)).run (fun j => (j, j)) n n :=
  Ask.query_ask (pairs_agreement% clashing) (isTest anyClashing.M1.G : IsTest anyClashing.M1.L) 0 2 _ _ (e := fun _ => .hole (.prog [1]))
    (fun _ => rfl) n
theorem two_query (n : Nat) : (anyTwoPairs.L n Supply.root).toRef = (one (pairs% twoPairs)).run (fun j => (j, j)) n n :=
  Ask.query_ask (pairs_agreement% twoPairs) (isTest anyTwoPairs.M1.G : IsTest anyTwoPairs.M1.L) 0 2 _ _ (e := fun _ => .hole (.prog [1]))
    (fun _ => rfl) n
theorem nested_query (n : Nat) : (anyNested.L n Supply.root).toRef = (one (pairs% nestedPair)).run (fun j => (j, j)) n n :=
  Ask.query_ask (pairs_agreement% nestedPair) (isTest anyNested.M1.G : IsTest anyNested.M1.L) 0 2 _ _ (e := fun _ => .hole (.prog [1]))
    (fun _ => rfl) n

/-! ## Exact counts -/

/-- The assignments for `true` and for `false`, those that fail, those that are cut, and those that wait. -/
def counts (w : Frame) (t : REP157.Bit) (budget : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (w.mass (says t budget true), w.mass (says t budget false), w.mass (fails t budget), w.mass (cuts t budget), w.mass (REP24.round t budget).2)
/-- The same by the text, over all assignments and without a search. -/
def brute (w : Frame) : Nat × Nat × Nat := (w.ways true, w.ways false, w.dead)

theorem closed (r : REP211.Rec 1) (F : Nat → Nat × Nat) (l c d : Nat) {budget : Nat}
    (ho : ((one r).frame d).mass (opens ((one r).run F l c) budget) = 0) :
    (∀ v, ((one r).frame d).mass (says ((one r).run F l c) budget v) = ((one r).frame d).ways v) ∧
      ((one r).frame d).mass (fails ((one r).run F l c) budget) = ((one r).frame d).dead :=
  Frame.answers_exact (Ask.fine (one_apart r) d) (Ask.reads (one_apart r) d F l c) ho

abbrev drawn : Ask 1 := one (pairs% pairUnknown)

/-- **One search for the numbers 0, 1 and 2.** Each has one assignment for `true` and one for `false`, since every pair must be two `true`. The
others fail: 0, 6 and 30. These are all 2, 8 and 32 assignments. -/
theorem exact : [0, 1, 2].map (fun d => counts (drawn.frame d) (anyUnknown.L 5 Supply.root).toRef 400) =
      [(1, 1, 0, 0, 0), (1, 1, 6, 0, 0), (1, 1, 30, 0, 0)] ∧
    (∀ d ∈ [0, 1, 2], (∀ v, (drawn.frame d).mass (says (anyUnknown.L 5 Supply.root).toRef 400 v) = (drawn.frame d).ways v) ∧
      (drawn.frame d).mass (fails (anyUnknown.L 5 Supply.root).toRef 400) = (drawn.frame d).dead) ∧
    [0, 1, 2].map (fun d => (drawn.frame d).all.length) = [2, 8, 32] := by
  rw [unknown_query]
  refine ⟨by decide +kernel, fun d hd => closed _ _ _ _ d ?_, by decide +kernel⟩
  have : ∀ d ∈ [0, 1, 2], (drawn.frame d).mass (opens (drawn.run (fun j => (j, j)) 5 5) 400) = 0 := by decide +kernel
  exact this d hd

/-! ## Each fuel short -/

/-- **The bounds for every number**, whichever fuel is short, and at every budget. -/
theorem bounds (F : Nat → Nat × Nat) (l c d budget : Nat) (v : Bool) :
    ((drawn.frame d).mass (says (drawn.run F l c) budget v) ≤ (drawn.frame d).ways v ∧ (drawn.frame d).ways v ≤
      (drawn.frame d).mass (says (drawn.run F l c) budget v) + (drawn.frame d).mass (opens (drawn.run F l c) budget)) ∧
    (drawn.frame d).mass (fails (drawn.run F l c) budget) ≤ (drawn.frame d).dead ∧ (drawn.frame d).dead ≤
      (drawn.frame d).mass (fails (drawn.run F l c) budget) + (drawn.frame d).mass (opens (drawn.run F l c) budget) :=
  ⟨Frame.answers_between (Ask.fine (one_apart _) d) (Ask.reads (one_apart _) d F l c) v,
    Frame.failed_between (Ask.fine (one_apart _) d) (Ask.reads (one_apart _) d F l c)⟩

/-- **Each fuel one short, and then more**, for the number 2. The matches have `n` units, and `l` constructors can be opened. A step needs three
units: one opens the pair, and each of its bits takes one. The last two are without the unit for the match on the answer, and with a budget of 8. -/
theorem short :
    [(3, 3), (2, 3), (1, 3), (0, 3), (3, 2), (3, 1)].map (fun p => counts (drawn.frame 2) (drawn.run (fun _ => (p.1, 0)) p.2 1) 400) =
      [(1, 1, 30, 0, 0), (0, 0, 16, 16, 0), (0, 0, 0, 32, 0), (0, 0, 0, 32, 0), (0, 0, 30, 2, 0), (0, 0, 24, 8, 0)] ∧
    counts (drawn.frame 2) (drawn.run (fun _ => (3, 0)) 3 0) 400 = (0, 0, 30, 2, 0) ∧
    counts (drawn.frame 2) (drawn.run (fun _ => (3, 0)) 3 1) 8 = (0, 0, 16, 0, 16) := by decide +kernel

/-- **What is enough for any number**: one constructor more than it has, three units for the matches, and one for the last. -/
theorem enough {l d : Nat} (h : d < l) (budget : Nat) : (drawn.frame d).mass (cuts (drawn.run (fun _ => (3, 0)) l 1) budget) = 0 := by
  refine Ask.cut_none (one_apart _) ?_ (Nat.succ_pos 0) budget
  induction l generalizing d with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ l ih => match d with
    | 0 => exact (by decide : 0 ≤ 3 ∧ 0 ≤ 0)
    | d + 1 => exact ⟨(by decide : 3 ≤ 3 ∧ 0 ≤ 0), ih (Nat.lt_of_succ_lt_succ h)⟩

/-! ## Components and pairs -/

/-- The counts of a query, if nothing is open and they are those of the text. -/
def checked (r : REP211.Rec 1) (t : REP157.Bit) (d : Nat) : Option (Nat × Nat × Nat) :=
  let w := (one r).frame d
  let (a, b, c, x, y) := counts w t 400
  if (x, y) = (0, 0) ∧ (a, b, c) = brute w then some (a, b, c) else none

/-- **A component that isn't used is left open**, and so is a pair that isn't opened. `onlyFirst` has 2 assignments for `true` at the number 1, on
one path. `idlePair` draws a pair and a bit, and has 4. -/
theorem unused : [0, 1, 2].map (checked (pairs% onlyFirst) (anyFirst.L 5 Supply.root).toRef) =
      [some (1, 1, 0), some (2, 2, 4), some (4, 4, 24)] ∧
    [0, 1, 2].map (checked (pairs% idlePair) (anyIdle.L 5 Supply.root).toRef) = [some (1, 1, 0), some (4, 4, 8), some (16, 16, 96)] ∧
    ((says (anyFirst.L 5 Supply.root).toRef 400 true).map fun D =>
      (((one (pairs% onlyFirst)).frame 1).weight D, ((one (pairs% onlyFirst)).frame 1).seen D)).filter (·.1 != 0) =
        [(2, [some true, some true, none])] := by decide +kernel

/-- The unknown pair that the first step draws. -/
def firstPair : ID := .prog [0, 2]

/-- **Two projections of one pair share it.** `clashing` wants its first component `true` and then `false`, and has no answer above 0. From two
independent pairs there are 4. A path of `clashing` opens the pair once. The last one has a pair in a pair. -/
theorem shared : [0, 1, 2].map (checked (pairs% clashing) (anyClashing.L 5 Supply.root).toRef) =
      [some (1, 1, 0), some (0, 0, 8), some (0, 0, 32)] ∧
    [0, 1].map (checked (pairs% twoPairs) (anyTwoPairs.L 5 Supply.root).toRef) = [some (1, 1, 0), some (4, 4, 24)] ∧
    (fails (anyClashing.L 5 Supply.root).toRef 400).all (fun D => decide (D.countP (fun e => decide (e.1 = firstPair)) ≤ 1)) = true ∧
    [0, 1].map (checked (pairs% nestedPair) (anyNested.L 5 Supply.root).toRef) = [some (1, 1, 0), some (4, 4, 8)] := by decide +kernel

/-! ## Wrong labels -/

/-- **The pair and the bit with their labels exchanged.** The text of `idleLast` has the same draws in the other order. By it no path of `idlePair`
belongs to the number 1. Nothing is open, and the counts are wrong: its 16 assignments are on no path. So is a caller that exchanges its number and
its bit. -/
theorem swapped : counts ((one (pairs% idleLast)).frame 1) (anyIdle.L 5 Supply.root).toRef 400 = (0, 0, 0, 0, 0) ∧
    brute ((one (pairs% idleLast)).frame 1) = (4, 4, 8) ∧
    (let a : Ask 1 := ⟨pairs% pairUnknown, 1, [0], 2, fun _ => .inr 0⟩
     a.apart = true ∧ counts (a.frame 1) (anyUnknown.L 5 Supply.root).toRef 400 = (0, 0, 0, 0, 0) ∧ brute (a.frame 1) = (1, 1, 6)) := by
  decide +kernel

/-- **The number's own unknown as the bit.** `Apart` refuses it, and its counts are wrong although nothing is open. -/
def own : Ask 1 := ⟨pairs% pairUnknown, 0, [0], 2, fun _ => .inr 0⟩
theorem own_bit : own.apart = false ∧ counts (own.frame 1) (own.run (fun j => (j, j)) 5 5) 400 = (0, 4, 4, 0, 0) ∧
    brute (own.frame 1) = (1, 1, 6) := by decide +kernel

/-- **Equal counts don't show that the text is right.** `onlyLast` reads the other component, so its text isn't that of `anyFirst`, and the
numbers are the same. Only the agreement tells them apart. -/
theorem same_counts : counts ((one (pairs% onlyLast)).frame 1) (anyFirst.L 5 Supply.root).toRef 400 = (2, 2, 4, 0, 0) ∧
    brute ((one (pairs% onlyLast)).frame 1) = (2, 2, 4) ∧
    ((one (pairs% onlyLast)).frame 1).all.any (fun g => ((one (pairs% onlyLast)).frame 1).mean g != ((one (pairs% onlyFirst)).frame 1).mean g) =
      true := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP224.draw_rule' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.REP224.draw_rule
/-- info: 'Cleap.REP224.split_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.REP224.split_first
/-- info: 'Cleap.REP224.split_again' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.REP224.split_again
/-- info: 'Cleap.REP224.Frame.sat_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.Frame.sat_iff
/-- info: 'Cleap.REP224.Frame.answers_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.Frame.answers_between
/-- info: 'Cleap.REP224.Frame.failed_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.Frame.failed_between
/-- info: 'Cleap.REP224.Frame.answers_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.Frame.answers_exact
/-- info: 'Cleap.REP224.places_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.places_nodup
/-- info: 'Cleap.REP224.open_along' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.open_along
/-- info: 'Cleap.REP224.Ask.fine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.Ask.fine
/-- info: 'Cleap.REP224.Ask.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.Ask.reads
/-- info: 'Cleap.REP224.Ask.cut_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.Ask.cut_none
/-- info: 'Cleap.REP224.Ask.query_ask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP224.Ask.query_ask
/-- info: 'Cleap.Tests.REP224Client.unknown_query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unknown_query
/-- info: 'Cleap.Tests.REP224Client.nested_query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nested_query
/-- info: 'Cleap.Tests.REP224Client.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exact
/-- info: 'Cleap.Tests.REP224Client.bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounds
/-- info: 'Cleap.Tests.REP224Client.short' depends on axioms: [propext] -/
#guard_msgs in #print axioms short
/-- info: 'Cleap.Tests.REP224Client.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms enough
/-- info: 'Cleap.Tests.REP224Client.unused' depends on axioms: [propext] -/
#guard_msgs in #print axioms unused
/-- info: 'Cleap.Tests.REP224Client.shared' depends on axioms: [propext] -/
#guard_msgs in #print axioms shared
/-- info: 'Cleap.Tests.REP224Client.swapped' depends on axioms: [propext] -/
#guard_msgs in #print axioms swapped
/-- info: 'Cleap.Tests.REP224Client.own_bit' depends on axioms: [propext] -/
#guard_msgs in #print axioms own_bit
/-- info: 'Cleap.Tests.REP224Client.same_counts' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_counts

end Cleap.Tests.REP224Client
