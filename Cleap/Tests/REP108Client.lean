import Cleap.Bridge.REP97Move
import Cleap.Bridge.REP108Agree
import Cleap.Tests.REP91Client
import Cleap.Tests.REP96Client
import Cleap.Tests.REP108Queries

/-!
# Cleap.Tests.REP108Client: the two clients side by side (step REP108)

doc/TASK-LEAN-AFTER-1017.md, "REP108"; `Cleap/Bridge/REP108Agree.lean`; doc/reports/REPORT-REP108.md. The queries are in
`Cleap/Tests/REP108Queries.lean`, with those of steps REP91 and REP96. This module imports them.

1. The two clients on the common fragment, by computation and by the theorems.
2. **Where the way back needs more**: coins, which need no fuel and have no translation, and a wrong list of unknowns.
3. The controls: a live cut, a right number that neither client vouches for, a wrong world and another place.
-/

namespace Cleap.Tests.REP108Client

open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)
open Cleap.REP51 (World bitTy)
open Cleap.REP69 (Count count)
open Cleap.REP76 (Follows ofTm ways reads nodes)
open Cleap.REP91 (countQuery joined Refusal)
open Cleap.REP96 (Known Setting judgeQuery judgeQuery_justified refined worldOf)
open Cleap.REP97 (worldAt)
open Cleap.REP108
open Cleap.Tests.REP91Client (earlyS early_follows idleS idle_follows world refusal)
open Cleap.Tests.REP96Client (coinsS coins_follows failsS fails_follows)
open Cleap.Tests.REP91Queries Cleap.Tests.REP96Queries Cleap.Tests.REP108Queries
open KicsLean (Program Supply)

abbrev tailS := ofTm (source% tail)
abbrev deadS := ofTm (source% dead)

theorem tail_follows : Follows tail.L tailS := agreement% tail
theorem dead_follows : Follows dead.L deadS := agreement% dead

/-- What REP96's client says: the answer, and the counts of `true` and `false`. -/
def judged {q : Program _root_.Bool.L} {o : Option (Raw 0)} (h : Follows q o) (hS : reads o = true) (n budget : Nat) :
    Known × Nat × Nat :=
  let j := judgeQuery h hS n budget
  (j.known, j.low true, j.low false)

/-- What REP91's client says at the fuel `n + 1`: `exact`, and the counts. Nothing, if it refuses. -/
def counted (q : Program _root_.Bool.L) (o : Option (Raw 0)) (W : World) (n budget : Nat) : Option (Bool × Nat × Nat) :=
  match countQuery q o W n budget with
  | .ok c => some (c.exact, c.low true, c.low false)
  | .error _ => none

/-- What the raw client of step REP69 says: `exact`, whether a match was cut, and the counts. It checks nothing. -/
def raw (P : Program Ref) (W : World) (n budget : Nat) : (Bool × Bool) × Nat × Nat :=
  let c := count W bit P n budget
  ((c.exact, c.reply.flags.narrowingCut), c.low true, c.low false)

/-! ## Agreement -/

/-- **Side by side, at the fuel 1**: with nodes enough, and with too few. -/
theorem side_by_side : judged early_follows rfl 1 20 = (.justified, 5, 1) ∧
    counted early.L earlyS (world [0, 1, 2]) 0 20 = some (true, 5, 1) ∧
    judged early_follows rfl 1 3 = (.bounds, 4, 0) ∧
    counted early.L earlyS (world [0, 1, 2]) 0 3 = some (false, 4, 0) ∧
    (ways earlyS true, ways earlyS false) = (5, 1) := by decide +kernel

/-- **By the theorems, at every positive fuel** and every budget from the bound of the text on, with no run: REP91's client
accepts the text's world, says `exact`, and gives 5 and 1. -/
theorem early_always (n : Nat) {budget : Nat} (hb : nodes earlyS ≤ budget) :
    ∃ c, countQuery early.L earlyS (worldOf earlyS) n budget = .ok c ∧ c.exact = true ∧ ∀ v, c.low v = if v then 5 else 1 := by
  obtain ⟨c, hc, he⟩ := (exact_iff early_follows rfl).mpr ⟨judgeQuery_justified early_follows rfl n hb, rfl, rfl⟩
  exact ⟨c, hc, he, fun v => (exact_justified early_follows hc he v).trans (by revert v; decide +kernel)⟩

/-- The two worlds are one list, also for an unknown that nothing reads. -/
theorem one_world : worldOf earlyS = world [0, 1, 2] ∧ worldOf idleS = world [0, 1] := by decide +kernel

/-! ## What the way back needs -/

/-- **Coins and no fuel.** REP96's client is justified at the fuel 0, where REP91's never starts. At the fuel 1 it is
justified too, and REP91's client refuses the text, whatever the list is: a coin has no translation. -/
theorem coins_only : judged coins_follows rfl 0 7 = (.justified, 3, 1) ∧ judged coins_follows rfl 1 7 = (.justified, 3, 1) ∧
    joined coinsS = none ∧ refusal coins.L coinsS (worldOf coinsS) 7 = some .text := by decide +kernel

/-- **By the theorem**, no list, fuel or budget gives an exact count of the coins. -/
theorem coins_never (W : World) (n budget : Nat) : ¬ ∃ c, countQuery coins.L coinsS W n budget = .ok c ∧ c.exact = true := by
  rw [exact_iff coins_follows rfl]
  exact fun h => absurd h.2.1 (by decide +kernel)

/-- **A wrong list.** The judgement finds the world by itself, and is justified. REP91's client gets the list from its caller, and
refuses one that is short, long or in another order. -/
theorem wrong_list : judged early_follows rfl 1 20 = (.justified, 5, 1) ∧
    counted early.L earlyS (world [0, 1]) 0 20 = none ∧ counted early.L earlyS (world [0, 1, 2, 3]) 0 20 = none ∧
    counted early.L earlyS (world [1, 0, 2]) 0 20 = none := by decide +kernel

/-! ## Controls -/

/-- **A live cut.** At the fuel 0 the raw client says exact, for 0 and 0, in the common fragment as elsewhere. The judgement says
`explored`. For `cutFails` its numbers are even right, 2 and 2, and it can't know. One more unit of fuel, and it is justified. -/
theorem live_cut : raw (Cleap.REP96.refer tail.L) (worldOf tailS) 0 9 = ((true, true), 0, 0) ∧
    judged tail_follows rfl 0 9 = (.explored, 0, 0) ∧ judged tail_follows rfl 1 9 = (.justified, 2, 0) ∧
    judged fails_follows rfl 0 7 = (.explored, 2, 2) ∧ judged fails_follows rfl 1 9 = (.justified, 2, 2) ∧
    (ways failsS true, ways failsS false) = (2, 2) := by decide +kernel

/-- **Without fuel a right number isn't a justified one**, also in the common fragment: `dead` has no value at all. -/
theorem dead_cut : (ways deadS true, ways deadS false) = (0, 0) ∧ judged dead_follows rfl 0 9 = (.explored, 0, 0) ∧
    judged dead_follows rfl 1 9 = (.justified, 0, 0) ∧ counted dead.L deadS (worldOf deadS) 0 9 = some (true, 0, 0) := by
  decide +kernel

/-- **With fuel neither**: after three nodes the numbers are those of the text, and two assignments wait that will fail. Both
clients say so, in the same way. So a right number is no evidence for `exact` or for `justified`. -/
theorem right_early : (ways tailS true, ways tailS false) = (2, 0) ∧ judged tail_follows rfl 1 3 = (.bounds, 2, 0) ∧
    counted tail.L tailS (worldOf tailS) 0 3 = some (false, 2, 0) ∧
    counted tail.L tailS (worldOf tailS) 0 5 = some (true, 2, 0) := by decide +kernel

/-- **A wrong world has no setting.** The raw client says exact and no match was cut, for 3 and 1. The text has 5 and 1. So the
premises of the judgement can't be proved for that list, by anybody. -/
theorem wrong_world : raw (Cleap.REP96.refer early.L) (world [0, 1]) 1 20 = ((true, false), 3, 1) ∧
    ¬ Setting (world [0, 1]) bit (refined early_follows) (ways earlyS) :=
  ⟨by decide +kernel, no_setting (n := 1) (budget := 20) (v := true) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- **Another place.** The query started at `[1]`, in the world of the root: the raw client says exact, with wrong numbers. In the
world of its place the numbers are right. Again the first has no setting. -/
theorem other_place :
    raw (startedAt early_follows [1]).run (worldOf earlyS) 1 20 = ((true, false), 16, 8) ∧
    raw (startedAt early_follows [1]).run (worldAt [1] [bitTy, bitTy, bitTy]) 1 20 = ((true, false), 5, 1) ∧
    ¬ Setting (worldOf earlyS) bit (startedAt early_follows [1]) (ways earlyS) :=
  ⟨by decide +kernel, by decide +kernel,
    no_setting (n := 1) (budget := 20) (v := true) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- At the root nothing moves. -/
theorem same_place : (startedAt early_follows []).run 1 [] = (refined early_follows).run 1 [] := rfl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP108.books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms books
/-- info: 'Cleap.REP108.justified_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms justified_iff
/-- info: 'Cleap.REP108.exact_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exact_iff
/-- info: 'Cleap.REP108.accepted_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms accepted_bounds
/-- info: 'Cleap.REP108.exact_justified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exact_justified
/-- info: 'Cleap.REP108.no_setting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_setting

end Cleap.Tests.REP108Client
