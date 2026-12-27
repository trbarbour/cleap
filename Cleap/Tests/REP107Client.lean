import Cleap.Bridge.REP107Fail
import Cleap.Tests.REP96Client
import Cleap.Tests.REP107Queries

/-!
# Cleap.Tests.REP107Client: right counts beside a match that is still cut (step REP107)

doc/TASK-LEAN-AFTER-1017.md, "REP107"; `Cleap/Bridge/REP107Fail.lean`; doc/reports/REPORT-REP107.md. The queries are in
`Cleap/Tests/REP107Queries.lean` and `Cleap/Tests/REP96Queries.lean`, and this module imports them.

1. `hopeless` and `cutFails`: a cut that can only fail. With a proof of that the counts at fuel 0 are certified.
2. `hopeful`: the same search, but the cut can succeed. No set of failures certifies its counts at fuel 0.
3. `oneFails`: one failure below a decision says nothing about the other assignments of that decision.
4. `refused`: a guard refuses assignments that are in no path.
5. A cut path that stands for no assignment.
-/

namespace Cleap.Tests.REP107Client

open Cleap.REP24 (round)
open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)
open Cleap.REP51 (size)
open Cleap.REP59 (mass)
open Cleap.REP69 (count)
open Cleap.REP76 (Follows ofTm ways reads isTest ensure_ref)
open Cleap.REP96 Cleap.REP107
open Cleap.Tests.REP96Queries
open Cleap.Tests.REP96Client (failsS fails_follows vacant lateP late_setting)
open Cleap.Tests.REP107Queries
open KicsLean (DecisionMap Supply)

abbrev hopelessS := ofTm (source% hopeless)
abbrev hopefulS := ofTm (source% hopeful)
abbrev oneFailsS := ofTm (source% oneFails)
abbrev refusedS := ofTm (source% refused)

theorem hopeless_follows : Follows hopeless.L hopelessS := agreement% hopeless
theorem hopeful_follows : Follows hopeful.L hopefulS := agreement% hopeful
theorem oneFails_follows : Follows oneFails.L oneFailsS := agreement% oneFails
theorem refused_follows : Follows refused.L refusedS := agreement% refused

/-- The failures that a search of a query has closed. -/
def closed {q : KicsLean.Program _root_.Bool.L} {o : Option (Raw 0)} (h : Follows q o) (hS : reads o = true) (n budget : Nat) :
    Dead (worldOf o) (refined h) := .search (setting h hS).typed n budget

/-- What a client has after a run: the counts of `true` and `false`, the flag for a cut match, and the assignments of the paths
that failed, that were cut and that wait. -/
def shown (q : KicsLean.Program _root_.Bool.L) (o : Option (Raw 0)) (n budget : Nat) : (Nat × Nat) × Bool × Nat × Nat × Nat :=
  let c := count (worldOf o) bit (refer q) n budget
  let r := round (refer q n Supply.root) budget
  ((c.low true, c.low false), c.reply.flags.narrowingCut, mass (worldOf o) r.1.failed, mass (worldOf o) r.1.cut,
    mass (worldOf o) r.2)

/-! ## A cut that can only fail -/

/-- The path to the cut match of `hopeless`: `c` and `d` are `false`. -/
def toCut : DecisionMap := [(.prog [1], .ctor 0 0), (.prog [0], .ctor 0 0)]

/-- **The proof that nothing comes from the cut match, at every fuel at once.** Nothing is searched. The rule is that neither
branch of the demand's match has a `true`. -/
theorem hopeless_dies (m : Nat) : Dies toCut (refer hopeless.L m Supply.root) := by
  cases m <;>
  refine .step (k := 0) (a := 0) (by decide) (.step (k := 0) (a := 0) (by decide)
    (.here (cast (congrArg Barren (ensure_ref _ _ _).symm) (ensure_barren ?_ _ _)))) <;>
  rw [isTest hopeless.M3.G] <;> exact test_noTrue .no .no _ _

/-- The failures of `hopeless` at fuel 0: those that the search has closed, and those of the cut path, with their proof. -/
def hopelessF : Dead (worldOf hopelessS) (refined hopeless_follows) :=
  (closed hopeless_follows rfl 0 60).or (.dying toCut 0 fun m _ => hopeless_dies m)

/-- **The books at fuel 0**: 2 and 2 were counted, the empty branch has 2 assignments and the cut match 2. The search alone knows
of the first two failures only. An assignment in both sets counts once. -/
theorem hopeless_books : shown hopeless.L hopelessS 0 60 = ((2, 2), true, 2, 2, 0) ∧
    (closed hopeless_follows rfl 0 60).mass = 2 ∧ hopelessF.mass = 4 ∧ (hopelessF.or hopelessF).mass = 4 ∧
    size (worldOf hopelessS) [] = 8 ∧ (judgeQuery hopeless_follows rfl 0 60).known = .explored := by decide +kernel

/-- **So the counts at fuel 0 are right**, by the certificate. The match is still cut, and step REP96's condition doesn't hold. -/
theorem hopeless_right (v : Bool) :
    (count (worldOf hopelessS) bit (refined hopeless_follows).run 0 60).low v = ways hopelessS v :=
  certify_count (setting hopeless_follows rfl) hopelessF (by decide +kernel) v

/-- `cutFails` of step REP96, where the client was right and couldn't know it. -/
theorem fails_dies (m : Nat) : Dies [(.prog [0], .ctor 0 0)] (refer cutFails.L m Supply.root) := by
  cases m <;>
  refine .step (k := 0) (a := 0) (by decide) (.here (cast (congrArg Barren (ensure_ref _ _ _).symm) (ensure_barren ?_ _ _))) <;>
  rw [isTest cutFails.M2.G] <;> exact test_noTrue .no .no _ _

theorem fails_right (v : Bool) : (count (worldOf failsS) bit (refined fails_follows).run 0 60).low v = ways failsS v :=
  certify_count (setting fails_follows rfl) (.dying [(.prog [0], .ctor 0 0)] 0 fun m _ => fails_dies m) (by decide +kernel) v

/-! ## A cut that can succeed -/

/-- The search of `hopeful` at fuel 0 has the same numbers, but the text gives `true` once more. -/
theorem hopeful_shown : shown hopeful.L hopefulS 0 60 = shown hopeless.L hopelessS 0 60 ∧
    (ways hopefulS true, ways hopefulS false) = (3, 2) ∧ shown hopeful.L hopefulS 1 60 = ((3, 2), false, 3, 0, 0) := by
  decide +kernel

/-- **No set of failures certifies the counts of `hopeful` at fuel 0.** Each has at most 3 assignments, and 4 are needed. -/
theorem hopeful_refused (F : Dead (worldOf hopefulS) (refined hopeful_follows)) : F.mass ≤ 3 ∧
    (count (worldOf hopefulS) bit (refined hopeful_follows).run 0 60).low true +
      (count (worldOf hopefulS) bit (refined hopeful_follows).run 0 60).low false + F.mass ≠ size (worldOf hopefulS) [] := by
  have h : F.mass ≤ 3 := by
    have h := books (setting hopeful_follows rfl) F
    rw [show ways hopefulS true = 3 from rfl, show ways hopefulS false = 2 from rfl,
      show size (worldOf hopefulS) [] = 8 by decide +kernel] at h
    omega
  refine ⟨h, ?_⟩
  rw [show (count (worldOf hopefulS) bit (refined hopeful_follows).run 0 60).low true = 2 by decide +kernel,
    show (count (worldOf hopefulS) bit (refined hopeful_follows).run 0 60).low false = 2 by decide +kernel,
    show size (worldOf hopefulS) [] = 8 by decide +kernel]
  omega

/-- **The bound with the cut in it is right for both queries**: 4 for `true` and for `false`. -/
theorem above (v : Bool) : ways hopelessS v ≤ 4 ∧ ways hopefulS v ≤ 4 := by
  refine ⟨Nat.le_trans (open_above (setting hopeless_follows rfl) 0 60 v) ?_,
    Nat.le_trans (open_above (setting hopeful_follows rfl) 0 60 v) ?_⟩ <;> revert v <;> decide +kernel

/-! ## One failure isn't a failure of all -/

/-- **A failure below a decision.** `x = true` has two assignments, and one of them fails. The search closes that one, and the
counts 1 and 2 are certified. To subtract both would leave 0 for `true`, where 1 is right. -/
theorem oneFails_books : shown oneFails.L oneFailsS 0 60 = ((1, 2), false, 1, 0, 0) ∧
    (closed oneFails_follows rfl 0 60).mass = 1 ∧ size (worldOf oneFailsS) [] = 4 ∧
    size (worldOf oneFailsS) [(.prog [0], .ctor 1 0)] = 2 ∧ 4 - 2 - 2 < ways oneFailsS true := by decide +kernel

/-- **By the theorem** no set of failures has both. -/
theorem oneFails_prefix (F : Dead (worldOf oneFailsS) (refined oneFails_follows)) : F.mass ≠ 2 := by
  have h := books (setting oneFails_follows rfl) F
  rw [show ways oneFailsS true = 1 from rfl, show ways oneFailsS false = 2 from rfl,
    show size (worldOf oneFailsS) [] = 4 by decide +kernel] at h
  omega

/-! ## Assignments in no path -/

/-- **A guard refuses without a failed path.** `x =:= y` leaves 2 of 4 assignments. No path failed, and the search has closed 2,
already at fuel 0, where the match behind the guard is cut. At fuel 1 the counts are certified. -/
theorem refused_books : shown refused.L refusedS 0 60 = ((0, 0), true, 0, 2, 0) ∧ (closed refused_follows rfl 0 60).mass = 2 ∧
    shown refused.L refusedS 1 60 = ((1, 1), false, 0, 0, 0) ∧ (closed refused_follows rfl 1 60).mass = 2 ∧
    size (worldOf refusedS) [] = 4 := by decide +kernel

/-! ## A cut path without assignments -/

/-- **The cut path stands for nothing** in step REP96's `vacant`, where it says `bad e` and `e` has an empty type. So nothing
has to be proved about it, and 1 and 0 are certified with no failure at all. -/
theorem vacant_right (v : Bool) : (count vacant bit lateP.run 0 60).low v = if v then 1 else 0 :=
  certify_count late_setting .none (by decide +kernel) v

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP107.fail_stays' depends on axioms: [propext] -/
#guard_msgs in #print axioms fail_stays
/-- info: 'Cleap.REP107.certify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms certify
/-- info: 'Cleap.REP107.search_mass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms search_mass
/-- info: 'Cleap.REP107.open_above' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms open_above
/-- info: 'Cleap.Tests.REP107Client.hopeless_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hopeless_right
/-- info: 'Cleap.Tests.REP107Client.oneFails_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms oneFails_prefix

end Cleap.Tests.REP107Client
