import Cleap.Bridge.M155Again

/-!
# Cleap.Tests.M155Lost: longer sums lose an answer with the limits of `#logic_neg_find`, and the second search keeps it (step M155)

doc/TASK-LEAN-AFTER-1201.md M155; doc/reports/REPORT-M155.md. The limits are the command's: 60 facts, 8 rounds, 2,000 steps, 1,000 divisors.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M145Equal (wider)

namespace Cleap.Tests.M155Lost

/-- The limits of `#logic_neg_find`. -/
def usual : M92Joint.Limits := { caps := { table := 1024 } }

example : usual.facts = 60 ∧ usual.rounds = 8 ∧ usual.pivots = 2000 ∧ usual.divisors = 1000 ∧ usual.caps = { table := 1024, rounds := 128, final := 256 } := ⟨rfl, rfl, rfl, rfl, rfl⟩

def answers (n : Nat) (gs : List Con) (lim : M92Joint.Limits) : Bool := (M113Look.run n gs lim).found.answers

/-! ## Two guards

`385a + 560b ≤ 7·10^38·c + 3000` and `35 ≤ 8a + b`. One solution is a = 5, b = 0, c = 0. Today the long sums are refused, and round 2 of the second half finds a solution among a few facts. With 1,024 bits the divisions of the long guard fill the 60 places. The kernel would need too much memory for all rounds, so this one is a run of the program. -/

def two : List Con := [⟨1, [385, 560, -7 * 10 ^ 38], -3000⟩, ⟨2, [-8, -1, 0], 35⟩]

example : two.all (·.holds [5, 0, 0]) = true := by decide

/-- info: [true, true, false, true] -/
#guard_msgs in
#eval [answers 3 two usual, answers 3 two (wider usual 128 1024), answers 3 two (wider usual 1024 1024),
  (M155Again.again 3 two (wider usual 128 1024) 1024).result.found.answers]

/-! ## A contradiction, checked by the kernel

`2a + 1 ≤ 2b` and `2b ≤ 2a + 1` can't hold together, and a division by 2 shows it. The first guard stands there 54 times. With the two long guards over two other unknowns, 58 facts are there from the start. Guard 3 only uses up the divisors. -/

def crowd : List Con := [⟨1, [0, 0, 2, -2], 1⟩, ⟨2, [0, 0, -2, 2], -1⟩, ⟨3, [0, 0, 0, -2100], 2⟩] ++ List.replicate 53 ⟨4, [0, 0, 2, -2], 1⟩ ++
  [⟨57, [3 * 2 ^ 80 + 1, -(2 ^ 79 + 5), 0, 0], -2 ^ 90⟩, ⟨58, [-(2 ^ 78 + 1), 3 * 2 ^ 80 + 1, 0, 0], -2 ^ 91⟩]

theorem crowd_now : answers 4 crowd usual = true := by decide +kernel

/-- **An answer is lost with the command's own limits and longer sums**: their facts take the last two places before the division by 2. -/
theorem crowd_lost : answers 4 crowd (wider usual 1024 1024) = false := by decide +kernel

/-- So the premise of `M145Equal.run_keeps` can't be left out, for these limits either. -/
theorem premise_needed : ¬ ∀ (n : Nat) (gs : List Con), answers n gs usual = true → answers n gs (wider usual 1024 1024) = true :=
  fun h => absurd (h 4 crowd crowd_now) (by rw [crowd_lost]; exact Bool.false_ne_true)

/-- **A client of the theorems**: more bits for the last sum keep the answer, and so does the second search. Neither is run here. -/
theorem crowd_last : answers 4 crowd (wider usual 128 1024) = true := by
  have h := crowd_now
  unfold answers at h ⊢
  rw [M113Look.run_same] at h ⊢
  exact M155Again.last_keeps (lim := usual) (f := 1024) (by decide) h

theorem crowd_again : (M155Again.again 4 crowd (wider usual 128 1024) 1024).result.found.answers = true :=
  M155Again.again_keeps (lim := usual) (by decide) (by decide) (by decide) crowd_now

/-- info: 'Cleap.Bridge.M155Again.last_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M155Again.last_keeps
/-- info: 'Cleap.Bridge.M155Again.again_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M155Again.again_answers
/-- info: 'Cleap.Tests.M155Lost.premise_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms premise_needed

end Cleap.Tests.M155Lost
