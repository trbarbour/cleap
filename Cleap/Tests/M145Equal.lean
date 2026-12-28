import Cleap.Bridge.M145Equal

/-!
# Cleap.Tests.M145Equal: longer sums keep the answers that no sum of the rounds stood in the way of, and can lose another one (step M145)

doc/TASK-LEAN-AFTER-1147.md M145; doc/reports/REPORT-M145.md. Lean's kernel runs the searches itself here.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M145Equal

namespace Cleap.Tests.M145Equal

/-- The limits of `#logic_neg_find`. -/
def usual : M92Joint.Limits := { caps := { table := 1024 } }

/-- Whether there is an answer, and whether no sum of the rounds was refused. -/
def ask (lim : M92Joint.Limits) (n : Nat) (gs : List Con) : Bool × Bool :=
  let r := M113Look.run n gs lim
  (r.found.answers, clear r)

/-- `2c·a = 2c·b + c`, step M39's family. -/
def twos (c : Nat) : List Con := [⟨1, [2 * c, -(2 * c)], c⟩, ⟨2, [-(2 * c), 2 * c], -c⟩]

/-- **A client of the theorem**: the answer with the usual limits is computed, the one with 1,024 bits isn't. -/
theorem kept : (M113Look.run 2 (twos (7)) (wider usual 1024 1024)).found.answers = true := by
  have h1 : (M113Look.run 2 (twos (7)) usual).found.answers = true := by decide +kernel
  have h2 : clear (M113Look.run 2 (twos (7)) usual) = true := by decide +kernel
  exact run_keeps (n := 2) (gs := twos (7)) (lim := usual) (by decide) (by decide) h2 h1

/-- What the longer sums are for: with 128 and 256 bits there is no answer, and sums of the rounds were refused. Ten divisors are enough to see it. -/
theorem gained : let few : M92Joint.Limits := { usual with divisors := 10 }
    ask few 2 (twos (10 ^ 77)) = (false, false) ∧ ask (wider few 1024 1024) 2 (twos (10 ^ 77)) = (true, true) := by decide +kernel

/-- Three guards with small numbers and two unknowns. -/
def crowded : List Con := [⟨1, [-5, 4], 2⟩, ⟨2, [-2, 4], -10⟩, ⟨3, [-3, -5], 7⟩]

/-- Room for five facts, and sums of at most five bits. -/
def tight : M92Joint.Limits := { facts := 5, pivots := 1000, divisors := 200, caps := { table := 1024, rounds := 5, final := 1024 } }

/-- **The premise is needed.** A sum of the rounds was refused here, and there was an answer. With 1,024 bits the fact is kept, it takes a place among the five, and the answer is lost. -/
theorem lost : ask tight 2 crowded = (true, false) ∧ (ask (wider tight 1024 1024) 2 crowded).1 = false := by decide +kernel

/-- The same with room for 60 facts. -/
def spacious : M92Joint.Limits := { tight with facts := 60 }

/-- Then no sum is refused, so the theorem gives the answer with 1,024 bits. -/
theorem roomy : (M113Look.run 2 crowded (wider spacious 1024 1024)).found.answers = true :=
  run_keeps (lim := spacious) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- info: 'Cleap.Bridge.M145Equal.rounds_wider' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rounds_wider
/-- info: 'Cleap.Bridge.M145Equal.run_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_keeps
/-- info: 'Cleap.Tests.M145Equal.kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kept
/-- info: 'Cleap.Tests.M145Equal.lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lost

end Cleap.Tests.M145Equal
