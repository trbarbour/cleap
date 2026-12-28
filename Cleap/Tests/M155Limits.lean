import Cleap.Bridge.NegFind
import Cleap.Bridge.M155Again

/-!
# Cleap.Tests.M155Limits: the limits of `#logic_neg_find` lose no answer (step M155)

doc/reports/REPORT-M155.md; doc/trace/M155L.md. The command allows 1,024 bits for the last sum of a derivation, where step LU4 allowed 256.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind (limits commandLimits)

namespace Cleap.Tests.M155Limits

/-- Only the last sum has another limit. -/
theorem only_last : commandLimits = M145Equal.wider limits limits.caps.rounds 1024 := rfl

example : commandLimits.caps = { table := 1024, rounds := 128, final := 1024 } := rfl

/-- **Every answer that the search had with step LU4's limits, it has with the command's.** -/
theorem command_keeps {n : Nat} {gs : List Con} (h : (M113Look.run n gs limits).found.answers = true) : (M113Look.run n gs commandLimits).found.answers = true := by
  rw [M113Look.run_same] at h ⊢
  rw [only_last]
  exact M155Again.last_keeps (by decide) h

/-- `385a + 560b ≤ 7·10^38·c + 3000` and `35 ≤ 8a + b`: lost with 1,024 bits for the sums of the rounds too. -/
def two : List Con := [⟨1, [385, 560, -7 * 10 ^ 38], -3000⟩, ⟨2, [-8, -1, 0], 35⟩]

/-- info: [true, false] -/
#guard_msgs in
#eval [commandLimits, M145Equal.wider commandLimits 1024 1024].map fun lim => (M113Look.run 3 two lim).found.answers

/-- info: 'Cleap.Tests.M155Limits.command_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms command_keeps

end Cleap.Tests.M155Limits
