import Cleap.Bridge.M161Last
import Cleap.Tests.M155Lost

/-!
# Cleap.Tests.M161Tests: clients of step M161's theorems (step M161)

doc/TASK-LEAN-AFTER-1258.md M161; doc/reports/REPORT-M161.md. The whole commands are measured outside the build (`scripts/m161`).
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M144Stops (look)
open Cleap.Bridge.M161Last

namespace Cleap.Tests.M161Tests

open Cleap.Tests.M155Lost (two crowd)

/-! ## Two guards and 58 guards -/

def said (gs : List Con) (n : Nat) (lim : M92Joint.Limits) : Option Bool := says (look n gs lim ()).1

theorem crowd_no : said crowd 4 NegFind.limits = some false := by decide +kernel

/-- **A client of `command_keeps`**: the contradiction that 1,024 bits everywhere lose stays one, and this isn't run. -/
theorem crowd_last : said crowd 4 lastOnly = some false := command_keeps crowd_no

/-- Adverse control: with 1,024 bits everywhere it is lost. -/
theorem crowd_all : said crowd 4 (M145Equal.wider NegFind.limits 1024 1024) = none := by decide +kernel

/-- info: [some true, some true, none] -/
#guard_msgs in #eval [NegFind.limits, lastOnly, M145Equal.wider NegFind.limits 1024 1024].map (said two 3)

/-! ## A gain

Step M135's `twos` with `c = 10⁷⁷`: only the last sum of the contradiction needs more than 256 bits. -/

/-- `2c·a = 2c·b + c`. -/
def long : List Con := let c := 10 ^ 77; [⟨1, [2 * c, -2 * c], -c⟩, ⟨2, [-2 * c, 2 * c], c⟩]

/-- info: [none, some false] -/
#guard_msgs in #eval [NegFind.limits, lastOnly].map (said long 2)

/-! ## The premise of `look_keeps`

The limit has to grow. With a shorter last sum an answer is lost. -/

theorem shorter_loses : said crowd 4 (withFinal NegFind.limits 1) = none := by decide +kernel

/-- info: 'Cleap.Bridge.M161Last.look_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms look_keeps
/-- info: 'Cleap.Bridge.M161Last.look_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms look_same
/-- info: 'Cleap.Tests.M161Tests.crowd_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms crowd_last

end Cleap.Tests.M161Tests
