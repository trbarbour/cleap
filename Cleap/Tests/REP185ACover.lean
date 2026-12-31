import Cleap.Bridge.REP185ARoute
import Cleap.Tests.REP185ACheck

/-!
# Cleap.Tests.REP185ACover: all patterns end in searches (step REP185A)

doc/trace/REP185A.md; results in doc/reports/REPORT-REP185A.md. A number below 8 says which of the three lists have a letter. State 2 is
the table for the letters 1 to 6, with letter 0 in all lists. Each proof takes the kernel about 20 seconds at most.
-/

namespace Cleap.Tests.REP185A

open Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare

set_option Elab.async false
set_option maxRecDepth 100000

/-- The classes with a letter in all three lists, without this letter: 29 of step REP185's 30. -/
def tails : List (List Nat) := [
  [0, 0, 0, 1, 2, 4], [0, 1, 1, 1, 2, 4], [1, 1, 1, 1, 2, 4], [1, 1, 1, 1, 2, 6], [1, 1, 1, 1, 6, 6], [3, 3, 5, 5, 6, 6],
  [7, 0, 0, 0, 1, 2], [7, 0, 1, 1, 1, 6], [7, 1, 1, 1, 1, 6], [7, 1, 1, 1, 6, 6], [7, 1, 3, 5, 6, 6], [7, 3, 3, 5, 5, 6],
  [7, 7, 0, 0, 0, 0], [7, 7, 0, 0, 0, 1], [7, 7, 0, 0, 1, 1], [7, 7, 0, 1, 1, 1], [7, 7, 1, 1, 1, 1], [7, 7, 0, 1, 2, 4],
  [7, 7, 1, 1, 2, 4], [7, 7, 0, 1, 1, 6], [7, 7, 1, 1, 1, 6], [7, 7, 1, 1, 2, 6], [7, 7, 1, 1, 6, 6], [7, 7, 0, 3, 5, 6],
  [7, 7, 1, 2, 5, 6], [7, 7, 1, 3, 6, 6], [7, 7, 1, 3, 5, 6], [7, 7, 3, 3, 5, 6], [7, 7, 3, 3, 5, 5]]

/-- Whether all orders of some classes end in searches. -/
noncomputable def covered (i n : Nat) : Bool :=
  every (fun t => every (fun t => route node lesson 12 2 (encode (7 :: t))) (orders 6 t)) ((tails.drop i).take n)

theorem no_common : route node lesson 12 0 (encode [0, 1, 1, 2, 2, 4, 4]) = true := by decide +kernel

theorem covered_0 : covered 0 6 = true := by decide +kernel
theorem covered_6 : covered 6 7 = true := by decide +kernel
theorem covered_13 : covered 13 5 = true := by decide +kernel
theorem covered_18 : covered 18 3 = true := by decide +kernel
theorem covered_21 : covered 21 3 = true := by decide +kernel
theorem covered_24 : covered 24 3 = true := by decide +kernel
theorem covered_27 : covered 27 2 = true := by decide +kernel

end Cleap.Tests.REP185A
