import Cleap.Bridge.M228Lost
import Cleap.Tests.M220Tests

/-!
# Cleap.Tests.M228Tests: when the longer check loses an answer of the table (step M228)

doc/TASK-LEAN-AFTER-1702.md M228; doc/reports/REPORT-M228.md. `scripts/m228` has the requests where the program does.
-/

open Cleap.Bridge.M197Found (share)
open Cleap.Bridge.M220Spare
open Cleap.Bridge.M228Lost

namespace Cleap.Tests.M228Tests

/-! ## Tight examples

Eight alternatives, 3,200 for all and so 800 for the fast way: an equal part is 100. The first alternative has a result. -/

/-- Its search uses `search` after `before`, its check needs `check`, and the other seven use nothing. -/
def first (search check : Nat) : List Step := ⟨8, 7, search, 0, some (check, 0)⟩ :: (List.range 7).reverse.map fun i => ⟨8, i, 0, 0, none⟩

/-- **A loss with a check that needs one more than two parts**: a 16th of the whole limit and one. The table needs 2,300. -/
example : Lost 3200 2300 (first 100 201) ⟨700, 0⟩ := by decide

/-- With two parts exactly the check is accepted. -/
example : ¬ Lost 3200 2300 (first 100 200) ⟨700, 0⟩ ∧ accepts spare 800 (first 100 200) ⟨700, 0⟩ = true := by decide

/-- **The band of `lost_band` is reached at both ends**: it is an equal part wide, and a table that needs one more or 100 less loses nothing. -/
example : Lost 3200 2300 (first 100 201) ⟨700, 0⟩ ∧ Lost 3200 2201 (first 100 201) ⟨700, 0⟩ ∧ ¬ Lost 3200 2301 (first 100 201) ⟨700, 0⟩ ∧ ¬ Lost 3200 2200 (first 100 201) ⟨700, 0⟩ := by decide

/-- **`lost_part` can't say two parts**: where less than a part was left before the search, the check has less than two. Here it needs 102, and the whole limit is 31 times that. -/
example : Lost 3200 2201 (first 100 102) ⟨799, 0⟩ ∧ Step.allowed spare 800 ⟨8, 7, 100, 0, none⟩ ⟨799, 0⟩ = 101 := by decide

/-- With an equal part exactly there is none. -/
example : ¬ Lost 3200 2201 (first 100 100) ⟨799, 0⟩ := by decide

/-- What a search is over takes no part from the check, so the same check that needs two parts is accepted. -/
example : accepts spare 800 [⟨8, 7, 100, 5000, some (200, 0)⟩] ⟨700, 0⟩ = true := by decide

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M228Lost.lost_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lost_band

/-- info: 'Cleap.Bridge.M228Lost.lost_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lost_part

/-- info: 'Cleap.Bridge.M228Lost.two_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms two_parts

/-- info: 'Cleap.Bridge.M228Lost.lost_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lost_two

end Cleap.Tests.M228Tests
