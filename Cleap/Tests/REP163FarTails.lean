import Cleap.Tests.REP163Far

/-!
# Cleap.Tests.REP163FarTails: what these weights give for the list of step REP142 (step REP163)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP163.md. From `scripts/rep163/region.py`; nothing relies on how the weights
were found.
-/

namespace Cleap.Tests.REP163.Far

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse
open REP142Best (tails)

set_option Elab.async false
set_option maxRecDepth 100000

theorem share1 : Nat.ble 17118623 (share (trie weights) 0) = true := by decide +kernel
theorem share2 : Nat.ble 17501124 (share (trie weights) 1) = true := by decide +kernel
theorem share3 : Nat.ble 17220549 (share (trie weights) 2) = true := by decide +kernel
theorem share4 : Nat.ble 17352487 (share (trie weights) 3) = true := by decide +kernel
theorem share5 : Nat.ble 17342076 (share (trie weights) 4) = true := by decide +kernel
theorem share6 : Nat.ble 16998252 (share (trie weights) 5) = true := by decide +kernel
theorem share7 : Nat.ble 16958537 (share (trie weights) 6) = true := by decide +kernel

/-- All weights. -/
theorem enough : 120491648 ≤ total (weight (trie weights)) fields := shares share1 share2 share3 share4 share5 share6 share7

theorem all : sum (load (weight (trie weights)) fields) (plain tails) ≤ 120491648 := Nat.le_of_ble_eq_true (by decide +kernel)

/-- The most that a tail of the list lacks. -/
def most : Nat := 4929

theorem each : ((plain tails).all fun w => Nat.ble (cap - load (weight (trie weights)) fields w) most) = true := by decide +kernel

end Cleap.Tests.REP163.Far
