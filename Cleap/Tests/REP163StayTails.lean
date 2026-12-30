import Cleap.Tests.REP163Stay

/-!
# Cleap.Tests.REP163StayTails: what these weights give for the list of step REP142 (step REP163)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP163.md. From `scripts/rep163/region.py`; nothing relies on how the weights
were found.
-/

namespace Cleap.Tests.REP163.Stay

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse
open REP142Best (tails)

set_option Elab.async false
set_option maxRecDepth 100000

theorem share1 : Nat.ble 19487234 (share (trie weights) 0) = true := by decide +kernel
theorem share2 : Nat.ble 19311735 (share (trie weights) 1) = true := by decide +kernel
theorem share3 : Nat.ble 16345582 (share (trie weights) 2) = true := by decide +kernel
theorem share4 : Nat.ble 17643994 (share (trie weights) 3) = true := by decide +kernel
theorem share5 : Nat.ble 17394155 (share (trie weights) 4) = true := by decide +kernel
theorem share6 : Nat.ble 18783679 (share (trie weights) 5) = true := by decide +kernel
theorem share7 : Nat.ble 17639654 (share (trie weights) 6) = true := by decide +kernel

/-- All weights. -/
theorem enough : 126606033 ≤ total (weight (trie weights)) fields := shares share1 share2 share3 share4 share5 share6 share7

theorem all : sum (load (weight (trie weights)) fields) (plain tails) ≤ 126606033 := Nat.le_of_ble_eq_true (by decide +kernel)

/-- The tails that stay. -/
def stay : List (List (Fin 7)) := [
  54305423053126054317057431015432601543270254316025431703276540427653045312605276430541632,
  54367206154320621345062543106543120725431075431201327654014276530152764301543276015436720213456702173456,
  254317603167452032674510327651403416752034267510351674204167352042765130452673104531762045327610462753104675312,
  526734105276413054312670543176205432761054631270561743205674312062134750654312706754312075416320754312607621345].flatMap REP63Seven.line

theorem few : cap * tails.length < 126606033 + (cap + sum (fun w => cap - load (weight (trie weights)) fields w) (plain stay)) :=
  Nat.le_of_ble_eq_true (by decide +kernel)

end Cleap.Tests.REP163.Stay
