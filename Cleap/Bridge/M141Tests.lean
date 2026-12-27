import Cleap.Bridge.M121Long
import Cleap.Bridge.M141Pick

/-!
# Cleap.Bridge.M141Tests: the bakery and the exams by every way to look lines up (step M141)

doc/TASK-LEAN-AFTER-1033.md M141; doc/reports/REPORT-M141.md. The kernel checks every line here. Lines are counted from 0.
-/

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M112Store
open Cleap.Bridge.M121Long
open Cleap.Bridge.M141Pick

namespace Cleap.Bridge.M141Tests

/-- The choices with the numbers that were measured. -/
def shape : Derivation → Way := byShape 16 16

/-- The four checks and the choice. -/
def ways (n : Nat) (gs : List Con) (D : Derivation) : List (Option (Option Refused)) :=
  [some (check n gs D), some (checkTree n gs D), checkGiven n gs (.of D), some (checkNear n gs D), some (checkPick shape n gs D)]

/-- They agree, always. -/
theorem ways_agree (n : Nat) (gs : List Con) (D : Derivation) : ways n gs D = List.replicate 5 (some (check n gs D)) := by
  unfold ways
  rw [checkTree_eq, given_of, checkNear_eq, checkPick_eq]; rfl

/-! ## Mutations -/

/-- Line `i` with its constant raised by one: the line doesn't follow any more. -/
def raised (i : Nat) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with says := (l.says.1, l.says.2 + 1) } }
/-- Line `i` made from itself. -/
def itself (i : Nat) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with how := .sum [(1, .line i)] } }

/-- The line that is refused first, or none if it is the end or nothing. -/
def line? : Option Refused → Option Nat
  | some (.line i _) => some i
  | _ => none

/-- Four weeks of demand. -/
def four : List Nat := (List.range 28).map fun i => 37 + i * 17 % 29
def four_time : Nat := (four.map (whole 12)).sum - 1

/-- **29 lines for the bakery**: accepted by every way, and an early, a middle and a late wrong line are each the first that is named. Two wrong lines: the earlier one. -/
theorem bakery : ∀ w ∈ [Way.list, .tree, .near], let say := fun D => checkWay 28 (batches 12 four four_time) D w; let D := baked 12 four four_time
    say D = none ∧ line? (say (raised 0 D)) = some 0 ∧ line? (say (raised 14 D)) = some 14 ∧ line? (say (raised 28 D)) = some 28 ∧
      say (itself 0 D) = some (.line 0 (.notEarlier 0)) ∧ say (itself 28 D) = some (.line 28 (.notEarlier 28)) ∧ line? (say (raised 3 (raised 28 D))) = some 3 := by decide +kernel

/-- **25 lines for five exams in four slots**, the same. -/
theorem five : ∀ w ∈ [Way.list, .tree, .near], let say := fun D => checkWay 20 (exams 4) D w; let D := placed 4
    say D = none ∧ line? (say (raised 0 D)) = some 0 ∧ line? (say (raised 12 D)) = some 12 ∧ line? (say (raised 24 D)) = some 24 ∧
      say (itself 0 D) = some (.line 0 (.notEarlier 0)) ∧ say (itself 24 D) = some (.line 24 (.notEarlier 24)) ∧ line? (say (raised 3 (raised 24 D))) = some 3 := by decide +kernel

/-! ## The choice -/

/-- The bakery's last sum names every line, and the exams' lines name their neighbours. Below 16 lines it is today's check. -/
theorem chosen : shape (baked 12 four four_time) = .tree ∧ shape (placed 4) = .near ∧ shape (placed 3) = .list ∧ (placed 3).lines.length = 13 := by decide +kernel

/-- The boundary, and no line at all. -/
theorem boundary : atLeast 16 (List.range 15) = false ∧ atLeast 16 (List.range 16) = true ∧ shape ⟨[], .row 0⟩ = .list := by decide +kernel

/-- **The soundness is that of today's check**, for any choice. -/
theorem five_none (y : List Nat) : ¬ Cleap.Bridge.LeastPoint.Sol (exams 4) y :=
  checkPick_sound (choose := shape) (n := 20) (D := placed 4) (by decide +kernel)

/--
info: 'Cleap.Bridge.M141Pick.checkPick_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkPick_eq
/--
info: 'Cleap.Bridge.M141Pick.checkPick_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkPick_sound
/--
info: 'Cleap.Bridge.M141Pick.atLeast_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms atLeast_iff
/--
info: 'Cleap.Bridge.M141Tests.five_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms five_none

end Cleap.Bridge.M141Tests
