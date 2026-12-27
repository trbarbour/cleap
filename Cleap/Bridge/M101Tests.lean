import Cleap.Bridge.M101Prune
import Cleap.Bridge.M88Tests

/-!
# Cleap.Bridge.M101Tests: derivations without their unused lines (step M101)

doc/TASK-LEAN-AFTER-867.md M101; doc/reports/REPORT-M101.md. The kernel works out every case. Lines are counted from 0.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M88Tests (diamond diamondEnd carried guards)
open Cleap.Bridge.M101Prune

namespace Cleap.Bridge.M101Tests

/-! ## The diamond of step M88 -/

/-- With copies there are seven lines, and the second copy of `1 ≤ s` is used by nothing. -/
def copies : Derivation := carried false 5 [1, 2, 3, 4] diamond diamondEnd
def shared : Derivation := carried true 5 [1, 2, 3, 4] diamond diamondEnd

theorem diamond_gap : copies.lines.length = 7 ∧ (List.range 7).filter (fun i => !needed copies i) = [1] ∧ (compact copies).lines.length = 6 := by decide +kernel

/-- **What is left of the copies is the derivation with shared rows, line by line**, and that one has nothing to leave out. -/
theorem diamond_same : compact copies = shared ∧ compact shared = shared := by decide +kernel

/-- **A gap that sharing doesn't close**: the evidence itself has a line that nothing uses, and it names another row of the chain. -/
def wasteful : Derivation := { diamondEnd with lines := diamondEnd.lines ++ [⟨.sum [(1, .row 5)], ((Cleap.Bridge.M88Tests.left 5 [1, 2, 3, 4] diamond)[5]?).getD ([], 0)⟩] }

/-- The translation carries that row back as well. **So prune the evidence first**: pruning the translation gives
the same here, but three more lines are translated for it. -/
theorem wasteful_gap : compact wasteful = diamondEnd ∧ (carried true 5 [1, 2, 3, 4] diamond wasteful).lines.length = 10 ∧
    compact (carried true 5 [1, 2, 3, 4] diamond wasteful) = shared := by decide +kernel

theorem wasteful_checked : check 5 (guards 5 diamond) (carried true 5 [1, 2, 3, 4] diamond wasteful) = none := by decide +kernel

theorem diamond_checked : check 5 (guards 5 diamond) (compact copies) = none := compact_check (by decide +kernel)

/-! ## A small derivation, with room for errors

`2 ≤ a`, `a ≤ b`, `b ≤ 1`. -/

def rows : List Con := [⟨1, [-1, 0], 2⟩, ⟨2, [1, -1], 0⟩, ⟨3, [0, 1], -1⟩]

/-- Lines 0 and 3 are used by nothing. -/
def D : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 2)], ([1, 0], -1)⟩, ⟨.sum [(1, .row 0), (1, .row 1)], ([0, -1], 2)⟩, ⟨.sum [(1, .line 1), (1, .row 2)], ([0, 0], 1)⟩,
  ⟨.sum [(2, .line 0)], ([2, 0], -2)⟩, ⟨.sum [(3, .line 2)], ([0, 0], 3)⟩], .line 4⟩

/-- **Three lines are left, with new numbers and the same row at the end.** -/
theorem small : check 2 rows D = none ∧
    compact D = ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0, -1], 2)⟩, ⟨.sum [(1, .line 0), (1, .row 2)], ([0, 0], 1)⟩, ⟨.sum [(3, .line 1)], ([0, 0], 3)⟩], .line 2⟩ ∧
    check 2 rows (compact D) = none ∧ find 2 rows (compact D).lines 3 (compact D).last = .ok ([0, 0], 3) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, compact_end (D := D) rfl⟩

/-- `D` with another line `i`. -/
def set (i : Nat) (l : Line) : Derivation := { D with lines := D.lines.set i l }

/-- **A wrong line that nothing uses goes, and the refusal with it.** So the check of the pruned derivation says nothing about line 0 of `D`. -/
theorem unused_wrong : check 2 rows (set 0 ⟨.sum [(1, .row 7)], ([1, 0], -1)⟩) = some (.line 0 (.noRow 7)) ∧ check 2 rows (compact (set 0 ⟨.sum [(1, .row 7)], ([1, 0], -1)⟩)) = none := by
  decide +kernel

/-- Lines 0 and 2 are wrong. **The first report changes**: it names line 1, which is line 2 of the original (`oldLine`), and the reason is the one that is wrong there. -/
def twice : Derivation := { D with lines := (D.lines.set 0 ⟨.sum [(1, .row 7)], ([1, 0], -1)⟩).set 2 ⟨.sum [(1, .line 1), (1, .row 2)], ([0, 0], 5)⟩ }
theorem second_report : check 2 rows twice = some (.line 0 (.noRow 7)) ∧ check 2 rows (compact twice) = some (.line 1 (.differs ([0, 0], 1))) ∧
    oldLine (needed twice) twice 1 = some 2 ∧ report 2 rows (needed twice) twice = some (.line 2 (.differs ([0, 0], 1))) := by decide +kernel

/-- **A forward reference stays one.** Line 2 names line 4, which comes later. Afterwards line 1 names line 2. The number 4 in the reason is `D`'s, 2 is the new one. -/
def forward : Derivation := set 2 ⟨.sum [(1, .line 4)], ([0, 0], 1)⟩
theorem forward_refused : check 2 rows forward = some (.line 2 (.notEarlier 4)) ∧ check 2 rows (compact forward) = some (.line 0 (.notEarlier 1)) ∧
    oldLine (needed forward) forward 0 = some 2 ∧ report 2 rows (needed forward) forward = some (.line 2 (.notEarlier 4)) := by decide +kernel

/-- **So does a line that names itself, and one that isn't there**, from a line or from the end. -/
theorem self_refused : check 2 rows (compact (set 4 ⟨.sum [(1, .line 4)], ([0, 0], 3)⟩)) = some (.line 0 (.notEarlier 0)) := by decide +kernel
theorem dangling_refused : check 2 rows (compact (set 4 ⟨.sum [(1, .line 9)], ([0, 0], 3)⟩)) = some (.line 0 (.notEarlier 1)) ∧
    check 2 rows (compact { D with last := .line 5 }) = some (.last (.notEarlier 0)) := by decide +kernel

/-- **A changed end is refused**: line 0 of the pruned derivation says `2 ≤ b`, which can hold. -/
theorem end_changed : check 2 rows { compact D with last := .line 0 } = some (.last (.leftover 1 (-1))) := by decide +kernel

/-- **The set has to be closed.** Without line 1, which line 2 names, the new number of line 1 is that of line 2 itself. -/
theorem not_closed : check 2 rows (prune (fun i => i == 2 || i == 4) D) = some (.line 0 (.notEarlier 0)) := by decide +kernel

/-- **What M23's check would lose with old numbers**: the lines without the unused ones and nothing renumbered. -/
theorem old_numbers : check 2 rows { D with lines := [D.lines[1], D.lines[2], D.lines[4]] } ≠ none := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M101Prune.check_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_kept
/-- info: 'Cleap.Bridge.M101Prune.prune_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms prune_line
/-- info: 'Cleap.Bridge.M101Prune.prune_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms prune_first
/-- info: 'Cleap.Bridge.M101Prune.oldLine_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms oldLine_rank
/-- info: 'Cleap.Bridge.M101Prune.compact_shortest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compact_shortest
/-- info: 'Cleap.Bridge.M101Prune.compact_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compact_check
/-- info: 'Cleap.Bridge.M101Prune.compact_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compact_end

end Cleap.Bridge.M101Tests
