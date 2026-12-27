import Cleap.Bridge.M99Keep
import Cleap.Bridge.M94Tests
import Cleap.Bridge.M88Tests

/-!
# Cleap.Bridge.M99Tests: a contradiction in a stream of changes (step M99)

doc/TASK-LEAN-AFTER-867.md M99; doc/reports/REPORT-M99.md. The kernel works out every case. Rows and lines are counted from 0.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M99Keep

namespace Cleap.Bridge.M99Tests

/-! ## The first system

`2 ≤ a`, `b ≤ 9`, `a ≤ b`, `b ≤ 1`. The second row isn't needed. -/

def g (cs : List Int) (k : Int) : Con := ⟨0, cs, k⟩
def start : List Con := [g [-1, 0] 2, g [0, 1] (-9), g [1, -1] 0, g [0, 1] (-1)]
def proof : Derivation := ⟨[⟨.sum [(1, .row 0), (1, .row 2)], ([0, -1], 2)⟩, ⟨.sum [(1, .line 0), (1, .row 3)], ([0, 0], 1)⟩], .line 1⟩

/-- All four rows, and the three that are named. -/
def whole : Kept 2 := ⟨start, proof, by decide +kernel⟩
def small : Kept 2 := whole.narrow

theorem small_is : small.rows = [g [-1, 0] 2, g [1, -1] 0, g [0, 1] (-1)] ∧
    small.how = ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0, -1], 2)⟩, ⟨.sum [(1, .line 0), (1, .row 2)], ([0, 0], 1)⟩], .line 1⟩ := by decide +kernel

/-! ## A stream, with its maps -/

/-- A row in front, two exchanges, a second `b ≤ 1` at the end, and the row that isn't needed goes. -/
def edits : List Edit := [.insert 0 (g [1, 1] (-7)), .swap 0 3, .swap 1 4, .insert 5 (g [0, 1] (-1)), .delete 2]

def last : List Con := [g [1, -1] 0, g [0, 1] (-1), g [1, 1] (-7), g [-1, 0] 2, g [0, 1] (-1)]

/-- **The small one goes through, with its map at the end. The whole one is lost at the last edit**, since it has a row for `b ≤ 9`. -/
theorem stream : follow edits start [0, 2, 3] = some (last, [3, 0, 1]) ∧ follow edits.dropLast start [0, 1, 2, 3] ≠ none ∧ follow edits start [0, 1, 2, 3] = none := by decide +kernel

/-- The map fits, by the theorem and without a look at the rows. -/
theorem stream_fits : fits [3, 0, 1] small.rows last = true := follow_fits (by decide +kernel) (by decide +kernel) stream.1

/-- **So the last system has no solution**, by the check of the first. -/
theorem stream_none (y : List Nat) : ¬ Sol last y := keeps small stream_fits

/-- The carried derivation, with the new numbers. Step M23's check takes it. -/
theorem stream_proof : small.reuse last = some ⟨[⟨.sum [(1, .row 3), (1, .row 0)], ([0, -1], 2)⟩, ⟨.sum [(1, .line 0), (1, .row 1)], ([0, 0], 1)⟩], .line 1⟩ := by decide +kernel

/-! ## One change at a time -/

def after (e : Edit) : List Con := (e.apply start).getD []

/-- **A row put in** shifts those after it. -/
theorem inserted : step (.insert 1 (g [5, 5] 0)) [0, 2, 3] = some [0, 3, 4] ∧ fits [0, 3, 4] small.rows (after (.insert 1 (g [5, 5] 0))) = true := by decide +kernel

/-- With the old numbers the evidence is refused. -/
theorem inserted_old : check 2 (after (.insert 1 (g [5, 5] 0))) proof ≠ none := by decide +kernel

/-- **Another order.** -/
theorem reordered : step (.swap 0 3) [0, 2, 3] = some [3, 2, 0] ∧ fits [3, 2, 0] small.rows (after (.swap 0 3)) = true := by decide +kernel

/-- **A row that isn't needed goes.** The small one stays and the whole one doesn't, looked up as well. -/
theorem unused_gone : step (.delete 1) [0, 2, 3] = some [0, 1, 2] ∧ (small.reuse (after (.delete 1))).isSome = true ∧ step (.delete 1) [0, 1, 2, 3] = none ∧
    places [g [7, 0] 0] (after (.delete 1)) = none := by decide +kernel

/-- `b ≤ 9` is there in the shape of `b ≤ 1`, so the whole one is found again by looking up. **Two kept rows may go to one place.** -/
theorem unused_covered : (whole.reuse (after (.delete 1))).isSome = true ∧ places start (after (.delete 1)) = some [0, 2, 1, 2] := by decide +kernel

/-- **A row that is needed goes**, and the evidence with it. That is right: 2, 2 is a solution. -/
theorem used_gone : step (.delete 3) [0, 2, 3] = none ∧ small.reuse (after (.delete 3)) = none ∧ Sol (after (.delete 3)) [2, 2] := by unfold Sol; decide +kernel

/-- **It was there twice**: the edit's map is lost with the row, and looking up finds the other. -/
def twice : List Con := start ++ [g [0, 1] (-1)]
theorem double : step (.delete 3) [0, 2, 3] = none ∧ (small.reuse (((Edit.delete 3).apply twice).getD [])).isSome = true := by decide +kernel

/-! ## Changed numbers -/

/-- **A tighter guard**, `3 ≤ a`: the lines are worked out again, and the end says 2 instead of 1. The old lines are refused. -/
theorem tighter : (small.reuse (after (.change 0 (g [-1, 0] 3)))).map (·.lines.map (·.says)) = some [([0, -1], 3), ([0, 0], 2)] ∧
    check 2 (after (.change 0 (g [-1, 0] 3))) proof = some (.line 0 (.differs ([0, -1], 3))) := by decide +kernel

/-- **A looser one is no contradiction**: with `1 ≤ a` there is the solution 1, 1. -/
theorem looser : small.reuse (after (.change 0 (g [-1, 0] 1))) = none ∧ Sol (after (.change 0 (g [-1, 0] 1))) [1, 1] := by unfold Sol; decide +kernel

/-- **A public number in two guards**, `p ≤ a` and `b ≤ q`. From 2, 1 to 6, 4 one row gets tighter and one looser. No map fits, and the evidence is found all the same, as it is checked with the new numbers. -/
def input (p q : Int) : List Con := [g [-1, 0] p, g [1, -1] 0, g [0, 1] (-q)]
theorem input_changed : (small.reuse (input 6 4)).isSome = true ∧ (places small.rows (input 6 4)).map (fits · small.rows (input 6 4)) = some false ∧ small.reuse (input 4 4) = none := by decide +kernel

/-! ## A division -/

/-- `2a + 1 ≤ 2b` and `2b ≤ 2a`. The division by 2 makes `a + 1 ≤ b` of the first, by exact integer bound tightening. -/
def odd : Kept 2 := ⟨[g [2, -2] 1, g [-2, 2] 0], ⟨[⟨.div 2 (.row 0), ([1, -1], 1)⟩, ⟨.sum [(2, .line 0), (1, .row 1)], ([0, 0], 2)⟩], .line 1⟩, by decide +kernel⟩
theorem odd_tighter : (odd.reuse [g [-2, 2] 0, g [2, -2] 2]).map (·.lines.map (·.says)) = some [([1, -1], 1), ([0, 0], 2)] ∧
    (odd.reuse [g [-2, 2] 0, g [2, -2] 3]).map (·.lines.map (·.says)) = some [([1, -1], 2), ([0, 0], 4)] := by decide +kernel

/-! ## Not a contradiction: a search that ended without an order -/

/-- **Step M94's failed search can't be kept.** Its system has the solution 0, 0, 0, so no derivation makes a `Kept` of it. And its answer changes with one more row (`M94Tests.late_repair`). -/
def two : List Con := [g [-1, 1, 2] 0]
theorem not_kept (D : Derivation) : keep? 3 two D = none := by
  have h := check_of_sol (n := 3) (gs := two) (y := [0, 0, 0]) (by unfold Sol; decide +kernel) D
  unfold keep?
  split
  · rename_i e; rw [e] at h; cases h
  · rfl

/-- **The other way round**: `a + 2t + 1 ≤ 0` has a contradiction, and the search for an order fails (`M94Tests.never_failed`). With `1 ≤ 0` added the search finds an order. The contradiction stays. -/
def never : Kept 2 := ⟨[g [1, 2] 1], ⟨[], .row 0⟩, by decide +kernel⟩
theorem never_stays : (never.reuse [g [0, 0] 1, g [1, 2] 1]).isSome = true := by decide +kernel

/-! ## The term -/

/-- **The diamond of step M88 with one guard more in front, and the others in another order.** The evidence for the first term, found after eliminations, excludes the second. -/
def moved : M21Client.Guards := ([1, 1, 1, 1, 1], -50) :: M88Tests.diamond.reverse
def kept : Kept 5 := (⟨M88Tests.guards 5 M88Tests.diamond, M88Tests.carried true 5 [1, 2, 3, 4] M88Tests.diamond M88Tests.diamondEnd, by decide +kernel⟩ : Kept 5).narrow
theorem moved_found : (kept.reuse (M88Tests.guards 5 moved)).isSome = true := by decide +kernel
theorem moved_excl : AbsRules.Excl .nil (M21Client.query 5 moved) :=
  let ⟨_, h⟩ := Option.isSome_iff_exists.mp moved_found
  reuse_excl (K := kept) h

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M99Keep.replay_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replay_check
/-- info: 'Cleap.Bridge.M99Keep.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms keeps
/-- info: 'Cleap.Bridge.M99Keep.narrow_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms narrow_reuse
/-- info: 'Cleap.Bridge.M99Keep.follow_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms follow_fits
/-- info: 'Cleap.Bridge.M99Keep.reuse_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reuse_value
/-- info: 'Cleap.Bridge.M99Tests.moved_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms moved_excl

end Cleap.Bridge.M99Tests
