import Cleap.Bridge.M105Carry
import Cleap.Bridge.M42Tests

/-!
# Cleap.Bridge.M105Tests: "no solution" carried from one system to the next (step M105)

doc/TASK-LEAN-AFTER-867.md M105; doc/reports/REPORT-M105.md. A row `(cs, k)` says `cs · x + k ≤ 0`. The first unknown `a` stays, `t` is at 1 and `s` at 2.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (value)
open Cleap.Bridge.M35Chain (Stop)
open Cleap.Bridge.M52Norm (norm)
open Cleap.Bridge.M78Compare (cleaner)
open Cleap.Bridge.M105Carry

namespace Cleap.Bridge.M105Tests

/-- What is seen of a state: the rows that the evidence uses, or the kept rows with a completion or step M52's stop. -/
inductive Shown where
  | gone (used : List Row)
  | complete (kept : List Row)
  | stopped (kept : List Row) (s : Stop)
  deriving DecidableEq

variable {limit n : Nat} {order : List Nat} {rows : List Row}

def shown : State limit n order rows → Shown
  | .gone g => .gone g.used
  | .live kept _ _ _ (.ok _) _ => .complete kept
  | .live kept _ _ _ (.error s) _ => .stopped kept s

/-- `t` and `s` go, in this order. -/
abbrev Two (rows : List Row) := State 100 3 [1, 2] rows

/-! ## Evidence that comes after two links -/

/-- `a + 2 ≤ t`. -/
def low : Row := ([1, -1, 0], 2)
/-- `t ≤ s`. -/
def mid : Row := ([0, 1, -1], 0)
/-- `s ≤ a + 1`. -/
def high : Row := ([-1, 0, 1], -1)
/-- `s ≤ t + 5`, which nothing needs. -/
def side : Row := ([0, -1, 1], -5)

/-- `a + 2 ≤ t ≤ s ≤ a + 1`, and the row that isn't needed. -/
def chain : Two [low, side, mid, high] := .start ..

/-- **None of the rows is impossible by itself, and the evidence uses three of the four.** -/
theorem chain_gone : [low, side, mid, high].map M89Stop.never = [false, false, false, false] ∧ shown chain = .gone [low, mid, high] := by decide +kernel

/-- **Reordered**, and with one of them twice. -/
theorem reordered : shown (chain.turn [high, mid, side, high, low]) = .gone [low, mid, high] := by decide +kernel

/-- **Strengthened**: `a + 4 ≤ t`, or `2t + 1 ≤ 2s`, which says more after the division. -/
theorem strengthened : shown (chain.turn [([1, -1, 0], 4), side, mid, high]) = .gone [low, mid, high] ∧
    shown (chain.turn [low, side, ([0, 2, -2], 1), high]) = .gone [low, mid, high] := by decide +kernel

/-- **A premise that isn't needed goes.** -/
theorem dropped_side : shown (State.drop [low] side [mid, high] chain) = .gone [low, mid, high] := by decide +kernel

/-- **A needed premise goes, and so does the evidence.** The order comes to the end, and `a = 0`, `t = 2`, `s = 0` is a solution. -/
theorem dropped_mid : shown (State.drop [low, side] mid [high] chain) = .complete [low, side, high] ∧ Holds [low, side, high] [0, 2, 0] :=
  ⟨by decide +kernel, by unfold Holds; decide +kernel⟩

/-- **Weakened**: with `a + 1 ≤ t` there are solutions, and the order comes to the end. -/
theorem weakened : shown (chain.turn [([1, -1, 0], 1), side, mid, high]) = .complete [([1, -1, 0], 1), side, mid, high] ∧
    Holds [([1, -1, 0], 1), side, mid, high] [0, 1, 1] := ⟨by decide +kernel, by unfold Holds; decide +kernel⟩

/-- **Weakened, and still without a solution**: `a + 4 ≤ t` was used and `a + 3 ≤ t` is there. The evidence ends, and the driver finds a new one. -/
theorem weakened_still : shown ((State.start 100 3 [1, 2] [([1, -1, 0], 4), side, mid, high]).turn [([1, -1, 0], 3), side, mid, high]) = .gone [([1, -1, 0], 3), mid, high] := by decide +kernel

/-- **The evidence keeps the rows with which it began.** After a stronger row the old one is enough again. -/
theorem there_and_back : shown ((chain.turn [([1, -1, 0], 4), mid, high]).turn [low, mid, high]) = .gone [low, mid, high] := by decide +kernel

/-- **A row more, whatever it is.** No order takes `t` out of `3t ≤ a`, so a new run would stop there. -/
theorem added : shown (chain.add ([-1, 3, 0], 0)) = .gone [low, mid, high] ∧
    shown (State.start 100 3 [1, 2] [([-1, 3, 0], 0), low, side, mid, high]) = .stopped [([-1, 3, 0], 0), low, side, mid, high] (.unsupported 1 0 ⟨0, 3⟩) := by decide +kernel

/-! ## Ordinary stops -/

/-- `3t ≤ a` and `s ≤ t`. -/
def stopRows : List Row := [([-1, 3, 0], 0), ([0, -1, 1], 0)]

def stop : Two stopRows := .start ..

/-- **The stop is step M52's**, with the unknown, the links before it, the row and the coefficient. -/
theorem stop_seen : shown stop = .stopped stopRows (.unsupported 1 0 ⟨0, 3⟩) := by decide +kernel

/-- **The cleaned rows don't change, and the stop stays**: a multiple, a weaker row, and one that always holds. -/
theorem stop_stays : shown (((stop.add ([-2, 6, 0], 0)).add ([-1, 3, 0], -1)).add ([0, 0, -1], 0)) = shown stop := by decide +kernel

/-- One of them goes again, and the rows come in another order. The kept rows are still the old ones. -/
theorem stop_drop : shown (State.drop [([-1, 3, 0], -1)] ([-2, 6, 0], 0) stopRows ((stop.add ([-2, 6, 0], 0)).add ([-1, 3, 0], -1))) = shown stop ∧
    shown (stop.turn stopRows.reverse) = shown stop := by decide +kernel

/-- **A row more can help**: with `t ≤ 0` the order comes to the end. A stop is never carried over a change of the kept rows. -/
theorem stop_repaired : shown (stop.add ([0, 1, 0], 0)) = .complete [([0, 1, 0], 0), ([0, -1, 1], 0)] := by decide +kernel

/-- **A stop at the limit on rows** has the number that would be needed. -/
theorem stop_wide : shown (State.start 1 2 [1] [([1, -1], 0), ([-1, 1], 0)]) = .stopped [([1, -1], 0), ([-1, 1], 0)] (.rows 1 0 2) := by decide +kernel

/-- **From evidence to a stop**: `mid` goes and `3t ≤ a` is there. The stop is shown, not the old evidence. -/
theorem gone_stops : shown ((chain.add ([-1, 3, 0], 0)).turn [([-1, 3, 0], 0), side, low, high]) = .stopped [([-1, 3, 0], 0), side, low, high] (.unsupported 1 0 ⟨0, 3⟩) := by decide +kernel

/-! ## A row that can't hold by itself -/

/-- `a + 1 ≤ 0` comes and goes. It is the only row that is used. After it all rows are cleaned again. -/
theorem single : shown (stop.add ([1, 0, 0], 1)) = .gone [([1, 0, 0], 1)] ∧ shown (State.drop [] ([1, 0, 0], 1) stopRows (stop.add ([1, 0, 0], 1))) = shown stop := by decide +kernel

/-- **All rows are used**, and one of them comes from a division: `2t ≤ 2a + 1` is `t ≤ a`, and `a + 1 ≤ t`. -/
theorem divided : shown (State.start 100 2 [1] [([-2, 2], -1), ([1, -1], 1)]) = .gone [([1, -1], 1), ([-1, 1], 0)] ∧ norm ([-2, 2], -1) = ([-1, 1], 0) := by decide +kernel

/-! ## Step M53's last rows -/

/-- One look at them finds the same, and names all four rows. So the row that isn't needed can't go. -/
theorem last : ((ofLast (M53Mixed.run 100 3 [1, 2] [low, side, mid, high])).map (·.used)) = some [low, side, mid, high] ∧
    ((ofLast (M53Mixed.run 100 3 [1, 2] [low, side, mid, high])).map fun g => (g.turn [low, mid, high]).isSome) = some false := by decide +kernel

/-- **Beside a condition on remainders**: `a ≤ 2t ≤ a` and `a + 1 ≤ 0`. -/
theorem last_residual : (ofLast (M53Mixed.run 100 2 [1] [([1, -2], 0), ([-1, 2], 0), ([1, 0], 1)])).isSome = true := by decide +kernel

/-! ## A client on the original term -/

/-- The rows of `chain` as guards. -/
def request : Guards := [low, side, mid, high]

/-- **The term has no total value**, by evidence that went through three changes and came back to its rows. -/
theorem client : Cleap.Bridge.AbsRules.Excl .nil (query 3 request) := by
  have h : ∃ g, (State.start 100 3 [1, 2] request |>.add ([-1, 3, 0], 0) |>.turn [high, mid, low] |>.turn request) = .gone g := by
    cases hs : (State.start 100 3 [1, 2] request |>.add ([-1, 3, 0], 0) |>.turn [high, mid, low] |>.turn request) with
    | gone g => exact ⟨g, rfl⟩
    | live kept c cl same reply is =>
      have : shown (State.start 100 3 [1, 2] request |>.add ([-1, 3, 0], 0) |>.turn [high, mid, low] |>.turn request) = .gone [low, mid, high] := by decide +kernel
      rw [hs] at this
      cases reply <;> cases this
  obtain ⟨g, -⟩ := h
  exact M89Stop.excl_of_rows (by
    rw [show (system (numIx .nil) 0 (query 3 request)).1 = 3 by decide +kernel, show rowsOf (system (numIx .nil) 0 (query 3 request)).2 = request by decide +kernel]
    exact g.excl)

end Cleap.Bridge.M105Tests

/-- info: 'Cleap.Bridge.M105Carry.core_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.core_mem
/-- info: 'Cleap.Bridge.M105Carry.core_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.core_excl
/-- info: 'Cleap.Bridge.M105Carry.Gone.turn_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.Gone.turn_mem
/-- info: 'Cleap.Bridge.M105Carry.clean_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.clean_clean
/-- info: 'Cleap.Bridge.M105Carry.resume_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.resume_run
/-- info: 'Cleap.Bridge.M105Carry.State.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.State.add
/-- info: 'Cleap.Bridge.M105Carry.State.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.State.drop
/-- info: 'Cleap.Bridge.M105Carry.State.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.State.turn
/-- info: 'Cleap.Bridge.M105Carry.State.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.State.sound
/-- info: 'Cleap.Bridge.M105Carry.State.stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.State.stops
/-- info: 'Cleap.Bridge.M105Carry.State.goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.State.goes
/-- info: 'Cleap.Bridge.M105Carry.State.solution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.State.solution
/-- info: 'Cleap.Bridge.M105Carry.State.turn_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.State.turn_gone
/-- info: 'Cleap.Bridge.M105Carry.drop_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.drop_same
/-- info: 'Cleap.Bridge.M105Carry.ofLast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Carry.ofLast
/-- info: 'Cleap.Bridge.M105Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M105Tests.client
