import Cleap.Bridge.M173Refute
import Cleap.Bridge.M42Tests

/-!
# Cleap.Tests.M173Tests: past a condition on remainders, only to show that there is no solution (step M173)

doc/TASK-LEAN-AFTER-1314.md M173; doc/reports/REPORT-M173.md. A row `(cs, k)` says `cs · x + k ≤ 0`. The kernel runs step M53, the new search and all checks here.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (check Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M125Lazy (shows)
open Cleap.Bridge.M160Replay (Wide)
open Cleap.Bridge.M173Refute
open Cleap.Bridge

namespace Cleap.Tests.M173Tests

/-- The lines of the derivation, or why there is none. All unknowns but the first are in step M53's order. -/
def says (c : Care) (n : Nat) (rows : List Row) (limit : Nat := 100) : Option (Except Stop Nat) :=
  if hw : Wide n rows then some ((onward c limit (run limit n (List.range' 1 (n - 1)) rows) hw).map (·.1.lines.length)) else none

/-- How step M53 ends: whether it shows a contradiction, and whether it stopped at a condition on remainders. -/
def before (n : Nat) (rows : List Row) (limit : Nat := 100) : Bool × Bool :=
  let o := run limit n (List.range' 1 (n - 1)) rows
  (shows o, match o.fin with | .residual .. => true | _ => false)

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse nofun
  | .error _, .ok _ => .isFalse nofun

/-! ## Found past the condition -/

/-- `a ≤ 2t`, `3t ≤ b` and `2b < 3a`. So `3a ≤ 6t ≤ 2b < 3a`. -/
def squeezed : List Row := [([1, -2, 0], 0), ([0, 3, -1], 0), ([-3, 0, 2], 1)]

/-- **Step M53 stops at the condition on `t`. Going on without it finds the contradiction**, either way. -/
theorem past : before 3 squeezed = (false, true) ∧ says .plain 3 squeezed = some (.ok 2) ∧ says .tidy 3 squeezed = some (.ok 2) := by decide +kernel

/-- `a ≥ 8` and `a ≤ 0`: only the first unknown is left, and it is put together too. -/
def only : List Row := [([-1, 0], 8), ([1, 0], 0)]

theorem last_unknown : before 2 only = (false, false) ∧ says .tidy 2 only = some (.ok 1) := by decide +kernel

/-- What step M53 finds itself stays. -/
theorem kept : before 2 [([-2, -2], 10), ([1, 1], 0)] = (true, false) ∧ says .tidy 2 [([-2, -2], 10), ([1, 1], 0)] = some (.ok 1) := by decide +kernel

/-! ## What isn't found -/

/-- **`a = 2t` and `a = 2s + 1`.** There is a solution in fractions, and none in whole numbers. Only the conditions on remainders say so, and they are left out. -/
def parity : List Row := [([1, -2, 0], 0), ([-1, 2, 0], 0), ([1, 0, -2], -1), ([-1, 0, 2], 1)]

theorem lost_parity : before 3 parity = (false, true) ∧ says .plain 3 parity = some (.error .settled) ∧ says .tidy 3 parity = some (.error .settled) := by decide +kernel

/-- **The same rows with room for a solution**, `2b ≤ 3a`: there is one, and it is seen. The search comes to its end without a contradiction. -/
theorem solvable : says .tidy 3 [([1, -2, 0], 0), ([0, 3, -1], 0), ([-3, 0, 2], 0)] = some (.error .settled) ∧ seen 3 [([1, -2, 0], 1), ([0, 3, -1], 0), ([-3, 0, 2], -9)] 3 = true ∧
    says .tidy 3 [([1, -2, 0], 1), ([0, 3, -1], 0), ([-3, 0, 2], -9)] = some (.error .settled) := by decide +kernel

/-- No solution is seen where there is none, whatever the number of passes. -/
theorem none_seen : seen 3 squeezed 5 = false ∧ seen 3 parity 5 = false := by decide +kernel

/-- **At the limit there is no answer**, and the reply says which search stopped. -/
theorem limits : says .tidy 3 squeezed 0 = some (.error .before) ∧
    (refute (n := 3) .tidy 1 3 [0, 1, 2] squeezed (by decide +kernel)).map (·.1.lines.length) = .error (.wide 3) := by decide +kernel

/-- A row about another number of unknowns is refused before. -/
theorem narrow : says .tidy 3 (([1], 0) :: squeezed) = none := by decide +kernel

/-- **The first question of step M30's finder finds the same contradiction as one sum**, and neither the one in whole numbers only nor one where there is a solution. -/
theorem one_sum : (oneSum 100 3 squeezed).map (·.1.lines.length) = some 1 ∧ (oneSum 100 3 parity).isNone = true ∧ (oneSum 100 3 [([1, -2, 0], 0), ([0, 3, -1], 0), ([-3, 0, 2], 0)]).isNone = true := by
  decide +kernel

/-! ## The derivation itself -/

def shown : Option (M114Keep.Good 3 squeezed) := (onward .tidy 100 (run 100 3 [1, 2] squeezed) (by decide +kernel)).toOption

/-- **It isn't accepted for rows that have a solution**, where the last one is only a little weaker. -/
theorem tampered : (shown.map fun d => (check 3 (consOf [([1, -2, 0], 0), ([0, 3, -1], 0), ([-3, 0, 2], 0)]) d.1).isSome) = some true := by decide +kernel

/-! ## A client on the original term -/

/-- **The term has no value, by step M23's check of that derivation alone.** Step M53 doesn't find it with this order. -/
theorem client : AbsRules.Excl .nil (M21Client.query 3 squeezed) := by
  have h : ∃ d, shown = some d := Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨d, -⟩ := h
  refine M89Stop.excl_of_rows ?_
  rw [show (LeastPoint.system (SumFibre.numIx .nil) 0 (M21Client.query 3 squeezed)).1 = 3 by decide +kernel,
    show rowsOf (LeastPoint.system (SumFibre.numIx .nil) 0 (M21Client.query 3 squeezed)).2 = squeezed by decide +kernel]
  exact fun _ _ hz => M23Round.check_sound d.2 (M29Range.consOf_holds.mpr hz)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M173Refute.onward' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M173Refute.onward

/-- info: 'Cleap.Bridge.M173Refute.onward_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M173Refute.onward_keeps

/-- info: 'Cleap.Bridge.M173Refute.onward_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M173Refute.onward_none

/-- info: 'Cleap.Bridge.M173Refute.joined_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M173Refute.joined_keeps

/-- info: 'Cleap.Bridge.M173Refute.joined_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M173Refute.joined_none

/-- info: 'Cleap.Bridge.M173Refute.seen_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M173Refute.seen_right

/-- info: 'Cleap.Tests.M173Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms client

end Cleap.Tests.M173Tests
