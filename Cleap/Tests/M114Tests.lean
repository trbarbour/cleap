import Cleap.Bridge.M114Keep
import Cleap.Bridge.M42Tests

/-!
# Cleap.Tests.M114Tests: what to keep of "no solution" while a system changes (step M114)

doc/TASK-LEAN-AFTER-928.md M114; doc/reports/REPORT-M114.md. A row `(cs, k)` says `cs · x + k ≤ 0`. The first unknown `a` stays, `t` is at 1 and `s` at 2.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M35Chain (Stop)
open Cleap.Bridge.M99Keep (Kept)
open Cleap.Bridge.M101Prune (compact)
open Cleap.Bridge.M105Carry (Gone)
open Cleap.Bridge.M114Keep

namespace Cleap.Tests.M114Tests

open Cleap.Bridge

/-- What is seen of a state: evidence, a completion, or step M52's stop. -/
inductive Seen where
  | gone
  | complete
  | stopped (s : Stop)
  deriving DecidableEq

variable {k : Keeper} {limit n : Nat} {order : List Nat} {rows : List Row}

def seen (st : Held k limit n order rows) : Seen := match st.ordinary with
  | none => .gone
  | some (_, none) => .complete
  | some (_, some s) => .stopped s

/-- The derivation that a state has for its rows. -/
def shown {pack : {n : Nat} → Kept n → Kept n} : Held (certs pack) limit n order rows → Option Derivation
  | .gone e => (Cert.shown e).map (·.1)
  | .live .. => none

/-- `a + 4 ≤ t`. -/
def low : Row := ([1, -1, 0], 4)
/-- `t ≤ s`. -/
def mid : Row := ([0, 1, -1], 0)
/-- `s ≤ a + 1`. -/
def high : Row := ([-1, 0, 1], -1)
/-- `s ≤ t + 5`, which nothing needs. -/
def side : Row := ([0, -1, 1], -5)

abbrev start (k : Keeper) (rows : List Row) : Held k 100 3 [1, 2] rows := .start ..

/-! ## The derivation -/

/-- **`t` goes, then `s`**: `a + 4 ≤ s`, and with `s ≤ a + 1` that is `3 ≤ 0`. The row 1 isn't named. -/
theorem written : shown (start whole [low, side, mid, high]) = some ⟨[⟨.sum [(1, .row 0), (1, .row 2)], ([1, 0, -1], 4)⟩, ⟨.sum [(1, .line 0), (1, .row 3)], ([0, 0, 0], 3)⟩], .line 1⟩ := by decide +kernel

/-- A row that had to be divided, and an upper bound against zero: `a + 1 ≤ t` and `2t ≤ 1`. -/
theorem divided : shown (.start whole 100 2 [1] [([1, -1], 1), ([0, 2], -1)]) =
    some ⟨[⟨.div 2 (.row 1), ([0, 1], 0)⟩, ⟨.sum [(1, .row 0), (1, .line 0)], ([1, 0], 1)⟩], .line 1⟩ := by decide +kernel

/-! ## One edit, and what each way does -/

/-- Is there an answer without a new run? The three ways: the names of the used rows, all rows and the derivation, and only what is used. -/
def stays (rows rows' : List Row) : List Bool :=
  let one := fun k : Keeper => match start k rows with
    | .gone e => (k.turn e rows').isSome
    | .live .. => false
  [one parents, one whole, one small]

/-- **A named bound changes**: with `p` for 4, `a + p ≤ t`. At 6 and at 3 there is still no solution. **At 3 the names say nothing any more, and the derivation still does**, as 2 is left at the
end. At 1 there is a solution, and each way sees that. -/
theorem bound : stays [low, side, mid, high] [([1, -1, 0], 6), side, mid, high] = [true, true, true] ∧ stays [low, side, mid, high] [([1, -1, 0], 3), side, mid, high] = [false, true, true] ∧
    stays [low, side, mid, high] [([1, -1, 0], 1), side, mid, high] = [false, false, false] ∧ M25Box.Holds [([1, -1, 0], 1), side, mid, high] [0, 1, 1] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by unfold M25Box.Holds; decide +kernel⟩

/-- **A row that isn't used gets weaker**, and does no harm to any. -/
theorem unused_weaker : stays [low, side, mid, high] [low, ([0, -1, 1], -9), mid, high] = [true, true, true] := by decide +kernel

/-- **It goes**: the derivation about all rows doesn't find it, although no line names it. -/
theorem unused_gone : stays [low, side, mid, high] [low, mid, high] = [true, false, true] := by decide +kernel

/-- **An ancestor of the last row goes.** There is a solution, `a = 0`, `t = 4`, `s = 0`, and all ways see it. -/
theorem ancestor_gone : stays [low, side, mid, high] [low, side, high] = [false, false, false] ∧ seen ((start small [low, side, mid, high]).turn [low, side, high]) = .complete ∧
    M25Box.Holds [low, side, high] [0, 4, 0] := ⟨by decide +kernel, by decide +kernel, by unfold M25Box.Holds; decide +kernel⟩

/-- **A multiple of a used row**: the names find it, and the derivation looks for the same coefficients only. -/
theorem multiple : stays [low, side, mid, high] [low, side, ([0, 2, -2], 0), high] = [true, false, false] := by decide +kernel

/-- **After a lost row the next evidence is about the new rows**, and after a row more the derivation is there for these too, with other numbers. -/
theorem later : shown (((start small [low, side, mid, high]).turn [([1, -1, 0], 3), mid, high]).add side) =
    some ⟨[⟨.sum [(1, .row 1), (1, .row 2)], ([1, 0, -1], 3)⟩, ⟨.sum [(1, .line 0), (1, .row 3)], ([0, 0, 0], 2)⟩], .line 1⟩ := by decide +kernel

/-! ## Refusals -/

/-- The derivation of `written`, with a line that nothing uses. -/
def wasteful : Derivation := ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([1, -2, 1], -1)⟩, ⟨.sum [(1, .row 0), (1, .row 2)], ([1, 0, -1], 4)⟩, ⟨.sum [(1, .line 1), (1, .row 3)], ([0, 0, 0], 3)⟩], .line 2⟩

/-- The line that nothing uses is wrong now. -/
def slip : Derivation := ⟨⟨.sum [(1, .row 0), (1, .row 1)], ([1, -2, 1], 0)⟩ :: wasteful.lines.drop 1, .line 2⟩

/-- **The original refusal comes first**, with the line and the row that it should say, although the short derivation is accepted. -/
theorem refused_first : (match admit 3 (consOf [low, side, mid, high]) slip with | .error r => some r | .ok _ => none) = some (.line 0 (.differs ([1, -2, 1], -1))) ∧
    check 3 (consOf [low, side, mid, high]) (compact slip) = none := by decide +kernel

/-- What the short one keeps: three of the four rows, and two of the three lines. -/
theorem kept_small : (match admit 3 (consOf [low, side, mid, high]) wasteful with | .error _ => none | .ok K => some (K.small.rows.map fun c => (c.cs, c.k), K.small.how.lines.length)) =
    some ([low, mid, high], 2) := by decide +kernel

def lost (K : Kept n) (rows : List Row) : Option Lost := match after K (consOf rows) with
  | .error l => some l
  | .ok _ => none

/-- Why nothing is found, for the whole derivation and for the short one. -/
def reasons (rows : List Row) : Option (Option Lost × Option Lost) := match admit 3 (consOf [low, side, mid, high]) wasteful with
  | .error _ => none
  | .ok K => some (lost K rows, lost K.small rows)

/-- **After an edit**: the end holds now, and both say the same number. A row that is gone is named. The row `side` is asked for by the whole one only. -/
theorem reasons_after : reasons [([1, -1, 0], 1), side, mid, high] = some (some (.refused (.last (.holds 0))), some (.refused (.last (.holds 0)))) ∧
    reasons [low, side, high] = some (some (.row ⟨0, mid.1, mid.2⟩), some (.row ⟨0, mid.1, mid.2⟩)) ∧ reasons [low, mid, high] = some (some (.row ⟨0, side.1, side.2⟩), none) := by decide +kernel

/-! ## Ordinary replies, and a derivation from the names -/

/-- **Step M52's stop is shown as it is**: no order takes `t` out of `3t ≤ a`. After an edit that brings it back, the old evidence isn't used. -/
theorem stops : seen (start small [([-1, 3, 0], 0), side]) = .stopped (.unsupported 1 0 ⟨0, 3⟩) ∧
    seen (((start small [low, side, mid, high]).add ([-1, 3, 0], 0)).turn [([-1, 3, 0], 0), side, low, high]) = .stopped (.unsupported 1 0 ⟨0, 3⟩) := by decide +kernel

/-- **The names are enough to find a derivation again**, for the used rows alone, and it is about all rows of the moment. With `3t ≤ a` among them a run on all rows would stop. -/
theorem found_again : (again? 100 3 [1, 2] [low, mid, high] [([-1, 3, 0], 0), low, side, mid, high]).map (·.1) =
    some ⟨[⟨.sum [(1, .row 1), (1, .row 3)], ([1, 0, -1], 4)⟩, ⟨.sum [(1, .line 0), (1, .row 4)], ([0, 0, 0], 3)⟩], .line 1⟩ := by decide +kernel

/-! ## A client on the original term -/

/-- The guards after the bound went from 4 to 3 and `side` went away. -/
def request : Guards := [([1, -1, 0], 3), mid, high]

/-- **The term with the changed guards has no value**, by the derivation that was found for the old ones. -/
theorem client : AbsRules.Excl .nil (query 3 request) := by
  have h : (shown ((start small [low, side, mid, high]).turn request)).isSome = true := by decide +kernel
  cases hs : (start small [low, side, mid, high]).turn request with
  | live => rw [hs] at h; cases h
  | gone e =>
    exact M89Stop.excl_of_rows (by
      rw [show (system (numIx .nil) 0 (query 3 request)).1 = 3 by decide +kernel, show rowsOf (system (numIx .nil) 0 (query 3 request)).2 = request by decide +kernel]
      exact fun z hl => Held.sound hs z hl)

end Cleap.Tests.M114Tests

/-- info: 'Cleap.Bridge.M114Keep.how_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.how_some

/-- info: 'Cleap.Bridge.M114Keep.writeAll_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.writeAll_ok

/-- info: 'Cleap.Bridge.M114Keep.walk_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.walk_ok

/-- info: 'Cleap.Bridge.M114Keep.write_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.write_check

/-- info: 'Cleap.Bridge.M114Keep.admit_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.admit_error

/-- info: 'Cleap.Bridge.M114Keep.placed_places' does not depend on any axioms -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.placed_places

/-- info: 'Cleap.Bridge.M114Keep.after_reuse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.after_reuse

/-- info: 'Cleap.Bridge.M114Keep.verdict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.verdict

/-- info: 'Cleap.Bridge.M114Keep.replay_prune' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.replay_prune

/-- info: 'Cleap.Bridge.M114Keep.small_verdict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.small_verdict

/-- info: 'Cleap.Bridge.M114Keep.Held.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.Held.start

/-- info: 'Cleap.Bridge.M114Keep.Held.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.Held.add

/-- info: 'Cleap.Bridge.M114Keep.Held.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.Held.turn

/-- info: 'Cleap.Bridge.M114Keep.Held.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.Held.drop

/-- info: 'Cleap.Bridge.M114Keep.Held.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.Held.sound

/-- info: 'Cleap.Bridge.M114Keep.Held.stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.Held.stops

/-- info: 'Cleap.Bridge.M114Keep.again?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.again?

/-- info: 'Cleap.Bridge.M114Keep.parents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.parents

/-- info: 'Cleap.Bridge.M114Keep.whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.whole

/-- info: 'Cleap.Bridge.M114Keep.small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.small

/-- info: 'Cleap.Bridge.M114Keep.nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.nothing

/-- info: 'Cleap.Bridge.M114Keep.Keeper.excl_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M114Keep.Keeper.excl_term

/-- info: 'Cleap.Tests.M114Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M114Tests.client
