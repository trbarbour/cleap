import Cleap.Bridge.M26Boxes
import Cleap.Bridge.M31Table

/-!
# Cleap.Bridge.M31Tests: a small mixed part, and what the check refuses (step M31)

doc/TASK-LEAN-AFTER-562.md M31; doc/reports/REPORT-M31.md, section 4. `keys` and `lines` are four requests of set E with four kinds of evidence. Every
control changes one thing in them and pins the fault with its place.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint (Sol)
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M31Query
open Cleap.Bridge.M31Partition
open Cleap.Bridge.M31Table

namespace Cleap.Bridge.M31Tests

/-! ## A small part with every kind of evidence -/

def sum172 : Entry := line 172 (.sum [1, 1, 2, 0, 0, 0, 2])
def box583 : Entry := line 583 (.box [[0, 0, 0, 1, 2, 2, 0], [0, 0, 0, 0, 3, 2, 1], [0, 0, 0, 1, 3, 2, 0], [0, 0, 0, 0, 3, 2, 1], [0, 0, 0, 0, 1, 0, 1]] 100)
/-- The derivation that was found by hand in step M26. -/
def hand638 : Entry := line 638 (.rounding ⟨[⟨.sum [(2, .row 0), (1, .row 3), (2, .unknown 1)], ([0, 0, 0, 0, 3], -2)⟩,
  ⟨.div 3 (.line 0), ([0, 0, 0, 0, 1], 0)⟩, ⟨.sum [(1, .row 1), (2, .row 4), (4, .line 1)], ([0, 3, 0, 3, 0], 1)⟩], .line 2⟩)
def point642 : Entry := line 642 (.point [0, 0, 1, 0, 1])

def lines : List Entry := [sum172, box583, hand638, point642]
def keys : List Request := [request 172, request 583, request 638, request 642]

/-- What the check says of a table, from the start of the set. -/
def refusal (rs : List Request) (ts : List Entry) (sd : Nat := seed) : Option Fault := match run sd (begin sd) rs ts with
  | .ok _ => none
  | .error f => some f

theorem refusal_none {rs : List Request} {ts : List Entry} {sd : Nat} (h : refusal rs ts sd = none) : Partition rs (yesOf ts) (noOf ts) := by
  unfold refusal at h
  split at h
  · rename_i hr; exact run_partition (begin_at sd) hr
  · cases h

/-- **The small part is a partition**: one request with a result, three without. -/
theorem small : Partition keys [request 642] [request 172, request 583, request 638] :=
  refusal_none (ts := lines) (sd := seed) (by decide +kernel)

/-- These lines are in the table. -/
theorem small_in_table : lines.all (part1.contains ·) = true := by decide +kernel

/-! ## Several proofs for one request -/

/-- `E:3740` has a sum (step M27) and a box (step M25). The sum is the witness, and the box is kept beside it. Both are checked. -/
theorem overlap : (part3.filter (·.request = request 3740)).map (fun t => (t.witness, t.others)) =
    [(.sum [8, 0, 6, 0, 4, 8, 0], [.box [[10, 0, 9, 0, 0, 4, 2], [10, 0, 8, 0, 0, 6, 3], [7, 0, 6, 0, 0, 4, 2], [7, 0, 6, 0, 0, 4, 2],
      [4, 0, 3, 0, 0, 1, 2]] 100])] := by decide +kernel

/-- How many lines keep a second proof. -/
theorem overlaps : (table.filter (!·.others.isEmpty)).map (·.request.index) = [3740, 4048, 6789, 6841, 9137] := by decide +kernel

/-! ## What is refused -/

/-- **Missing**: at the end, and in the middle, where the next line is about another request. -/
theorem missing : refusal keys [sum172, box583, hand638] = some (.missing (request 642)) ∧
    refusal keys [sum172, hand638, point642] = some (.another (request 583) (request 638)) := by decide +kernel

/-- **Repeated**: a line twice; a line after the last request; and a list of requests that has one twice, with a line for each. -/
theorem repeated : refusal keys [sum172, sum172, box583, hand638, point642] = some (.another (request 583) (request 172)) ∧
    refusal keys (lines ++ [point642]) = some (.extra (request 642)) ∧
    refusal (keys ++ [request 642]) (lines ++ [point642]) = some (.order (request 642)) := by decide +kernel

/-- **Swapped**: two lines; the evidence of two lines; and the requests together with their lines. -/
theorem swapped : refusal keys [box583, sum172, hand638, point642] = some (.another (request 172) (request 583)) ∧
    refusal keys [sum172, { box583 with witness := hand638.witness }, { hand638 with witness := box583.witness }, point642] =
      some (.evidence (request 583) 0) ∧
    refusal [request 583, request 172] [box583, sum172] = some (.order (request 172)) := by decide +kernel

/-- The request at the same place of the set with another seed. -/
def other (r : Request) : Request := { r with seed := 18 }

/-- **Another seed**: in a line; in a line and its request; and everywhere. In the last case all the keys agree, and the evidence fails, since the
system is another one. -/
theorem changed_seed : refusal keys [{ sum172 with request := other sum172.request }, box583, hand638, point642] =
      some (.another (request 172) ⟨18, 172, .any⟩) ∧
    refusal (keys.map other) (lines.map fun t => { t with request := other t.request }) = some (.seed ⟨18, 172, .any⟩) ∧
    refusal (keys.map other) (lines.map fun t => { t with request := other t.request }) 18 = some (.evidence ⟨18, 172, .any⟩ 0) := by
  decide +kernel

/-- The request for the value 1 at `E:642`, and a sum of its rows that excludes it. The last two rows are those of the value. -/
def ask642 : Request := ⟨seed, 642, .value 1⟩
def value642 : Entry := ⟨ask642, .sum [0, 0, 0, 0, 1, 1, 0, 4], []⟩

/-- **A value is another question than any result**: neither key counts for the other, and the sum for the value is refused where any result is
asked for. For its own question it is accepted. -/
theorem value_or_any : refusal [request 642] [value642] = some (.another (request 642) ask642) ∧
    refusal [ask642] [point642] = some (.another ask642 (request 642)) ∧
    refusal [request 642] [{ value642 with request := request 642 }] = some (.evidence (request 642) 0) ∧
    refusal [ask642] [value642] = none := by decide +kernel

/-- **So the two questions have different answers here**: there is a result, and 1 is none. -/
theorem value_and_any : (request 642).Yes ∧ ¬ ask642.Yes :=
  ⟨small.yes _ (.head _), (refusal_none value_or_any.2.2.2).no _ (.head _)⟩

/-- Wrong evidence beside a right witness is found too, and so is a point with one number changed. -/
theorem wrong_evidence : refusal [request 172] [{ sum172 with others := [sum172.witness, .sum [1, 1, 2, 0, 0, 0, 1]] }] =
      some (.evidence (request 172) 2) ∧
    refusal [request 642] [line 642 (.point [0, 0, 1, 0, 2])] = some (.evidence (request 642) 0) ∧
    refusal [request 642] [line 642 (.point [0, 0, 1, 0])] = some (.evidence (request 642) 0) := by decide +kernel

/-! ## The condition of the transport -/

/-- **Without an unknown the rows aren't enough**: the empty system has no result, and its rows for the value 0 hold. So `Fits` asks for one. -/
theorem no_unknown : Sol (rowsOf 0 [] (.value 0)) [] ∧ ¬ Yes (query 0 []) (.value 0) := by
  refine ⟨fun c hc => List.all_eq_true.mp (show (rowsOf 0 [] (.value 0)).all (·.holds []) = true by decide +kernel) c hc, fun h => ?_⟩
  have h : Derives .nil (Cleap.Source.Tm.failed : Cleap.Source.Tm [] .nat) (.ofNat 0) := h
  cases h

/-! ## The same sides as in step M26 -/

/-- The first side has the requests of step M26's list of answers, and its boxes and derivations are on the second. -/
theorem same_as_m26 : (yesOf table).map (·.index) = M26Tests.points.map (·.index) ∧
    (M26Boxes.boxes.map (·.index) ++ M26Boxes.unbounded.map (·.index)).all (fun i => (noOf table).contains (request i)) = true := by
  decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M31Query.yes_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms yes_iff
/--
info: 'Cleap.Bridge.M31Partition.run_append' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms run_append
/--
info: 'Cleap.Bridge.M31Partition.run_partition' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms run_partition
/--
info: 'Cleap.Bridge.M31Partition.Partition.unique' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Partition.unique
/--
info: 'Cleap.Bridge.M31Tests.value_and_any' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms value_and_any

end Cleap.Bridge.M31Tests
