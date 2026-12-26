import Cleap.Bridge.M21Client
import Cleap.Bridge.M73Hint

/-!
# Cleap.Bridge.M73Tests: hints that help, hints that mislead, and children that are missing (step M73)

doc/TASK-LEAN-AFTER-726.md M73; doc/reports/REPORT-M73.md. A guard is its coefficients, in the order of the unknowns, and its constant. The unknowns are numbered
from 0, and the first one is the result, so it is never hidden. The systems with coefficients up to 3 come from step M61's requests, where they were looked for.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Reply Stop
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M61Partial hiding explore search solve State End Why Halt Cover Reply Stop
open Cleap.Bridge.M73Hint

namespace Cleap.Bridge.M73Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- The answer without its proofs: for an exclusion the hidden unknown and the classes of the leaves. -/
inductive Said where
  | point (y : List Nat)
  | excluded (hidden : Nat) (leaves : List Class)
  | stopped (whys : List (Nat × Halt))
  deriving DecidableEq, Repr

/-- What is said with this advice for the hidden unknowns, and the number of classes that were looked at. -/
def said (rank : Rank) (order : Order) (n : Nat) (s : Guards) (hidden : List Nat := (List.range n).drop 1) (lim : M61Partial.Limits := {}) : Said × Nat :=
  let (a, w) := solve rank order lim n hidden (rows n s)
  (match a with
    | .point y .. => .point y
    | .excluded c t _ => .excluded c.at_ (t.classes (top n))
    | .stopped whys => .stopped whys, w.classes)

/-- The point that fails, in the class where nothing is fixed, for one hidden unknown. -/
def hinted (n i : Nat) (s : Guards) : Option (List Nat) := match takeOutAny n i (rows n s) with
  | .ok l => (look {} l.magnitude (n - 1) l.needs (top n) ⟨0, 0⟩).1.at?
  | .error _ => none

/-! ## The hint for the hidden unknown -/

/-- **A misleading hint.** The look at the first hidden unknown finds nothing, and the look at the second one a point that fails. So `nearest` starts with the
second. It needs four classes, the looks alone need three, and the order as written two. -/
def lured : Guards := [([-3, -1, 0], 6), ([-1, -3, 2], 1), ([-1, -3, 2], -5), ([1, -3, 0], -3), ([2, 3, -2], -2), ([2, -3, 2], -5)]

theorem lured_hints : hinted 3 1 lured = none ∧ hinted 3 2 lured = some [1, 3] := ⟨by decide +kernel, by decide +kernel⟩

theorem lured_costs : said written upwards 3 lured = (.point [0, 6, 8], 2) ∧ said looked upwards 3 lured = (.point [0, 6, 8], 3) ∧
    said nearest upwards 3 lured = (.point [0, 6, 8], 4) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The hint for the remainder -/

/-- **A hint that helps.** The point `[0, 3]` fails. With `near` and `moved` the first child that is visited has a point, with `upwards` the second. -/
def helped : Guards := [([1, 0, -1], -1), ([3, -2, -2], -5), ([3, -3, 1], 1), ([2, 3, -3], -1), ([2, 3, -3], 5), ([-3, -3, -3], 6)]

theorem helped_costs : hinted 3 1 helped = some [0, 3] ∧ said written upwards 3 helped [1] = (.point [0, 3, 6], 3) ∧
    said written near 3 helped [1] = (.point [2, 6, 9], 2) ∧ said written moved 3 helped [1] = (.point [0, 2, 4], 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The hint is right about itself only.** No hidden number completes it, and another point has one. -/
theorem helped_hint : (∀ l, takeOutAny 3 1 (rows 3 helped) = .ok l → ∀ h : Hint l.magnitude 2 l.needs, ¬ ∃ t, Holds (rows 3 helped) (insertAt 1 t h.y)) ∧
    Holds (rows 3 helped) [2, 6, 9] := ⟨fun _ hl h => no_lift hl h, by decide +kernel⟩

/-- **A misleading hint for the remainder.** The child that is nearest to the point that failed leads nowhere. `near` needs one class more than `upwards`. -/
def astray : Guards := [([1, 0, -2, -2], 4), ([-2, -3, 3, -2], 5), ([-1, -1, -3, 2], 1), ([2, 3, -3, 0], 0)]

theorem astray_costs : hinted 4 2 astray = some [2, 0, 3] ∧ said written upwards 4 astray [2] = (.point [6, 0, 4, 3], 2) ∧
    said written near 4 astray [2] = (.point [2, 1, 3, 4], 3) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The point that step M61 missed -/

/-- System `Q:734` of step M61's requests. -/
def missed : Guards := [([-2, 3, -3, 2], -1), ([-2, 0, 3, -2], -1), ([-3, 3, -3, 2], 3), ([1, 2, -3, -2], -1), ([3, -2, -3, 0], 3)]

/-- **The hint doesn't find it through the last unknown**: the finder gives up on the class that has it. The answer is `open` and no exclusion. The measurement
has the same for the other two orders of the children. -/
theorem missed_alone : hinted 4 3 missed = some [4, 6, 4] ∧ said written near 4 missed [3] = (.stopped [(3, .open)], 15) := ⟨by decide +kernel, by decide +kernel⟩

/-- **The choice of the hidden unknown finds a point**, also where the one that fails comes first: the looks save the visit to it. -/
theorem missed_found : said written upwards 4 missed = (.point [4, 0, 5, 12], 1) ∧ said looked upwards 4 missed [3, 2, 1] = (.point [4, 0, 5, 12], 3) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## Exclusions: every child, in the order of the certificate -/

/-- `a = 2t` and `a = 2b + 1`: even and odd, as in step M61. No derivation excludes both remainders of `a` together. -/
def clash : Guards := [([1, 0, -2], 0), ([-1, 0, 2], 0), ([1, -2, 0], -1), ([-1, 2, 0], 1)]

def backwards : Order := fun d _ _ _ => (List.range d).reverse
def twice : Order := fun _ _ _ _ => [0, 0]
def nowhere : Order := fun d _ _ _ => [d]

/-- **Another order of the visits gives the same tree.** The leaves are in the order `0, 1`. -/
theorem clash_orders : said written upwards 3 clash [2] = (.excluded 2 [[some 0, none], [some 1, none]], 3) ∧
    said written backwards 3 clash [2] = (.excluded 2 [[some 0, none], [some 1, none]], 3) ∧
    said nearest near 3 clash = (.excluded 2 [[some 0, none], [some 1, none]], 4) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A child that is missing.** Advice that names one remainder twice makes two visits, and there is no exclusion. The same for no visit, and for a remainder that isn't one. -/
theorem child_missing : said written twice 3 clash [2] = (.stopped [(2, .open)], 3) ∧ said written (fun _ _ _ _ => []) 3 clash [2] = (.stopped [(2, .open)], 1) ∧
    (said written nowhere 3 clash [2]).1 = .stopped [(2, .open)] := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Such advice can still find a point, and the point is checked. -/
theorem still_found : said written twice 3 helped [1] = (.point [0, 3, 6], 3) := by decide +kernel

/-- Trees for the two children, on their own: together they make a branching, and one of them alone doesn't. -/
def needs : List Need := [.row ([1, -2], -1), .row ([-1, 2], 1), .row ([-1, 0], 0), .parity ([1, 0], 0) ([-1, 0], 0)]

def evenKid : Good 2 2 needs [some 0, none] := ⟨.leaf ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0, 0], 1)⟩], .line 0⟩, by decide +kernel⟩
def oddKid : Good 2 2 needs [some 1, none] := ⟨.leaf ⟨[⟨.sum [(1, .row 3)], ([0, 0], 2)⟩], .line 0⟩, by decide +kernel⟩

theorem joined : ((join 0 [⟨1, oddKid⟩, ⟨0, evenKid⟩] : Option (Good 2 2 needs [none, none])).map (·.1)) = some (.branch 0 (.cons 0 evenKid.1 (.cons 1 oddKid.1 .nil))) ∧
    ((join 0 [⟨1, oddKid⟩] : Option (Good 2 2 needs [none, none])).map (·.1)) = none ∧
    ((join 0 [⟨1, oddKid⟩, ⟨1, oddKid⟩] : Option (Good 2 2 needs [none, none])).map (·.1)) = none := ⟨by rfl, by rfl, by rfl⟩

/-! ## The original term -/

/-- **The term of `clash` has no value**, from the answer with misleading advice. -/
theorem clash_excl : Excl .nil (query 3 clash) := solve_excl (r := (solve nearest backwards {} 3 [1, 2] (rows 3 clash)).1) (by decide +kernel)

/-- The term of `missed` has a value. -/
theorem missed_result : ∃ v, Total v ∧ Derives .nil (query 4 missed) v :=
  solve_result (by decide +kernel) (r := (solve nearest near {} 4 [1, 2, 3] (rows 4 missed)).1) (by decide +kernel)

/-! ## Limits -/

/-- **One limit for all, looks included.** The answer names the unknown at which it ended, and it is no exclusion. -/
theorem cut : said written upwards 3 clash [2] { classes := 2 } = (.stopped [(2, .classes)], 2) ∧ said looked upwards 3 lured [1, 2] { classes := 2 } =
    (.stopped [(1, .classes)], 2) ∧ said looked upwards 3 lured [1, 2] { work := 1 } = (.stopped [(1, .work)], 1) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A number that names no unknown is passed over. With none left nothing is said. -/
theorem no_such : said written upwards 3 clash [5, 2] = (.excluded 2 [[some 0, none], [some 1, none]], 3) ∧ said written upwards 3 lured [7] = (.stopped [], 0) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M73Hint.no_lift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M73Hint.no_lift
/--
info: 'Cleap.Bridge.M73Hint.Answer.unsolvable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M73Hint.Answer.unsolvable
/--
info: 'Cleap.Bridge.M73Hint.Answer.solvable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M73Hint.Answer.solvable
/--
info: 'Cleap.Bridge.M73Hint.no_quarrel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M73Hint.no_quarrel
/--
info: 'Cleap.Bridge.M73Hint.excluded_once' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M73Hint.excluded_once
/--
info: 'Cleap.Bridge.M73Hint.solve_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M73Hint.solve_excl
/--
info: 'Cleap.Bridge.M73Hint.solve_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M73Hint.solve_result
/--
info: 'Cleap.Bridge.M73Hint.solve' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M73Hint.solve
/--
info: 'Cleap.Bridge.M73Tests.clash_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms clash_excl
/--
info: 'Cleap.Bridge.M73Tests.missed_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms missed_result
/--
info: 'Cleap.Bridge.M73Tests.helped_hint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms helped_hint
/--
info: 'Cleap.Bridge.M73Tests.clash_orders' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms clash_orders

end Cleap.Bridge.M73Tests
