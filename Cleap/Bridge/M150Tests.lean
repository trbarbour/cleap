import Cleap.Bridge.M121Long
import Cleap.Bridge.M150Sparse

/-!
# Cleap.Bridge.M150Tests: sums that leave the zeros out, on the bakery, the exams and malformed evidence (step M150)

doc/TASK-LEAN-AFTER-1147.md M150; doc/reports/REPORT-M150.md. The kernel checks every line here. Lines and positions are counted from 0.
-/

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M121Long
open Cleap.Bridge.M150Sparse

namespace Cleap.Bridge.M150Tests

/-! ## Sums of any two lists -/

/-- Position 2 twice, out of order, with a zero. -/
def odd : Terms := [(2, 3), (0, 0), (2, -1), (1, 4)]

/-- **A position twice counts with both coefficients**, in either list. -/
theorem repeated : expand 4 odd = [0, 4, 2, 0] ∧ expand 4 (addTo 5 odd [(1, 1), (1, 1)]) = [0, 22, 10, 0] ∧ expand 4 (addTo 5 [(3, 1)] odd) = [0, 4, 2, 5] := by decide +kernel

/-- **What cancels leaves no term**, and neither does a zero or a multiplier 0. -/
theorem cancelled : addTo 2 [(0, 3), (5, -1)] [(0, -6), (5, 2)] = [] ∧ addTo 0 [(0, 3)] [(1, 1)] = [(1, 1)] ∧ addTo 1 [] [] = [] ∧ pack 0 [0, 0, 7, 0, -1] = [(2, 7), (4, -1)] ∧ pack 0 [0, 0] = [] := by
  decide +kernel

/-- In order, one step for each term: the terms of both, and those at one position added. -/
theorem merged : addTo 3 [(0, 1), (2, 1), (7, 1)] [(1, 5), (2, 1), (9, 5)] = [(0, 3), (1, 5), (2, 4), (7, 3), (9, 5)] := by decide +kernel

/-! ## The applications -/

/-- Four weeks of demand. -/
def four : List Nat := (List.range 28).map fun i => 37 + i * 17 % 29
def four_time : Nat := (four.map (whole 12)).sum - 1

/-- Line `i` with its constant raised by one. -/
def raised (i : Nat) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with says := (l.says.1, l.says.2 + 1) } }
/-- Line `i` made from itself. -/
def itself (i : Nat) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with how := .sum [(1, .line i)] } }

/-- The four checks, on step M23's evidence and on the same without its zeros. -/
def ways (n : Nat) (gs : List Con) (D : Derivation) : List (Option Refused) := [check n gs D, checkPacked n gs D, checkThin n gs (packed D)]

/-- They agree wherever the lines are as wide as the request. So do the two for the kernel. -/
theorem ways_agree {n : Nat} {gs : List Con} {D : Derivation} (h : ∀ l ∈ D.lines, l.says.1.length = n) :
    ways n gs D = List.replicate 3 (check n gs D) ∧ checkPackedFast n gs D = check n gs D ∧ checkThinFast n gs (packed D) = check n gs D := by
  refine ⟨?_, checkPackedFast_eq, (checkThinFast_eq _).trans (checkThin_eq h)⟩
  unfold ways; rw [checkPacked_eq, checkThin_eq h]; rfl

/-- **The bakery's 29 lines**: accepted by each. An early, a middle and a late wrong line are refused with the same reason, and of two the earlier one is named. -/
theorem bakery : let gs := batches 12 four four_time; let D := baked 12 four four_time
    ways 28 gs D = [none, none, none] ∧
      ∀ E ∈ [raised 0 D, raised 14 D, raised 28 D, itself 0 D, itself 28 D, raised 3 (raised 28 D)], (check 28 gs E).isSome ∧ ways 28 gs E = List.replicate 3 (check 28 gs E) := by decide +kernel

/-- **25 lines for five exams**, the same. -/
theorem five : let gs := exams 4; let D := placed 4
    ways 20 gs D = [none, none, none] ∧
      ∀ E ∈ [raised 0 D, raised 12 D, raised 24 D, itself 0 D, itself 24 D, raised 3 (raised 24 D)], (check 20 gs E).isSome ∧ ways 20 gs E = List.replicate 3 (check 20 gs E) := by decide +kernel

/-- **The soundness is that of step M23's check.** By the version for the kernel. -/
theorem five_none (y : List Nat) : ¬ Sol (exams 4) y := checkThinFast_sound (n := 20) (E := packed (placed 4)) (by decide +kernel)

/-! ## Malformed evidence

`2 ≤ x` and `x + y ≤ 1`, over three unknowns. The one line is their sum, `y + 1 ≤ 0`. -/

def gs : List Con := [⟨0, [-1, 0, 0], 2⟩, ⟨0, [1, 1, 0], -1⟩]
def sum (says : Thin) : ThinDerivation := ⟨[⟨.sum [(1, .row 0), (1, .row 1)], says⟩], .line 0⟩
/-- The reason that a line that says another row gets. -/
def differs : Option Refused := some (.line 0 (.differs ([0, 1, 0], 1)))

/-- **Only the packed row itself is accepted.** The same row with a zero, with a position twice, or with the terms of a position that isn't there is refused, and the reason shows the row that follows. -/
theorem forms : checkThin 3 gs (sum ([(1, 1)], 1)) = none ∧
    ∀ ts ∈ [[(0, 0), (1, 1)], [(1, 1), (2, 0)], [(1, 2), (1, -1)], [(1, 1), (3, 1)], [(1, 1), (3, 0)], [], [(2, 1)], [(1, -1)]], checkThin 3 gs (sum (ts, 1)) = differs := by decide +kernel

/-- Two terms in the wrong order: refused too. -/
theorem order : let E := fun ts => (⟨[⟨.sum [(1, .row 1)], (ts, -1)⟩, ⟨.sum [(1, .row 0), (1, .line 0)], ([(1, 1)], 1)⟩], .line 1⟩ : ThinDerivation)
    checkThin 3 gs (E [(0, 1), (1, 1)]) = none ∧ checkThin 3 gs (E [(1, 1), (0, 1)]) = some (.line 0 (.differs ([1, 1, 0], -1))) := by decide +kernel

/-- The other reasons, each as step M23's check gives it. -/
theorem reasons : let one := fun how => checkThin 3 gs ⟨[⟨how, ([(1, 1)], 1)⟩], .line 0⟩
    one (.sum [(-1, .row 0)]) = some (.line 0 (.negative (-1))) ∧ one (.sum [(1, .row 2)]) = some (.line 0 (.noRow 2)) ∧ one (.sum [(1, .line 0)]) = some (.line 0 (.notEarlier 0)) ∧
      one (.sum [(1, .unknown 3)]) = some (.line 0 (.noUnknown 3)) ∧ one (.div 0 (.row 0)) = some (.line 0 .byZero) ∧ one (.div 2 (.row 1)) = some (.line 0 (.remainder 0 1)) ∧
      checkThin 3 gs ⟨[], .row 0⟩ = some (.last (.leftover 0 (-1))) ∧ checkThin 3 gs ⟨[], .row 1⟩ = some (.last (.holds (-1))) ∧ checkThin 2 gs ⟨[], .row 1⟩ = some (.last (.width 1 3)) := by decide +kernel

/-- **A line of step M23's evidence that isn't as wide as the request** is refused as before. Without its zeros one couldn't see it, so `checkPacked` looks first. -/
theorem width : let D := fun cs => (⟨[⟨.sum [(1, .row 0), (1, .row 1)], (cs, 1)⟩], .line 0⟩ : Derivation)
    checkPacked 3 gs (D [0, 1, 0]) = none ∧ checkPacked 3 gs (D [0, 1]) = differs ∧ checkPacked 3 gs (D [0, 1, 0, 0]) = differs ∧ checkThin 3 gs (packed (D [0, 1])) = none := by decide +kernel

/-- Nothing at all. -/
theorem nothing : checkThin 0 [] ⟨[], .row 0⟩ = some (.last (.noRow 0)) ∧ checkThin 0 [⟨0, [], 1⟩] ⟨[], .row 0⟩ = none := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M150Sparse.coeff_addTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms coeff_addTo
/-- info: 'Cleap.Bridge.M150Sparse.expand_addTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms expand_addTo
/-- info: 'Cleap.Bridge.M150Sparse.addTo_pack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms addTo_pack
/-- info: 'Cleap.Bridge.M150Sparse.checkThin_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkThin_eq
/-- info: 'Cleap.Bridge.M150Sparse.checkThinFast_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkThinFast_sound
/-- info: 'Cleap.Bridge.M150Sparse.checkPackedFast_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkPackedFast_eq
/-- info: 'Cleap.Bridge.M150Tests.five_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms five_none

end Cleap.Bridge.M150Tests
