import Cleap.Bridge.M108Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M15Client
import Cleap.Bridge.M158Value
import Cleap.Bridge.M50Numbers

/-!
# Cleap.Bridge.M158Tests: evidence for one value with equal, unused and reordered guards, and what lies on its side (step M158)

doc/TASK-LEAN-AFTER-1201.md M158; doc/reports/REPORT-M158.md. The queries are those of steps M13, M15 and M108. The kernel computes every answer here. Guards and rows are counted from 0.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.M108Support (Support)
open Cleap.Bridge.M122Source (drop places)
open Cleap.Bridge.M13Client Cleap.Bridge.M15Client Cleap.Bridge.M108Client
open Cleap.Bridge.M15Sum (valueSumOk)
open Cleap.Bridge.M158Value

namespace Cleap.Bridge.M158Tests

local notation "pinned!" => pinned.negQuery.body
local notation "ρp" => Inp.env pinned.input
local notation "even!" => even.negQuery.body
local notation "ρe" => Inp.env even.input

/-! ## The query of step M15

`pinned` has the guards `u + v + a ≤ w` and `w + a ≤ u + v + 1`, and the result `a`. So `2a ≤ 1`, and only 0 is a result. -/

/-- **Asked for 1, the evidence excludes all from 1 on.** Both guards are needed, and the row "at least 1" twice. -/
theorem one : explain ρp pinned! (.ofNat 1) [1, 1, 0, 2] = .ok ⟨⟨[0, 1], true⟩, [1, 1, 0, 2], .from⟩ := rfl

theorem from_one {v : Val .nat} {m : Nat} (hv : Total v) (hm : v.num? = some m) (h : 1 ≤ m) : ¬ Derives ρp pinned! v :=
  (explain_ok one).2.2.1 hv rfl hm h

/-- **The feasible neighbour** 0: the same list is refused, since the sum says `-1 ≤ 0`, and so is every other. -/
theorem zero : explain ρp pinned! (.ofNat 0) [1, 1, 0, 2] = .error (.holds (-1)) ∧ ∀ ls, valueSumOk ρp pinned! (.ofNat 0) ls = false :=
  ⟨rfl, fun ls => M15Sum.valueSumOk_of_derives (.ofNat 0) (M50Numbers.valueResult (us := [0, 0, 0, 0]) (M50Numbers.reads_read ρp) rfl) ls⟩

/-! ## Equations, equal guards and other orders

The query of step M108 has `w + u = 12`, `w = 2u` and `u ≤ 9`, so only 8 is a result. The rows are two, two, one, and two of the value. -/

/-- **One row of an equation is enough**: `w ≤ 12`. The zero of its other row comes along, so the list for guard 0 alone has four places. -/
theorem thirteen : explain ρe even! (.ofNat 13) [1, 0, 0, 0, 0, 0, 1] = .ok ⟨⟨[0], true⟩, [1, 0, 0, 1], .from⟩ := rfl

/-- Both equations, from below and from above the result. **The scope turns round with the row of the value.** -/
theorem around : explain ρe even! (.ofNat 7) [0, 2, 0, 1, 0, 3, 0] = .ok ⟨⟨[0, 1], true⟩, [0, 2, 0, 1, 3, 0], .upTo⟩ ∧ explain ρe even! (.ofNat 9) [2, 0, 1, 0, 0, 0, 3] = .ok ⟨⟨[0, 1], true⟩, [2, 0, 1, 0, 0, 3], .from⟩ :=
  ⟨rfl, rfl⟩

/-- `w = u + 2` and `u ≤ 3`, with `u` the inner one and `w` as the result. -/
def two : Tm [.nat, .nat] .bit := .atom .eq [(1, .there .here), (-1, .here)] (-2)
def cap : Tm [.nat, .nat] .bit := .atom .le [(1, .here)] (-3)
/-- `5 ≤ u`. -/
def high : Tm [.nat, .nat] .bit := .atom .le [(-1, .here)] 5
def ordered (gs : List (Tm [.nat, .nat] .bit)) : Tm [] .nat := .let_ (a := .nat) .free (.let_ (a := .nat) .free (gs.foldr .guard (.var (.there .here))))

/-- **The guard with the multiplier is shown, not its equal.** The guards are 0 and 3 the cap, 1 and 2 the equation. For the row numbers each equation counts twice. -/
theorem repeated : explain .nil (ordered [cap, two, two, cap]) (.ofNat 6) [1, 1, 0, 0, 0, 0, 0, 1] = .ok ⟨⟨[0, 1], true⟩, [1, 1, 0, 0, 1], .from⟩ ∧
    explain .nil (ordered [cap, two, two, cap]) (.ofNat 6) [0, 0, 0, 1, 0, 1, 0, 1] = .ok ⟨⟨[2, 3], true⟩, [1, 0, 1, 0, 1], .from⟩ ∧
    explain .nil (ordered [cap, two, two, cap]) (.ofNat 6) [1, 1, 0, 1, 0, 1, 0, 2] = .ok ⟨⟨[0, 1, 2, 3], true⟩, [1, 1, 0, 1, 0, 1, 0, 2], .from⟩ := ⟨rfl, rfl, rfl⟩

/-- **The numbers follow the order in the term**, and each multiplier stays with its row. -/
theorem reordered : explain .nil (ordered [two, high, cap]) (.ofNat 6) [1, 0, 0, 1, 0, 1] = .ok ⟨⟨[0, 2], true⟩, [1, 0, 1, 0, 1], .from⟩ ∧
    explain .nil (ordered [high, cap, two]) (.ofNat 6) [0, 1, 1, 0, 0, 1] = .ok ⟨⟨[1, 2], true⟩, [1, 1, 0, 0, 1], .from⟩ ∧
    explain .nil (ordered [high, cap, two]) (.ofNat 6) [1, 0, 0, 1, 0, 1] = .error (.leftover 1 (-2)) := ⟨rfl, rfl, rfl⟩

/-- **What it means for the last order**: with guards 1 and 2 alone, or any others beside them, nothing from 6 on is a result. -/
theorem enough : Scope.from.Means .nil (ordered [cap, two]) (.ofNat 6) ∧ ∀ w, Scope.from.Means .nil (M108Support.others ⟨[1, 2], true⟩ w (ordered [high, cap, two])) (.ofNat 6) :=
  let h := explain_ok reordered.2.1
  ⟨h.2.1, h.2.2.2.1⟩

/-! ## Zero, one and both rows of the value -/

/-- **Both rows undo each other**, and what is left is one row, or none. The same holds for the rows of a guard's equation. -/
theorem both : explain .nil (ordered [cap, two]) (.ofNat 6) [1, 1, 0, 4, 5] = .ok ⟨⟨[0, 1], true⟩, [1, 1, 0, 0, 1], .from⟩ ∧
    explain .nil (ordered [cap, two]) (.ofNat 6) [1, 3, 2, 0, 1] = .ok ⟨⟨[0, 1], true⟩, [1, 1, 0, 0, 1], .from⟩ := ⟨rfl, rfl⟩

/-- **No row of the value**: the caps `u ≤ 3` and `5 ≤ u` contradict each other, so there is no result at all. With both rows alike it is the same, and an equation whose rows are alike isn't shown. -/
theorem none : explain .nil (ordered [high, two, cap]) (.ofNat 6) [1, 0, 0, 1, 0, 0] = .ok ⟨⟨[0, 2], false⟩, [1, 1], .every⟩ ∧
    explain .nil (ordered [high, two, cap]) (.ofNat 6) [1, 3, 3, 1, 2, 2] = .ok ⟨⟨[0, 2], false⟩, [1, 1], .every⟩ := ⟨rfl, rfl⟩

theorem no_result : Excl .nil (ordered [high, two, cap]) := (explain_ok none.1).2.2.1

/-- **More than is needed**: the same query, with evidence that does use the value. It is right, and says less. -/
theorem less : (explain .nil (ordered [high, two, cap]) (.ofNat 6) [0, 1, 0, 1, 0, 1]).toOption.map (·.scope) = some .from := rfl

/-- **The value can't be left out here**: with `w = u + 2` and `u ≤ 3` there are results, so every accepted list shows it. -/
theorem needed {n : Nat} {ls : List Int} (h : valueSumOk .nil (ordered [cap, two]) (.ofNat n) ls = true) : (shown .nil (ordered [cap, two]) (.ofNat n) ls).value = true :=
  value_needed h (.ofNat 5) (M50Numbers.valueResult (us := [5, 3]) (M50Numbers.reads_read .nil) rfl)

/-! ## A wrong value, and lists that are refused -/

/-- The list for 6 at other values: refused at 5, which is a result, and **accepted at 7**, as its scope says. -/
theorem other_values : explain .nil (ordered [cap, two]) (.ofNat 5) [1, 1, 0, 0, 1] = .error (.holds 0) ∧ (explain .nil (ordered [cap, two]) (.ofNat 7) [1, 1, 0, 0, 1]).isOk = true := ⟨rfl, rfl⟩

/-- A wrong length, a negative multiplier, a guard that is missing in the list or in the term, nothing at all, and a result that is a sum of two unknowns. -/
theorem refused : explain .nil (ordered [cap, two]) (.ofNat 6) [1, 1, 1] = .error (.length 5 3) ∧ explain .nil (ordered [cap, two]) (.ofNat 6) [1, 1, 0, -1, 0] = .error (.negative 3 (-1)) ∧
    explain .nil (ordered [cap, two]) (.ofNat 6) [0, 1, 0, 0, 1] = .error (.leftover 0 (-1)) ∧ explain .nil (ordered [two]) (.ofNat 6) [1, 0, 0, 1] = .error (.leftover 0 (-1)) ∧
    explain .nil (ordered [cap, two]) (.ofNat 6) [0, 0, 0, 0, 0] = .error (.holds 0) ∧ explain (Inp.env pinnedSum.input) pinnedSum.negQuery.body (.ofNat 1) [1, 1, 0, 2] = .error .unread :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Under a split -/

/-- `w = 2a + 2b`, with `b` the inner one and `w` as the result. So 0 and 2 are results, and 1 isn't. -/
def pairs : Tm [] .nat := .let_ (a := .nat) .free (.let_ (a := .nat) .free (.let_ (a := .nat) .free (.guard (.atom .eq [(1, .there (.there .here)), (-2, .there .here), (-2, .here)] 0) (.var (.there (.there .here))))))

/-- **A tree excludes 1**: `a` or `b` is at least 1, and in each case `2a + 2b ≤ 1` is false (step M13). -/
def tree : List M13Sum.Node := [.step (.split 0 false), .sum .start [0, 1, 1, 0], .sum .start [0, 1, 1, 0]]

theorem split : M13Sum.refutesSum (LeastPoint.valueSystem .nil pairs (.ofNat 1)).1 (LeastPoint.valueSystem .nil pairs (.ofNat 1)).2 tree = true := rfl

/-- **The sum of a case is refused here**, since it uses what the case assumes. No guard stands for that. -/
theorem case_refused : explain .nil pairs (.ofNat 1) [0, 1, 1, 0] = .error (.holds (-1)) := rfl

/-- **And there can be no other list**, because 1 is between two results. -/
theorem no_list (ls : List Int) : valueSumOk .nil pairs (.ofNat 1) ls = false :=
  between_none (v₁ := .ofNat 0) (v₂ := .ofNat 2) rfl rfl rfl (by decide) (by decide) (.ofNat 0) (.ofNat 2) (M50Numbers.valueResult (us := [0, 0, 0]) (M50Numbers.reads_read .nil) rfl)
    (M50Numbers.valueResult (us := [2, 1, 0]) (M50Numbers.reads_read .nil) rfl) ls

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M158Value.explain_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms explain_ok
/-- info: 'Cleap.Bridge.M158Value.between_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms between_none
/-- info: 'Cleap.Bridge.M158Value.value_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms value_needed
/-- info: 'Cleap.Bridge.M158Value.places_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms places_shown
/-- info: 'Cleap.Bridge.M158Value.rest_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rest_row
/-- info: 'Cleap.Bridge.M158Tests.no_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_list
/-- info: 'Cleap.Bridge.M158Tests.from_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms from_one

end Cleap.Bridge.M158Tests
