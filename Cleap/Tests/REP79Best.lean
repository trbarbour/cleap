import Cleap.Bridge.REP79Local
import Cleap.Tests.REP63Best

/-!
# Cleap.Tests.REP79Best: 1,999 tails for seven shared fields (step REP79)

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP79.md. In the 2,001 tails of step REP63 one new tail,
`7362541`, does the work of three: `3762541`, `7362514` and `7365241`. `scripts/rep79/local.rs` found the exchange. Nothing
relies on that program.

* **`passes`**: the list afterwards passes REP53's check. Only the 21 demands of the three tails are checked, the rest is
  step REP63's.
* **`best_iff`**, **`best_count`**: so 6,438 orders decide every client, for up to seven bits in any nesting. Whether fewer
  do is open.
* Controls. `corrupted`: one frozen tail less, and the exchange fails, as does the list. `repeated`: a new tail with a field
  twice is refused, also if it does no harm. `lost`: without the new tail the list fails.
* `swap_same`, `swap_differs`: the orders, computed, for two pairs of programs with seven fields.
-/

namespace Cleap.Tests.REP79Best

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Tests.REP63Seven
open Cleap.Tests.REP63Best (unserved Seven env one both f₁ f₂ f₃)

attribute [-instance] Fin.instLinearOrderPackage

/-- The three tails that go: `3762541`, `7362514` and `7365241`. -/
def old : List (List (Fin 7)) := [[2, 6, 5, 1, 4, 3, 0], [6, 2, 5, 1, 4, 0, 3], [6, 2, 5, 4, 1, 3, 0]]

/-- The one that comes: `7362541`. -/
def new : List (List (Fin 7)) := [[6, 2, 5, 1, 4, 3, 0]]

/-- The 1,999 tails. -/
def tails : List (List (Fin 7)) := exchanged REP63Best.tails old new

theorem length : tails.length = 1999 := by decide +kernel

/-- **The certificate**: 21 demands. -/
theorem local_exchange : exchange REP63Best.tails old new (digits 7) = true := by decide +kernel

theorem two : ∀ m ∈ digits 7, ∃ x ∈ digits 7, m ≠ x := by decide +kernel

theorem passes : quick tails (digits 7) = true := exchange_quick local_exchange REP63Best.passes two

section Clients

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- **These orders decide every client** that shares the result of a piece, for up to seven bits in any nesting. -/
theorem best_iff (hc : (Leaf.all c).length ≤ 7) : (∀ o ∈ family (withSeven tails) c, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  client_iff passes hc

/-- **6,438 orders** for seven fields, in every nesting. -/
theorem best_count (hc : (Leaf.all c).length = 7) : (family (withSeven tails) c).length = 6438 := by
  rw [count hc, length]

/-- The same, computed for given programs. -/
def decides (d : Tm [] c) (e e' : Tm [.shared c] .bit) : Bool :=
  (family (withSeven tails) c).all fun o => sameWhole d e e' o.1 o.2

theorem decides_iff (hc : (Leaf.all c).length ≤ 7) : decides d e e' = true ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  (List.all_eq_true.trans (forall_congr' fun _ => imp_congr Iff.rfl sameWhole_iff)).trans (best_iff hc)

end Clients

/-! ## Controls -/

/-- A demand that nothing serves: the check of step REP53 fails as well. -/
theorem quick_false {ws : List (List (Fin 7))} {t : List (Fin 7)} (m : Fin 7) (hn : t.Nodup) (hl : t.length < 7)
    (h : ∀ w ∈ ws, without m w ≠ without m t) : quick ws (digits 7) = false :=
  Bool.eq_false_iff.mpr fun H => unserved m (mem_targets hn hl) h (quick_passes H fun _ ht => (List.mem_filter.mp ht).1)

/-- The tails of step REP63 without the frozen tail `3762154`. -/
def damaged : List (List (Fin 7)) := REP63Best.tails.filter (· != [2, 6, 5, 1, 0, 4, 3])

/-- **A corrupted boundary**: without the field `1` the tail `3762541` is `376254`, and so is only `3762154` among the others.
If that one is missing, the same exchange is refused, and rightly: the list fails. -/
theorem corrupted : [2, 6, 5, 1, 0, 4, 3] ∈ REP63Best.tails ∧ exchange damaged old new (digits 7) = false ∧
    quick (exchanged damaged old new) (digits 7) = false :=
  ⟨by decide +kernel, by decide +kernel,
    quick_false (t := [2, 6, 5, 1, 4, 3]) 0 (by decide) (by decide) (by decide +kernel)⟩

/-- **A repeated letter**: `7362547` in the place of the new tail is refused. And so is a tail `11` beside it, although the
list still passes. -/
theorem repeated : exchange REP63Best.tails old [[6, 2, 5, 1, 4, 3, 6]] (digits 7) = false ∧
    exchange REP63Best.tails old ([0, 0] :: new) (digits 7) = false ∧
    quick (exchanged REP63Best.tails old ([0, 0] :: new)) (digits 7) = true :=
  ⟨by decide +kernel, by decide +kernel, Served.quick (by decide +kernel) REP63Best.passes (by decide +kernel) two⟩

/-- **Without the new tail** the list fails: `762541` is served no more. -/
theorem lost : exchange REP63Best.tails old [] (digits 7) = false ∧
    quick (exchanged REP63Best.tails old []) (digits 7) = false :=
  ⟨by decide +kernel, quick_false (t := [6, 5, 1, 4, 3, 0]) 2 (by decide) (by decide) (by decide +kernel)⟩

/-! ## Seven fields, computed -/

/-- **Two fields with one coin, in either order**: no client sees a difference. All 6,438 orders are computed. -/
theorem swap_same : ∀ {b : Ty} (t : Tm [.shared .bit, .shared Seven] b),
    Agree (.letS one (.letS (both f₁ f₂) t)) (.letS one (.letS (both f₂ f₁) t)) :=
  (decides_iff (Nat.le_of_ble_eq_true rfl)).mp (by decide +kernel)

/-- With two coins some client does. -/
theorem swap_differs : ¬ ∀ {b : Ty} (t : Tm [.shared .bit, .shared Seven] b),
    Agree (.letS env (.letS (both f₂ f₃) t)) (.letS env (.letS (both f₃ f₂) t)) := fun h =>
  absurd ((decides_iff (Nat.le_of_ble_eq_true rfl)).mpr h) (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP79Best.best_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms best_iff
/-- info: 'Cleap.Tests.REP79Best.best_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms best_count
/-- info: 'Cleap.Tests.REP79Best.corrupted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms corrupted
/-- info: 'Cleap.Tests.REP79Best.repeated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms repeated
/-- info: 'Cleap.Trace.Obs.FieldsEnv.served_of_quick' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms served_of_quick

end Cleap.Tests.REP79Best
