import Cleap.Bridge.REP68Any
import Cleap.Tests.REP53Six
import Cleap.Tests.REP54Five

/-!
# Cleap.Tests.REP68Six: 1,099 is the least number of orders for six shared fields (step REP68)

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP68.md. It joins step REP53, which has 1,099 orders that
decide every client, with step REP54, which has the bound.

* **`six_least`**: the 1,099 orders are among the 5,296 orders of six fields. They decide every client, and no fewer
  orders do, of whatever kind. This is for any six bits in any nesting.
* `seven_lower`: seven fields need at least 6,396 orders.
* Controls: an order there twice (`repeated`), the first fields in another order and fields asked for twice (`reversed`,
  `doubled`), a field before the result instead of after it (`moved`), and an order left out (`one_less`).
-/

namespace Cleap.Tests.REP68Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins.Any.Chain
open Cleap.Tests.REP53Six (candidate candidate_meets counts Six)
open Cleap.Tests.REP54Five (every_ mem_every all_counts)

attribute [-instance] Fin.instLinearOrderPackage

variable {c : Ty}

/-! ## The least number -/

section Least

theorem candidate_nodup : ∀ k : Fin 7, ∀ w ∈ candidate k, w.Nodup := by decide +kernel

/-- **All orders of the family are orders of the kind considered**: the first fields in the order of the environment,
and after the result other fields, each once. -/
theorem candidate_orders (h : (Leaf.all c).length ≤ 6) : ∀ o ∈ family candidate c, IsOrder o := by
  intro o ho
  obtain ⟨g, hg, ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ho
  have hl : (rest g).length ≤ (Leaf.all c).length := (List.filter_sublist (l := Leaf.all c)).length_le
  refine ⟨hg, ?_, fun l hl => ?_⟩
  · exact List.pairwise_map.mpr ((candidate_nodup ⟨_, Nat.lt_succ_of_le (Nat.le_trans hl h)⟩ w hw).imp fun hne e =>
      hne (get_inj (rest_nodup g) _ _ e))
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact mem_rest.mp (List.get_mem _ _)

theorem candidate_decides (h : (Leaf.all c).length ≤ 6) : Decides (family candidate c) :=
  (decides_iff (candidate_orders h)).mpr (candidate_meets h)

theorem six_total : total low 6 = 1099 ∧ total low 7 = 6396 ∧ total arrangements 6 = 5296 := by decide +kernel

/-- **The least number for six fields**, in one theorem. `F` may be any list of orders: with the first fields in any
order, with fields asked for twice, and with orders that are there twice. -/
theorem six_least (h : (Leaf.all c).length = 6) : (every_ c).length = 5296 ∧
    (∀ o ∈ family candidate c, o ∈ every_ c) ∧ (family candidate c).Nodup ∧ Decides (family candidate c) ∧
    (family candidate c).length = 1099 ∧ ∀ F : List (Order c), Decides F → 1099 ≤ F.length := by
  have le : (Leaf.all c).length ≤ 6 := Nat.le_of_eq h
  have low₆ : total low (Leaf.all c).length = 1099 := h ▸ six_total.1
  have hd := candidate_decides le
  refine ⟨?_, fun o ho => mem_every.mpr (candidate_orders le o ho), ?_, hd, counts h, fun F hF => low₆ ▸ least_any hF⟩
  · rw [all_counts.1, h]; exact six_total.2.2
  · have := least_nodup hd (Nat.le_of_eq ((counts h).trans low₆.symm))
    exact (List.pairwise_map.mp this).imp fun h e => h (congrArg tidy e)

/-- The same for the clients themselves: the 1,099 orders agree exactly if all clients do. -/
theorem six_clients (h : (Leaf.all c).length = 6) {d : Tm [] c} {e e' : Tm [.shared c] .bit} :
    (∀ o ∈ family candidate c, SameOn d e e' (order o.1 o.2)) ↔
      ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  REP53Six.candidate_iff (Nat.le_of_eq h)

/-- **Seven fields need at least 6,396 orders**, of any kind. Whether so few are enough isn't said here. -/
theorem seven_lower (h : (Leaf.all c).length = 7) {F : List (Order c)} (hd : Decides F) : 6396 ≤ F.length := by
  have := least_any hd
  rwa [h, six_total.2.1] at this

/-- The bound for six fields from bounds for the tables, as a later step may use it for seven. -/
theorem six_by_tables (h : (Leaf.all c).length = 6) {F : List (Order c)} (hd : Decides F) : 1099 ≤ F.length := by
  have := least_by (t := low) (fun _ _ hx h => h.length hx) hd
  rwa [h, six_total.1] at this

end Least

/-! ## Controls -/

section Controls

/-- **An order there twice**: a family of 1,099 orders that has one twice, or two that say the same, doesn't decide. -/
theorem repeated (h : (Leaf.all c).length = 6) {F : List (Order c)} (hl : F.length = 1099) (h₂ : ¬ (F.map tidy).Nodup) :
    ¬ Decides F := fun hd =>
  h₂ (least_nodup hd (by rw [hl, h, six_total.1]; exact Nat.le_refl _))

/-- **An order left out.** -/
theorem one_less (h : (Leaf.all c).length = 6) {o : Order c} (ho : o ∈ family candidate c) :
    ¬ Decides ((family candidate c).erase o) := fun hd => by
  have := (six_least h).2.2.2.2.2 _ hd
  have e := REP46Five.erase_length ho
  rw [counts h] at e
  omega

/-- A change of the orders that the tidy orders don't show makes no difference to what a family decides. -/
theorem changed {f : Order c → Order c} (hf : ∀ o, tidy (f o) = tidy o) {F : List (Order c)} :
    Decides (F.map f) ↔ Decides F := by
  rw [decides_tidy, List.map_map, decides_tidy (F := F)]
  exact iff_of_eq (congrArg Decides (List.map_congr_left fun o _ => hf o))

theorem tidy_same {o o' : Order c} (h₁ : ∀ l, l ∈ o'.1 ↔ l ∈ o.1) (h₂ : fresh o'.1 o'.2 = fresh o.1 o.2) :
    tidy o' = tidy o := Prod.ext (List.filter_congr fun l _ => decide_eq_decide.mpr (h₁ l)) h₂

abbrev x₁ : Leaf Six := .fst (.fst .bit)
abbrev x₂ : Leaf Six := .fst (.snd .bit)
abbrev x₃ : Leaf Six := .snd (.fst .bit)

/-- **The first fields in another order.** The order `x₂, x₁, y` isn't one of the 5,296, and says the same as
`x₁, x₂, y`. -/
theorem reversed : ([x₂, x₁], []) ∉ every_ Six ∧ tidy ([x₂, x₁], [x₃]) = ([x₁, x₂], [x₃]) := by decide +kernel

/-- **Fields asked for twice**, before the result and after it. -/
theorem doubled : tidy ([x₂, x₁, x₂], [x₁, x₃, x₃]) = ([x₁, x₂], [x₃]) := by decide +kernel

/-- **A field on the wrong side of the result**: without the order `x₁, y` a family doesn't decide, whatever other
orders with other tidy forms it has. So `y, x₁` can't take its place. -/
theorem moved {F : List (Order Six)} (hF : ([x₁], []) ∉ F.map tidy) : ¬ Decides F := fun hd =>
  hF (need_empty (tidy_orders F) (decides_tidy.mp hd) (g := [x₁]) (by decide +kernel))

theorem moved_example : tidy ([], [x₁]) = (([], [x₁]) : Order Six) ∧
    ¬ Decides ((family candidate Six).map fun o => if o = ([x₁], []) then ([], [x₁]) else o) :=
  ⟨by decide +kernel, moved (by decide +kernel)⟩

end Controls

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.again_put' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms again_put
/-- info: 'Cleap.Trace.Obs.Coins.Any.Chain.tidy_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tidy_iff
/-- info: 'Cleap.Trace.Obs.Coins.Any.Chain.decides_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decides_any
/-- info: 'Cleap.Trace.Obs.Coins.Any.Chain.least_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_any
/-- info: 'Cleap.Trace.Obs.Coins.Any.Chain.least_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_nodup
/-- info: 'Cleap.Trace.Obs.Coins.Any.Chain.least_by' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_by
/-- info: 'Cleap.Tests.REP68Six.six_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_least
/-- info: 'Cleap.Tests.REP68Six.seven_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven_lower
/-- info: 'Cleap.Tests.REP68Six.repeated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms repeated
/-- info: 'Cleap.Tests.REP68Six.moved_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms moved_example

end Cleap.Tests.REP68Six
