import Cleap.Bridge.REP54Need
import Cleap.Tests.REP38Four
import Cleap.Tests.REP46Five

/-!
# Cleap.Tests.REP54Five: 226 is the least number of orders for five shared fields (step REP54)

doc/TASK-LEAN-AFTER-754.md; results in doc/reports/REPORT-REP54.md. An order asks for some fields, the result, and any
of the other fields, all of them if it likes. There are 872 orders for five fields (`all_counts`).

* **`five_least`**: of all these, 226 decide every client, and no fewer do.
* `least_numbers`: the least numbers are 18, 57 and 226 for three, four and five fields.
* `six_lower`: six fields need at least 1,099. Whether so few are enough isn't shown here.
* `Client`: an importing client, which uses only what the theorem says. It finds that a family doesn't decide, and gets
  two programs that show it.
* `Groups`: the forced groups of the brief, computed for all 872 orders apart from the proof (`two_of_five`,
  `three_of_five`), the two special cases (`empty_group`, `last_group`), and broken controls (`early_extra`,
  `no_look`).
-/

namespace Cleap.Tests.REP54Five

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins Cleap.Trace.Obs.Coins.Any
open Cleap.Trace.Obs.Coins.Any.Chain
open Cleap.Tests.REP46Five (candidate candidate_meets counts erase_length Five)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## All orders -/

section All

variable {c : Ty}

/-- Every order, once. -/
def every_ (c : Ty) : List (Order c) :=
  (parts (Leaf.all c)).flatMap fun g => (seqs (rest g) (rest g).length).map (g, ·)

theorem mem_every {o : Order c} : o ∈ every_ c ↔ IsOrder o := by
  constructor
  · intro h
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact ⟨hg, nodup_of_mem_seqs ht, fun l hl => mem_rest.mp (of_mem_seqs ht l hl)⟩
  · intro h
    have hr : ∀ l ∈ o.2, l ∈ rest o.1 := fun l hl => mem_rest.mpr (h.apart l hl)
    exact List.mem_flatMap.mpr ⟨o.1, h.before, List.mem_map.mpr
      ⟨o.2, mem_seqs_of h.nodup hr (length_le_of_nodup h.nodup hr), rfl⟩⟩

/-- **How many orders there are**, in every nesting: 5, 16 and 65 tails and so on, over the parts of the fields. -/
theorem all_counts : (every_ c).length = total arrangements (Leaf.all c).length ∧
    (List.range 7).map (total arrangements) = [1, 3, 10, 38, 168, 872, 5296] := by
  refine ⟨?_, by decide +kernel⟩
  rw [← sum_parts arrangements, every_, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  rw [List.length_map]
  exact seqs_length ((nodup_all c).sublist List.filter_sublist) (Nat.le_refl _)

end All

/-! ## The least numbers -/

section Least

variable {c : Ty}

/-- This is what steps REP38 and REP45 mean by deciding. -/
theorem same_meaning {F : List (Order c)} : Decides F ↔ REP38Four.Decides F := Iff.rfl

/-- The family of step REP46 has only orders of the kind considered. -/
theorem candidate_orders (h : (Leaf.all c).length ≤ 5) : ∀ o ∈ family candidate c, IsOrder o := by
  have key : ∀ k : Fin 6, ∀ w ∈ candidate k, w.Nodup := by decide +kernel
  intro o ho
  obtain ⟨g, hg, ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ho
  have hl : (rest g).length ≤ (Leaf.all c).length := (List.filter_sublist (l := Leaf.all c)).length_le
  have nd : (rest g).Nodup := (nodup_all c).sublist List.filter_sublist
  refine ⟨hg, ?_, fun l hl => ?_⟩
  · refine List.pairwise_map.mpr ((key ⟨_, Nat.lt_succ_of_le (Nat.le_trans hl h)⟩ w hw).imp fun hne e => hne ?_)
    exact Fin.ext (nd.getElem_inj.mp e)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact mem_rest.mp (List.get_mem _ _)

theorem candidate_decides (h : (Leaf.all c).length ≤ 5) : Decides (family candidate c) :=
  (decides_iff (candidate_orders h)).mpr (candidate_meets h)

/-- **The least numbers**, for up to five fields in any nesting: the family of step REP46 is as small as any. -/
theorem smallest (h : (Leaf.all c).length ≤ 5) {F : List (Order c)} (hF : ∀ o ∈ F, IsOrder o) (hd : Decides F) :
    (family candidate c).length ≤ F.length :=
  REP46Five.candidate_least h ((decides_iff hF).mp hd)

/-- **226 is the least number for five fields**, of all 872 orders. -/
theorem five_least (h : (Leaf.all c).length = 5) : (every_ c).length = 872 ∧
    (∀ o ∈ family candidate c, o ∈ every_ c) ∧ Decides (family candidate c) ∧ (family candidate c).length = 226 ∧
    ∀ F : List (Order c), (∀ o ∈ F, o ∈ every_ c) → Decides F → 226 ≤ F.length := by
  have le : (Leaf.all c).length ≤ 5 := Nat.le_of_eq h
  refine ⟨?_, fun o ho => mem_every.mpr (candidate_orders le o ho), candidate_decides le, counts.2.2 h,
    fun F hF hd => ?_⟩
  · rw [all_counts.1, h]; decide +kernel
  · exact counts.2.2 h ▸ smallest le (fun o ho => mem_every.mp (hF o ho)) hd

/-- **Three and four fields**: 18 is step REP43's number. For 57 step REP46 left the question open. -/
theorem least_numbers {F : List (Order c)} (hF : ∀ o ∈ F, IsOrder o) (hd : Decides F) :
    ((Leaf.all c).length = 3 → 18 ≤ F.length) ∧ ((Leaf.all c).length = 4 → 57 ≤ F.length) :=
  ⟨fun h => counts.1 h ▸ smallest (h ▸ by decide) hF hd, fun h => counts.2.1 h ▸ smallest (h ▸ by decide) hF hd⟩

/-- **Six fields need at least 1,099 orders.** -/
theorem six_lower (h : (Leaf.all c).length = 6) {F : List (Order c)} (hF : ∀ o ∈ F, IsOrder o) (hd : Decides F) :
    1099 ≤ F.length := by
  have := Chain.least hF hd
  rwa [h, show total low 6 = 1099 by decide +kernel] at this

/-- **No order of the family can go.** -/
theorem one_less (h : (Leaf.all c).length ≤ 5) {o : Order c} (ho : o ∈ family candidate c) :
    ¬ Decides ((family candidate c).erase o) := fun hd => by
  have := smallest h (fun o ho => candidate_orders h o (List.mem_of_mem_erase ho)) hd
  rw [← erase_length ho] at this
  exact Nat.lt_irrefl _ this

end Least

/-! ## An importing client -/

section Client

/-- For a family that lacks a condition there are two programs that agree in all of its orders, and a client that tells
them apart. The proof doesn't say which. -/
theorem fails {F : List (Order Five)} (hF : ∀ o ∈ F, IsOrder o) (h : ¬ Meets F) : ¬ Decides F :=
  fun hd => h ((decides_iff hF).mp hd)

/-- The condition is computed. -/
def meets (F : List (Order Five)) : Bool :=
  (parts (Leaf.all Five)).all fun g => passes (tailsAt F g) (afters g) (rest g)

theorem meets_iff {F : List (Order Five)} : meets F = true ↔ Meets F :=
  List.all_eq_true.trans (forall_congr' fun _ => imp_congr Iff.rfl passes_iff)

/-- A question about all clients and all programs, answered by a computation. -/
theorem computed {F : List (Order Five)} (hF : ∀ o ∈ F, IsOrder o) : Decides F ↔ meets F = true :=
  (decides_iff hF).trans meets_iff.symm

/-- The orders with at most two fields after the result. -/
def short : List (Order Five) := (every_ Five).filter fun o => decide (o.2.length ≤ 2)

/-- **Two fields after the result are not enough**, however many such orders there are. -/
theorem short_fails : short.length = 272 ∧ ¬ Decides short := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have := (computed fun o ho => mem_every.mp (List.mem_filter.mp ho).1).mp h
  exact absurd this (by decide +kernel)

end Client

/-! ## The forced groups, computed -/

section Groups

/-- All orders over `n` labels. -/
def labels (n : Nat) : List (List (Fin n) × List (Fin n)) :=
  (parts (List.finRange n)).flatMap fun g =>
    let r := (List.finRange n).filter fun l => !decide (l ∈ g)
    (seqs r r.length).map (g, ·)

/-- The orders in which two pieces differ. -/
def differ {n N : Nat} (F : Fin n → Field N) (p : Piece (Fin n) × Piece (Fin n)) : List (List (Fin n) × List (Fin n)) :=
  (labels n).filter fun o => !decide (obs F p.1 o.1 o.2 = obs F p.2 o.1 o.2)

/-- The same computed with less memory, for the pieces of `swap` (`swap_iff` of step REP45). -/
def differBy {n N : Nat} (F : Fin n → Field N) (κ : Fin N) : List (List (Fin n) × List (Fin n)) :=
  (labels n).filter fun o => !blind F κ o.2 (reads F o.1 St.none)

theorem differBy_eq {n N : Nat} {F : Fin n → Field N} {i : Fin n} {κ : Fin N} (h : F i = .wait κ) :
    differ F (swap i) = differBy F κ :=
  List.filter_congr fun o _ => by
    refine congrArg (!·) (Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_iff]
    exact swap_iff h o.1 o.2

/-- **The result and then `0`, `1`, alone or with `2` anywhere**, and two extra fields, `3` and `4`: the group is these
four of all 872 orders. An extra field makes all choices, so the group has no order with one. -/
theorem two_of_five : (labels 5).length = 872 ∧ differ (fields [] [0, 1] 2) (swap (2 : Fin 5)) =
    [([], [0, 1]), ([], [0, 1, 2]), ([], [0, 2, 1]), ([], [2, 0, 1])] :=
  ⟨by decide +kernel, (differBy_eq (fields_m List.not_mem_nil)).trans (by decide +kernel)⟩

/-- **The result and then `0`, `1`, `2`, alone or with `3` anywhere**, and one extra field. -/
theorem three_of_five : differ (fields [] [0, 1, 2] 3) (swap (3 : Fin 5)) =
    [([], [0, 1, 2]), ([], [0, 1, 2, 3]), ([], [0, 1, 3, 2]), ([], [0, 3, 1, 2]), ([], [3, 0, 1, 2])] :=
  (differBy_eq (fields_m List.not_mem_nil)).trans (by decide +kernel)

/-- **No extra field**: the longest tail asks for every field, here of four. -/
theorem three_of_four : differ (fields [] [0, 1, 2] 3) (swap (3 : Fin 4)) =
    [([], [0, 1, 2]), ([], [0, 1, 2, 3]), ([], [0, 1, 3, 2]), ([], [0, 3, 1, 2]), ([], [3, 0, 1, 2])] :=
  (differBy_eq (fields_m List.not_mem_nil)).trans (by decide +kernel)

/-- **One field** and three extra ones. -/
theorem one_of_five : differ (fields [] [0] 1) (swap (1 : Fin 5)) = [([], [0]), ([], [0, 1]), ([], [1, 0])] :=
  (differBy_eq (fields_m List.not_mem_nil)).trans (by decide +kernel)

/-- The same behind the field `0`. Fields before the result are hidden in the pieces, which makes trees large, so
this and the next two are for three labels. -/
theorem behind_one : differ (fields [0] [1] 2) (pieces [0] (2 : Fin 3)) =
    [([0], [1]), ([0], [1, 2]), ([0], [2, 1])] := by decide +kernel

/-- **Nothing after the result**, here behind `0`. -/
theorem empty_group : differ (behind [0] (.wait (coin 0))) (hidden [0] (.ask (1 : Fin 3) (.out false), .out false)) =
    [([0], [])] := by decide +kernel

/-- **The last field**: its value must be seen, and no order without it does. -/
theorem last_group : differ (behind [0, 1] (.see (coin 0) (.out false) (.out true)))
    (hidden [0, 1] (swap (2 : Fin 3))) = [([0, 1], [2])] := by decide +kernel

/-- **Broken: an extra field that waits for one coin only.** Then more orders see the difference, and the group forces
nothing: a family may have an order outside of it. -/
theorem early_extra : ([], [0, 3, 1]) ∈
    differ (fun a => if a = 3 then .wait (coin 0) else fields [] [0, 1] 2 a) (swap (2 : Fin 5)) := by
  rw [differBy_eq (κ := coin 0) ((ite_eq_right (by decide)).trans (fields_m List.not_mem_nil))]
  decide +kernel

/-- **Broken: a last field that tosses `x` in any case.** Then no order sees anything. -/
theorem no_look : differ (fun a => if a = 1 then waits (before_ 2 ++ [coin 1]) (.out true) else fields [] [0, 1] 2 a)
    (swap (2 : Fin 5)) = [] := by
  rw [differBy_eq (κ := coin 0) ((ite_eq_right (by decide)).trans (fields_m List.not_mem_nil))]
  decide +kernel

end Groups

/-! ## The programs, run -/

section Programs

/-- The fields of `Five` under the labels. -/
def label (l : Leaf Five) : Fin 5 := (Leaf.all Five).idxOf l |> Fin.ofNat 5

/-- The environment of `two_of_five` as a program, and its two pieces. -/
def two : Tm [] Five := env fun l => fields [] [0, 1] 2 (label l)
def x₁ : Leaf Five := .fst (.fst .bit)
def x₂ : Leaf Five := .fst (.snd .bit)
def x₃ : Leaf Five := .snd (.fst .bit)
def x₄ : Leaf Five := .snd (.snd (.fst .bit))
def x₅ : Leaf Five := .snd (.snd (.snd .bit))

/-- **Step C6's own programs agree with the trees**: all orders of the group see a difference, and orders like them
don't. This is computed from the translated programs, and uses no theorem of steps REP45 and REP54. -/
theorem run_two : ([[x₁, x₂], [x₁, x₂, x₃], [x₁, x₃, x₂], [x₃, x₁, x₂]].all fun t =>
      !sameWhole two (swap x₃).1.tm (swap x₃).2.tm [] t) = true ∧
    ([[], [x₁], [x₂], [x₃], [x₂, x₁], [x₁, x₃], [x₁, x₄, x₂], [x₁, x₂, x₄], [x₅, x₁, x₂], [x₁, x₂, x₃, x₄, x₅]].all
      fun t => sameWhole two (swap x₃).1.tm (swap x₃).2.tm [] t) = true := by decide +kernel

end Programs

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.Coins.Any.Chain.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Chain.split
/-- info: 'Cleap.Trace.Obs.Coins.Any.Chain.decides_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decides_iff
/-- info: 'Cleap.Trace.Obs.Coins.Any.Chain.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Chain.least
/-- info: 'Cleap.Tests.REP54Five.five_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_least
/-- info: 'Cleap.Tests.REP54Five.least_numbers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_numbers
/-- info: 'Cleap.Tests.REP54Five.six_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_lower
/-- info: 'Cleap.Tests.REP54Five.one_less' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_less
/-- info: 'Cleap.Tests.REP54Five.short_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms short_fails
/-- info: 'Cleap.Tests.REP54Five.two_of_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_of_five
/-- info: 'Cleap.Tests.REP54Five.run_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms run_two

end Cleap.Tests.REP54Five
