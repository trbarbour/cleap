import Cleap.Bridge.M175Order

/-!
# Cleap.Bridge.M182Second: a division of a division brings nothing new (step M182)

doc/TASK-LEAN-AFTER-1379.md M182; doc/reports/REPORT-M182.md. Step M175 has a condition under which a division of the first round is certainly made. It left open the divisions of the second round, which divide what the first one
made. **They aren't needed.**

* `divide_divide`: dividing by `d` and then by `e` is dividing once by `d * e`.
* `past_side`: dividing by more than the largest coefficient `L` of a row says no more than dividing by `L` does, or nothing at all.
* `deep_side`: so whatever point satisfies a row and its own divisions, which are those by 2 to `L`, satisfies every division of its divisions. It may have fractions.
* `Covers`, `shows_deep`: **a contradiction shown by divisions of divisions is shown by divisions of the guards**, by those that `Covers` names. `deep_ends`: where step M175's condition holds for these, the first half ends by its
  second round.
* `once`: the order that divides in the first round only.

**So a second round's division is certain in the only sense that matters where the first round has the budgets for the one division in its place.** Later rounds also divide the bounds that were found on the way. Nothing is proved about
these here. **Nothing here is trusted**, and no command reads this module.
-/

namespace Cleap.Bridge.M182Second

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (implied)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M83Sums (le_largest)
open Cleap.Bridge.M87Exact (view)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M162Clash (side_mono)
open Cleap.Bridge.M162Corner (Against side place)
open Cleap.Bridge.M175Order
open Cleap.Bridge.M175Round

/-! ## Two divisions are one -/

/-- Core's `Int.ediv_ediv_of_nonneg` uses the axiom of choice. -/
theorem div_div (d e : Nat) (x : Int) : x / (d : Int) / (e : Int) = x / ((d * e : Nat) : Int) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.zero_mul, Int.natCast_zero, Int.ediv_zero, Int.zero_ediv]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [Nat.mul_zero, Int.natCast_zero, Int.ediv_zero, Int.ediv_zero]
  have key (q : Int) : q ≤ x / (d : Int) / (e : Int) ↔ q ≤ x / ((d * e : Nat) : Int) := by
    rw [Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr he), Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr hd), Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr (Nat.mul_pos hd he)), Int.natCast_mul, Int.mul_assoc,
      Int.mul_comm (e : Int)]
  exact Int.le_antisymm ((key _).mp (Int.le_refl _)) ((key _).mpr (Int.le_refl _))

theorem divide_divide (d e : Nat) (r : Row) : divide e (divide d r) = divide (d * e) r := by
  have key := div_div d e
  refine Prod.ext ?_ ?_
  · show (r.1.map (· / (d : Int))).map (· / (e : Int)) = r.1.map (· / ((d * e : Nat) : Int))
    rw [List.map_map]
    exact List.map_congr_left fun x _ => key x
  · show -(-(-(-r.2 / (d : Int))) / (e : Int)) = -(-r.2 / ((d * e : Nat) : Int))
    rw [Int.neg_neg, key]

/-! ## Dividing by more than the largest coefficient -/

/-- What is left of a coefficient that is smaller than the divisor. -/
theorem small_div {D : Nat} {c : Int} (h : c.natAbs < D) : c / (D : Int) = if c < 0 then -1 else 0 := by
  split
  · have h1 := (Int.le_ediv_iff_mul_le (a := -1) (b := c) (c := (D : Int)) (by omega)).mpr (by omega)
    have h2 := mt (Int.le_ediv_iff_mul_le (a := 0) (b := c) (c := (D : Int)) (by omega)).mp (by omega)
    omega
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- A row that asks for nothing. -/
theorem side_nothing {Y : Nat → Int} {h : Int} (hh : 0 < h) (hY : ∀ j, 0 ≤ Y j) {r : Row} (hr : ∀ c ∈ r.1, c ≤ 0) (hk : r.2 ≤ 0) : side Y h r ≤ 0 := by
  have key : ∀ (cs : List Int) (C : Nat → M87Exact.Vec), (∀ c, 0 ≤ C c 0) → (∀ c ∈ cs, c ≤ 0) → view C cs 0 ≤ 0 := by
    intro cs
    induction cs with
    | nil => intro _ _ _; exact Int.le_refl 0
    | cons c cs ih =>
      intro C hC hc
      have h1 := Int.mul_nonneg (Int.neg_nonneg_of_nonpos (hc c (.head _))) (hC 0)
      rw [Int.neg_mul] at h1
      have h2 := ih (fun c => C (c + 1)) (fun c => hC (c + 1)) fun c h => hc c (.tail _ h)
      show c * C 0 0 + view _ cs 0 ≤ 0
      omega
  have h1 := key r.1 (fun c => place Y h (c + 1)) hY hr
  have h2 := Int.mul_nonneg (Int.neg_nonneg_of_nonpos hk) (Int.le_of_lt hh)
  rw [Int.neg_mul] at h2
  show r.2 * h + view (fun c => place Y h (c + 1)) r.1 0 ≤ 0
  omega

/-- **Dividing by more than `L`, the largest coefficient, says no more than dividing by `L`**, or by 1 if `L` is 0. -/
theorem past_side {Y : Nat → Int} {h : Int} (hh : 0 < h) (hY : ∀ j, 0 ≤ Y j) {r : Row} {D : Nat} (hD : largest r < D) (at' : side Y h (divide (max (largest r) 1) r) ≤ 0) : side Y h (divide D r) ≤ 0 := by
  have small : ∀ c ∈ r.1, c / (D : Int) = if c < 0 then -1 else 0 := fun c hc => small_div (Nat.lt_of_le_of_lt (le_largest hc) hD)
  by_cases hk : r.2 ≤ 0
  · refine side_nothing hh hY (fun c hc => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      rw [small x hx]; split <;> decide
    · show -(-r.2 / (D : Int)) ≤ 0
      have := Int.ediv_nonneg (a := -r.2) (b := D) (by omega) (by omega)
      omega
  · refine Int.le_trans (side_mono hh hY (by show (r.1.map _).length = (r.1.map _).length; rw [List.length_map, List.length_map]) ?_) at'
    unfold implied
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true ?_, List.all_eq_true.mpr fun p hp => decide_eq_true ?_⟩
    · -- The constant is above 0, so the larger divisor leaves no more of it.
      show -(-r.2 / (D : Int)) ≤ -(-r.2 / ((max (largest r) 1 : Nat) : Int))
      have hm : max (largest r) 1 ≤ D := by omega
      have h1 : 0 < max (largest r) 1 := by omega
      generalize max (largest r) 1 = m at hm h1
      have := (Int.le_ediv_iff_mul_le (a := -r.2 / (m : Int)) (b := -r.2) (c := D) (by omega)).mpr (by
        have h2 := Int.ediv_mul_le (-r.2) (b := (m : Int)) (by omega)
        have h3 : -r.2 / (m : Int) ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (by omega) (by omega)
        have h4 := Int.mul_le_mul_of_nonpos_left (a := -r.2 / (m : Int)) (b := (D : Int)) (c := (m : Int)) h3 (by omega)
        omega)
      omega
    · show p.1 ≤ p.2
      have hp : p ∈ (r.1.map (· / (D : Int))).zip (r.1.map (· / ((max (largest r) 1 : Nat) : Int))) := hp
      rw [List.zip_map', List.mem_map] at hp
      obtain ⟨c, hc, rfl⟩ := hp
      show c / (D : Int) ≤ c / ((max (largest r) 1 : Nat) : Int)
      rw [small c hc]
      have hc := le_largest hc
      split
      · exact (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
      · exact Int.ediv_nonneg (by omega) (by omega)

theorem divide_one (r : Row) : divide 1 r = r := by
  refine Prod.ext ?_ ?_
  · show r.1.map (· / ((1 : Nat) : Int)) = r.1
    exact (List.map_congr_left fun c _ => Int.ediv_one c).trans (List.map_id' _)
  · show -(-r.2 / ((1 : Nat) : Int)) = r.2
    rw [Int.natCast_one, Int.ediv_one, Int.neg_neg]

/-- **What satisfies a row and its own divisions satisfies all divisions of its divisions**, and so on. -/
theorem deep_side {Y : Nat → Int} {h : Int} (hh : 0 < h) (hY : ∀ j, 0 ≤ Y j) {r : Row} (h0 : side Y h r ≤ 0) (h1 : ∀ d, 2 ≤ d → d ≤ largest r → side Y h (divide d r) ≤ 0) {D : Nat} (hD : 0 < D) :
    side Y h (divide D r) ≤ 0 := by
  have own : ∀ d, 0 < d → d ≤ max (largest r) 1 → side Y h (divide d r) ≤ 0 := fun d a b => by
    by_cases h2 : d = 1
    · rw [h2, divide_one]; exact h0
    · exact h1 d (by omega) (by omega)
  by_cases hm : largest r < D
  · exact past_side hh hY hm (own _ (by omega) (Nat.le_refl _))
  · exact own D hD (by omega)

/-! ## The second round -/

/-- **One of the divisions `ds` stands in for the division of fact `i` by `d` and then by `e`**, or the fact itself does. -/
def Covers (fs : List (Src × Row)) (ds : List (Nat × Nat)) (q : Nat × Nat × Nat) : Prop :=
  0 < q.2.1 * q.2.2 ∧ ∃ x ∈ fs[q.1]?, let D := min (q.2.1 * q.2.2) (max (largest x.2) 1)
    D = 1 ∨ (q.1, D) ∈ ds

/-- The division of fact `i` by `d`, divided by `e`. -/
def twice (fs : List (Src × Row)) (q : Nat × Nat × Nat) : Row := divide q.2.2 (divided fs (q.1, q.2.1))

/-- **A contradiction that needs divisions of divisions is one of the first divisions alone.** -/
theorem shows_deep {gs : List Con} {fs : List (Src × Row)} (hf : ∀ x ∈ fs, x ∈ guards gs) {ds : List (Nat × Nat)} {qs : List (Nat × Nat × Nat)} (hc : ∀ q ∈ qs, Covers fs ds q)
    (ag : Against ((guards gs).map (·.2) ++ ds.map (divided fs) ++ qs.map (twice fs))) : Shows gs fs ds := by
  intro Y h hh hY all
  refine ag Y h hh hY fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact all r hr
  · obtain ⟨⟨i, d, e⟩, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h0, x, hx, hD⟩ := hc _ hq
    dsimp only at h0 hx hD
    have hx : fs[i]? = some x := hx
    have at0 : side Y h x.2 ≤ 0 := all _ (List.mem_append_left _ (List.mem_map_of_mem (hf x (List.mem_of_getElem? hx))))
    have e1 : ∀ d, divided fs (i, d) = divide d x.2 := fun d => by unfold divided; dsimp only; rw [hx]
    have at1 : side Y h (divide (min (d * e) (max (largest x.2) 1)) x.2) ≤ 0 := by
      rcases hD with hD | hD
      · rw [hD, divide_one]; exact at0
      · rw [← e1]; exact all _ (List.mem_append_right _ (List.mem_map_of_mem hD))
    unfold twice
    rw [e1, divide_divide]
    by_cases hm : largest x.2 < d * e
    · exact past_side hh hY hm (by rwa [Nat.min_eq_right (by omega)] at at1)
    · rwa [Nat.min_eq_left (by omega)] at at1

section Half

variable {ν μ : Type} {ord : Order} (hord : ∀ fs, ∀ x ∈ ord fs, x ∈ fs) {n : Nat} {gs : List Con} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ} {k : Nat} {ds : List (Nat × Nat)} {qs : List (Nat × Nat × Nat)}

include hord

/-- **The condition for the second round.** The divisions `qs` of divisions contradict the guards and the divisions `ds`, and both budgets reach `ds` in the first round, with one for each of `qs` among them. Then the half ends by its
second round, so before any of `qs` would be made. -/
theorem deep_ends (hn : ∀ c ∈ gs, c.cs.length = n) (hk : lim.rounds = k + 2)
    (hr : ∀ p ∈ ds, reserved lim.caps.rounds lim.divisors (lim.facts - gs.length - n) (guards gs) (ord (guards gs)) p = true) (hc : ∀ q ∈ qs, Covers (ord (guards gs)) ds q)
    (ag : Against ((guards gs).map (·.2) ++ ds.map (divided (ord (guards gs))) ++ qs.map (twice (ord (guards gs))))) :
    (∃ x, arrive (M83Sums.firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w (k + 1) lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, s, e⟩ = .error x) ∨
      Way.shown (firstBy ord n gs lim w s e).ending.way :=
  firstBy_ends hord hn hk hr (shows_deep (hord _) hc ag)

end Half

/-- **Divisions in the first round only**, where every fact is a guard. -/
def once : Order := fun fs => if fs.all fun x => x.1 matches .row _ then fs else []

theorem once_mem (fs : List (Src × Row)) : ∀ x ∈ once fs, x ∈ fs := fun x h => by
  unfold once at h
  split at h
  · exact h
  · cases h

end Cleap.Bridge.M182Second
