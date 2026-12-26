import Cleap.Bridge.M46Allow
import Cleap.Bridge.M77Width

/-!
# Cleap.Bridge.M77Cut: how long the numbers of a cut get (step M77)

doc/TASK-LEAN-AFTER-754.md M77; doc/reports/REPORT-M77.md. Step M30's finder also divides by numbers that leave a remainder. It first adds multiples of `0 ≤ y` that take
the remainders off, and divides that sum. Here are both rows, in closed form. **No rule and no table reads this module.**

* `cut_sum`: the sum. Each coefficient `c` has become `c - c % d`, and the constant is as before. `rest_sum`: the parts of it that are added up on the way.
* `cut_divided`: the row that comes out is `divide d r`, the plain quotients rounded down. `cut_width`: so it is no longer than the fact.
* `sum_width`: **the sum can be longer, by one digit and not more**, for the divisors that the finder tries. `cut_fits`: exactly when it stays under a limit. Only negative
  coefficients can break it: -3 with the divisor 2 becomes -4. `rest_len`: the multiples of `0 ≤ y` are no longer than the fact.
-/

namespace Cleap.Bridge.M77Cut

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M46Allow (cut largest)
open Cleap.Bridge.M57Bits (len len_le len_mono lt_len foldl_max_le)
open Cleap.Bridge.M77Width

/-- The sum that a cut divides. -/
def summed (d : Nat) (r : Row) : Row := (r.1.map fun c => c - c % (d : Int), r.2)

/-! ## The sum in closed form -/

theorem lin2_zeros (m : Int) : ∀ (k : Nat) (cs : List Int), k = cs.length → lin2 m (List.replicate k 0) 1 cs = cs
  | 0, [], _ => rfl
  | k + 1, c :: cs, h => by
    show (m * 0 + 1 * c) :: lin2 m (List.replicate k 0) 1 cs = _
    rw [lin2_zeros m k cs (Nat.succ.inj h), Int.mul_zero, Int.zero_add, Int.one_mul]

theorem lin2_unit (m : Int) (rest : List Int) : ∀ (k n : Nat), n = k + (rest.length + 1) →
    lin2 m (unit n k (-1)) 1 (List.replicate (k + 1) 0 ++ rest) = List.replicate k 0 ++ (-m :: rest)
  | 0, n, h => by
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    show (m * -1 + 1 * 0) :: lin2 m (List.replicate n 0) 1 rest = -m :: rest
    rw [lin2_zeros m n rest (by omega), Int.mul_neg, Int.mul_one, Int.mul_zero, Int.add_zero]
  | k + 1, n, h => by
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    show (m * 0 + 1 * 0) :: lin2 m (unit n k (-1)) 1 (List.replicate (k + 1) 0 ++ rest) = 0 :: (List.replicate k 0 ++ _)
    rw [lin2_unit m rest k n (by omega), Int.mul_zero, Int.mul_zero, Int.add_zero]

variable {n d : Nat} {look : Src → Except Why Row}

/-- **The multiples of `0 ≤ y` added up**, from the unknown `k` on. -/
theorem rest_sum (hd : 0 < d) (hu : ∀ j, j < n → look (.unknown j) = .ok (unit n j (-1), 0)) : ∀ (cs : List Int) (k : Nat), n = k + cs.length →
    total n look ((cs.zipIdx k).filterMap fun (c, j) => if c % (d : Int) = 0 then none else some (c % (d : Int), .unknown j)) =
      .ok (List.replicate k 0 ++ cs.map fun c => -(c % (d : Int)), 0)
  | [], k, h => by cases h; simp [total]
  | c :: cs, k, h => by
    have h' : n = k + (cs.length + 1) := h
    have ih := rest_sum hd hu cs (k + 1) (by omega)
    rw [List.zipIdx_cons, List.map_cons]
    by_cases hc : c % (d : Int) = 0
    · rw [List.filterMap_cons_none (by simp [hc]), ih, List.replicate_succ', List.append_assoc, hc]; rfl
    · rw [List.filterMap_cons_some (b := (c % (d : Int), .unknown k)) (by simp [hc])]
      have hm : ¬ c % (d : Int) < 0 := Int.not_lt.mpr (Int.emod_nonneg c (by omega))
      unfold total
      rw [ite_eq_right hm, hu k (by omega), ih]
      show Except.ok (lin2 _ _ 1 _, _ * 0 + 0) = _
      rw [lin2_unit _ _ k n (by rw [List.length_map]; exact h'), Int.mul_zero, Int.add_zero]

theorem lin2_minus (cs : List Int) : lin2 1 cs 1 (cs.map fun c => -(c % (d : Int))) = cs.map fun c => c - c % (d : Int) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show (1 * c + 1 * -(c % (d : Int))) :: lin2 1 cs 1 _ = _
    rw [ih, List.map_cons, Int.one_mul, Int.one_mul, ← Int.sub_eq_add_neg]

/-- **The sum of a cut.** -/
theorem cut_sum (hd : 0 < d) (hu : ∀ j, j < n → look (.unknown j) = .ok (unit n j (-1), 0)) {s : Src} {r : Row} (hs : look s = .ok r) (hn : r.1.length = n) :
    derive n look (.sum (cut s r d).1) = .ok (summed d r) := by
  show total n look ((1, s) :: _) = _
  unfold total
  rw [ite_eq_right (by decide), hs, rest_sum hd hu r.1 0 (by omega)]
  show Except.ok (lin2 1 r.1 1 (r.1.map _), 1 * r.2 + 0) = _
  rw [lin2_minus, Int.one_mul, Int.add_zero]; rfl

/-! ## Its division -/

theorem summed_exact (d : Nat) (r : Row) : ∀ c ∈ (summed d r).1, c % (d : Int) = 0 := by
  intro c hc
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
  exact Int.emod_eq_zero_of_dvd (Int.dvd_self_sub_emod)

/-- **What comes out is the fact with every coefficient divided and rounded down.** -/
theorem cut_divided (hd : 0 < d) (r : Row) : divide d (summed d r) = divide d r := by
  unfold divide summed
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  show (c - c % (d : Int)) / (d : Int) = c / d
  have h0 : (d : Int) ≠ 0 := by omega
  have : c - c % (d : Int) = d * (c / d) := by have := Int.emod_add_mul_ediv c d; omega
  rw [this, Int.mul_ediv_cancel_left _ h0]

/-- **A cut makes no fact longer than the one it starts from.** -/
theorem cut_width (hd : 0 < d) (r : Row) : width (divide d (summed d r)) ≤ width r := by
  rw [cut_divided hd]; exact divide_width d r

/-! ## The sum itself -/

/-- **When the sum stays under a limit** that the fact is under: only its negative coefficients need a look. -/
theorem cut_fits (hd : 0 < d) {r : Row} {L : Nat} (h : width r ≤ L) : width (summed d r) ≤ L ↔ ∀ c ∈ r.1, c < 0 → len (c - c % (d : Int)) ≤ L := by
  have hw := width_le.mp h
  refine width_le.trans ⟨fun h' c hc _ => h'.2 _ (List.mem_map_of_mem hc), fun h' => ⟨hw.1, fun x hx => ?_⟩⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  rcases Int.lt_or_le c 0 with hc0 | hc0
  · exact h' c hc hc0
  · have h0 : (0 : Int) < d := by omega
    have h1 := Int.emod_nonneg c (Int.ne_of_gt h0)
    have h2 := Int.mul_nonneg (Int.le_of_lt h0) (Int.ediv_nonneg hc0 (Int.le_of_lt h0))
    have h3 := Int.emod_add_mul_ediv c d
    exact Nat.le_trans (len_mono (by omega)) (hw.2 c hc)

theorem largest_le (r : Row) : largest r ≤ 2 ^ width r - 1 :=
  foldl_max_le.mpr ⟨Nat.zero_le _, fun c hc => Nat.le_pred_of_lt (len_le.mp ((width_le.mp (Nat.le_refl (width r))).2 c hc))⟩

/-- The multipliers, and so the numbers of `rest_sum`, are no longer than the fact. -/
theorem rest_len (hd : 0 < d) {r : Row} (hl : d ≤ largest r) (c : Int) : len (c % (d : Int)) ≤ width r := by
  have := largest_le r
  have hpos := Nat.two_pow_pos (width r)
  exact Nat.le_trans (remainder_len hd c) (len_le.mpr (by rw [Int.natAbs_natCast]; omega))

/-- **It has at most one digit more**, if the divisor is at most the largest coefficient. The finder tries no other. -/
theorem sum_width (hd : 0 < d) {r : Row} (hl : d ≤ largest r) : width (summed d r) ≤ width r + 1 := by
  have hw := width_le.mp (Nat.le_refl (width r))
  have hp := largest_le r
  have hpos := Nat.two_pow_pos (width r)
  refine (cut_fits hd (Nat.le_succ _)).mpr fun c hc _ => ?_
  have h0 : (0 : Int) < d := by omega
  have h1 := Int.emod_nonneg c (Int.ne_of_gt h0)
  have h2 := Int.emod_lt_of_pos c h0
  have h3 := len_le.mp (hw.2 c hc)
  exact len_le.mpr (by rw [Nat.pow_succ]; omega)

end Cleap.Bridge.M77Cut
