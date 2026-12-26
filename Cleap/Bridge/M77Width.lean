import Cleap.Bridge.M57Bits

/-!
# Cleap.Bridge.M77Width: a division makes no number of a row longer (step M77)

doc/TASK-LEAN-AFTER-754.md M77; doc/reports/REPORT-M77.md. Step M23 divides a row by a common divisor of its coefficients and tightens the bound: the constant
is divided too, and rounded up. Lengths are step M57's `len`, in binary digits without the sign. **Zero has none.** **No rule and no table reads this module.**

* `width`: the longest number of a row, its constant included.
* `divide_width`: **it doesn't grow.** That holds for every divisor, also where it leaves a remainder in a coefficient. Then the new row says something else, but its
  numbers are no longer.
* `ceil_half`, `ceil_shorter`: a divisor from 2 on makes the constant shorter, unless it is 0 or all its digits are 1.
* `made`, `made_len`: every number that the division makes on the way: the remainders of its test, the quotients, and the three steps of the formula for rounding up.
* `divisor_len`: the divisor is no longer than the row either, if some coefficient isn't 0.
* `lines_width`: **where the check of a derivation accepts the lines, a limit on the rows of the request and on the sums is one on all lines.** The divisions need no look of their own.
-/

namespace Cleap.Bridge.M77Width

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M57Bits (len len_le len_mono lt_len longest longest_le le_longest)

/-- The length of the longest number in a row. -/
def width (r : Row) : Nat := longest (r.2 :: r.1)

theorem width_le {r : Row} {k : Nat} : width r ≤ k ↔ len r.2 ≤ k ∧ ∀ c ∈ r.1, len c ≤ k := by
  unfold width; rw [longest_le, List.forall_mem_cons]

/-! ## One division -/

theorem ceil_abs (k : Int) (d : Nat) : (ceil k d).natAbs ≤ k.natAbs := by
  have := Int.natAbs_ediv_le_natAbs (-k) d
  unfold ceil Diff.ceilDiv; omega

/-- **A division makes no number longer.** Nothing is asked of the divisor. -/
theorem divide_width (d : Nat) (r : Row) : width (divide d r) ≤ width r := by
  have h := width_le.mp (Nat.le_refl (width r))
  refine width_le.mpr ⟨Nat.le_trans (len_mono (ceil_abs r.2 d)) h.1, fun c hc => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  exact Nat.le_trans (len_mono (Int.natAbs_ediv_le_natAbs b d)) (h.2 b hb)

/-- From 2 on it halves the constant, up to the rounding. -/
theorem ceil_half {d : Nat} (hd : 2 ≤ d) (k : Int) : 2 * (ceil k d).natAbs ≤ k.natAbs + 1 := by
  have h0 : (0 : Int) < d := by omega
  have h1 := Int.emod_add_mul_ediv (-k) d
  have h2 := Int.emod_nonneg (-k) (Int.ne_of_gt h0)
  have h3 := Int.emod_lt_of_pos (-k) h0
  unfold ceil Diff.ceilDiv
  generalize (-k) / (d : Int) = q at *
  generalize (-k) % (d : Int) = m at *
  rcases Int.le_total 0 q with hq | hq
  · have : 2 * q ≤ d * q := Int.mul_le_mul_of_nonneg_right (by omega) hq
    omega
  · obtain ⟨p, rfl⟩ : ∃ p : Nat, q = -p := ⟨q.natAbs, by omega⟩
    rw [Int.mul_neg] at h1
    cases p with
    | zero => omega
    | succ p =>
      have : 2 * (p : Int) ≤ d * p := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have e : (d : Int) * ((p + 1 : Nat) : Int) = d * p + d := by rw [Int.natCast_add, Int.mul_add]; exact congrArg _ (Int.mul_one _)
      omega

/-- **When the constant gets shorter.** Of the constants with `len k` digits, `2 ^ len k - 1` is the one with only 1s. -/
theorem ceil_shorter {d : Nat} (hd : 2 ≤ d) {k : Int} (h0 : k ≠ 0) (h : k.natAbs + 1 < 2 ^ len k) : len (ceil k d) < len k := by
  have h1 := ceil_half hd k
  have h2 : len k ≠ 0 := fun e => h0 (M57Bits.len_zero.mp e)
  obtain ⟨m, hm⟩ : ∃ m, len k = m + 1 := ⟨len k - 1, by omega⟩
  rw [hm] at h ⊢
  rw [Nat.pow_succ] at h
  exact Nat.lt_succ_of_le (len_le.mpr (by omega))

/-! ## The numbers on the way -/

/-- What the formula `-((-k) / d)` makes. -/
def ceilSteps (k : Int) (d : Nat) : List Int := [-k, (-k) / (d : Int), -((-k) / (d : Int))]

theorem ceilSteps_last (k : Int) (d : Nat) : (ceilSteps k d).getLast? = some (ceil k d) := rfl

theorem ceilSteps_len {k : Int} {d : Nat} : ∀ x ∈ ceilSteps k d, len x ≤ len k := by
  have h := Int.natAbs_ediv_le_natAbs (-k) d
  rw [Int.natAbs_neg] at h
  simp only [ceilSteps, List.forall_mem_cons]
  exact ⟨len_mono (Nat.le_of_eq (Int.natAbs_neg k)), len_mono h, len_mono (by rw [Int.natAbs_neg]; exact h), fun _ h => nomatch h⟩

/-- **All numbers of a division**: the remainders of the test, the new coefficients, and the constant's steps. -/
def made (d : Nat) (r : Row) : List Int := r.1.map (· % (d : Int)) ++ (r.1.map (· / (d : Int)) ++ ceilSteps r.2 d)

/-- **None is longer than the row**, where the test passes. -/
theorem made_len {d : Nat} {r : Row} (h : ∀ c ∈ r.1, c % (d : Int) = 0) : ∀ x ∈ made d r, len x ≤ width r := by
  have hw := width_le.mp (Nat.le_refl (width r))
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rw [h c hc]; exact Nat.zero_le _
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact Nat.le_trans (len_mono (Int.natAbs_ediv_le_natAbs c d)) (hw.2 c hc)
    · exact Nat.le_trans (ceilSteps_len x hx) hw.1

/-- Where the test fails, a remainder can be longer than the row, but not than the divisor. -/
theorem remainder_len {d : Nat} (hd : 0 < d) (c : Int) : len (c % (d : Int)) ≤ len (d : Int) := by
  have h0 : (0 : Int) < d := by omega
  have h1 := Int.emod_nonneg c (Int.ne_of_gt h0)
  have h2 := Int.emod_lt_of_pos c h0
  exact len_mono (by omega)

/-- **The divisor of an exact division is no longer than the row**, if a coefficient isn't 0. Every number divides a row of zeros. -/
theorem divisor_len {d : Nat} {r : Row} {c : Int} (hc : c ∈ r.1) (h0 : c ≠ 0) (h : c % (d : Int) = 0) : len (d : Int) ≤ width r := by
  have h1 : d ∣ c.natAbs := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero h)
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
  exact Nat.le_trans (len_mono (by rw [Int.natAbs_natCast]; exact h2)) ((width_le.mp (Nat.le_refl _)).2 c hc)

/-! ## In a derivation -/

variable {n : Nat} {gs : List Con}

/-- A line that divides is no longer than the row that it names. -/
theorem derive_width {look : Src → Except Why Row} {d : Nat} {s : Src} {t : Row} (h : derive n look (.div d s) = .ok t) :
    ∃ r, look s = .ok r ∧ (∀ c ∈ r.1, c % (d : Int) = 0) ∧ t = divide d r ∧ width t ≤ width r := by
  dsimp only [derive] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i r hr
      split at h
      · cases h
      · rename_i hl; cases h
        exact ⟨r, hr, firstLeft_none hl, rfl, divide_width d r⟩

theorem unit_len : ∀ (n j : Nat), ∀ c ∈ AbsCases.unit n j (-1), len c ≤ 1
  | 0, _, _, h => nomatch h
  | _ + 1, 0, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · rw [List.eq_of_mem_replicate h]; exact Nat.zero_le _
  | n + 1, j + 1, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.zero_le _
    · exact unit_len n j c h

/-- **No second look at a division.** `L` bounds the rows of the request and the lines that are sums. Then it bounds every line. It has to be 1 at least, for `0 ≤ y`. -/
theorem lines_width {L : Nat} (hL : 1 ≤ L) (hg : ∀ g ∈ gs, width (g.cs, g.k) ≤ L) {ls : List Line}
    (hs : ∀ l ∈ ls, ∀ ps, l.how = .sum ps → width l.says ≤ L) (h : firstWrong n gs ls 0 ls = none) :
    ∀ (b i : Nat) (l : Line), i < b → ls[i]? = some l → width l.says ≤ L
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | b + 1, i, l, hi, e => by
    have hl := wrong_none (firstWrong_none h i l e)
    rw [Nat.zero_add] at hl
    cases hw : l.how with
    | sum ps => exact hs l (List.mem_of_getElem? e) ps hw
    | div d s =>
      rw [hw] at hl
      obtain ⟨r, hr, -, -, hle⟩ := derive_width hl
      refine Nat.le_trans hle ?_
      cases s with
      | row j =>
        dsimp only [find] at hr
        split at hr
        · rename_i c hc
          split at hr
          · cases hr; exact hg c (List.mem_of_getElem? hc)
          · cases hr
        · cases hr
      | line j =>
        dsimp only [find] at hr
        split at hr
        · rename_i l' hl'
          split at hr
          · rename_i hj; cases hr
            exact lines_width hL hg hs h b j l' (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)) hl'
          · cases hr
        · cases hr
      | unknown j =>
        dsimp only [find] at hr
        split at hr
        · cases hr
          exact Nat.le_trans (width_le.mpr ⟨Nat.zero_le _, unit_len n j⟩) hL
        · cases hr

end Cleap.Bridge.M77Width
