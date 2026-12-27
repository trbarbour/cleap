import Cleap.Bridge.M57Bits
import Cleap.Bridge.M87Exact

/-!
# Cleap.Bridge.M110Over: how large is the first number over a limit? (step M110, an experiment)

doc/TASK-LEAN-AFTER-928.md M110; doc/reports/REPORT-M110.md. A table has `d` binary digits at most, and the next step of the simplex method is made without looking first. Step M57
proves that no number of the step has more than `2d + 1` digits. Is that ever needed, and by which tables?

* `Within`: all numbers of a table are at most `M`. `numerator_le`, `quotient_le`: what a step makes of them, `2M²` before the division and about `2M² / den` after it.
* `stored_len`, `cost`: **the numbers that stay are shorter where the denominator is above 1**, by the digits of the denominator. The numbers before the division aren't.
* `sharp`: whole numbers reach both bounds in two steps of the finder's own method, for each denominator that divides `2M`, and so for good and reachable tables too.
* `needs_all`: with `M = 2 ^ d - 1` that is `2d + 1` digits, for each `d` from 2 on. For `d = 1` it can't be (`one_digit`).
-/

namespace Cleap.Bridge.M110Over

open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits
open Cleap.Bridge.M87Exact (Good)

/-! ## One place of the table -/

section Cell

variable {M : Nat} {x a b y den : Int}

theorem product_le (hx : x.natAbs ≤ M) (ha : a.natAbs ≤ M) : (x * a).natAbs ≤ M * M := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx ha

theorem numerator_le (hx : x.natAbs ≤ M) (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hy : y.natAbs ≤ M) : (x * a - b * y).natAbs ≤ 2 * (M * M) := by
  have := product_le hx ha; have := product_le hb hy; omega

/-- A quotient, rounded down, times the denominator. -/
theorem quotient_le (n : Int) {D : Int} (hD : 0 < D) : D.natAbs * (n / D).natAbs ≤ n.natAbs + (D.natAbs - 1) := by
  rw [← Int.natAbs_mul]
  have h := Int.mul_ediv_add_emod n D
  have := Int.emod_nonneg n (by omega : D ≠ 0)
  have := Int.emod_lt_of_pos n hD
  generalize D * (n / D) = w at *
  omega

/-- Where the division is exact, nothing is added. -/
theorem quotient_exact {n D : Int} (h : D ∣ n) : D.natAbs * (n / D).natAbs = n.natAbs := by
  rw [← Int.natAbs_mul, Int.mul_ediv_cancel' h]

/-- **The number that stays has fewer digits, by those of the denominator.** Here `l` is one less than their number, at least. -/
theorem stored_len {d l : Nat} (hx : len x ≤ d) (ha : len a ≤ d) (hb : len b ≤ d) (hy : len y ≤ d) (hD : 0 < den) (hd : len den ≤ d) (hl : 2 ^ l ≤ den.natAbs) :
    len ((x * a - b * y) / den) ≤ 2 * d + 1 - l := by
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = 2 ^ d := ⟨2 ^ d - 1, Nat.sub_add_cancel (Nat.two_pow_pos d)⟩
  have small {z : Int} (h : len z ≤ d) : z.natAbs ≤ M := by have := len_le.mp h; omega
  have h1 := numerator_le (small hx) (small ha) (small hb) (small hy)
  have h2 := quotient_le (x * a - b * y) hD
  have h3 := small hd
  have e : 2 * 2 ^ (2 * d) = 2 * ((M + 1) * (M + 1)) := by rw [hM, ← Nat.pow_add, show d + d = 2 * d by omega]
  have e' : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
  have h5 : 2 ^ l * ((x * a - b * y) / den).natAbs < 2 * 2 ^ (2 * d) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ hl) h2) (by omega)
  have hld : l ≤ 2 * d + 1 := Decidable.byContradiction fun h => by
    have : 2 ^ d ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [len_le]
  refine Nat.lt_of_not_le fun h => absurd (Nat.mul_le_mul_left (2 ^ l) h) (Nat.not_le_of_lt ?_)
  rw [← Nat.pow_add, show l + (2 * d + 1 - l) = 2 * d + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (2 * d))]
  exact h5

end Cell

/-! ## A table -/

/-- What stays after a step is an old number, or the quotient of one place, up to the sign. -/
theorem pivot_le {t : Tab} {p : Eqn} {q k : Nat} (hp : p ∈ t.eqns) (ht : Tab.size t ≤ k)
    (h : ∀ r ∈ t.eqns, ∀ x y : Int, x ∈ numbers r → y ∈ numbers p → len ((x * p.entries.getD q 0 - r.entries.getD q 0 * y) / t.den) ≤ k) :
    Tab.size (t.pivot p q) ≤ k := by
  have old {r : Eqn} (hr : r ∈ t.eqns) {z : Int} (hz : z ∈ numbers r) : len z ≤ k :=
    Nat.le_trans (le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩))) ht
  have entry {r : Eqn} (hr : r ∈ t.eqns) : len (r.entries.getD q 0) ≤ k := by
    rw [List.getD_eq_getElem?_getD]
    cases h : r.entries[q]? with
    | none => exact Nat.zero_le _
    | some z => exact old hr (List.mem_cons_of_mem _ (List.mem_of_getElem? h))
  have sg : (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = 1 ∨ (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = -1 := by
    split
    · exact .inr rfl
    · exact .inl rfl
  refine longest_le.mpr fun z hz => ?_
  simp only [Tab.all, Tab.pivot] at hz
  generalize (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = s at hz sg
  rcases List.mem_cons.mp hz with rfl | hz
  · rw [len_sign sg]; exact entry hp
  · have ⟨r', hr', hz⟩ := List.mem_flatMap.mp hz
    have ⟨r, hr, e⟩ := List.mem_map.mp hr'
    split at e
    · subst e
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [len_sign sg]; exact old hp (List.mem_cons_self ..)
      · have ⟨y, hy, e⟩ := List.mem_map.mp hz
        subst e
        rw [len_sign sg]
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact old hp (List.mem_cons_of_mem _ hy)
        · exact Nat.le_trans (le_longest (List.mem_cons_self ..)) ht
    · subst e
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [len_sign sg]; exact h r hr _ _ (List.mem_cons_self ..) (List.mem_cons_self ..)
      · have ⟨y, hy, e⟩ := List.mem_map.mp hz
        subst e
        rw [len_sign sg]
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · rw [← List.map_uncurry_zip_eq_zipWith] at hy
          have ⟨(x, w), hxw, e⟩ := List.mem_map.mp hy
          subst e
          exact h r hr _ _ (List.mem_cons_of_mem _ (List.of_mem_zip hxw).1) (List.mem_cons_of_mem _ (List.of_mem_zip hxw).2)
        · rw [len, Int.natAbs_neg, ← len]; exact entry hr

/-- **The contract of the first step over a limit.** The table has at most `d` digits and a positive denominator, and nobody looks before the step. Then

* no number that the step makes has more than `2d + 1` digits, and there are at most four for each place of the table,
* **the new table has at most `2d + 1` digits less those of the denominator but one**, or `d`.

It holds for every such table. The divisions needn't be exact. -/
theorem cost {t : Tab} {p : Eqn} {q d : Nat} (hp : p ∈ t.eqns) (hd : Tab.size t ≤ d) (hD : 0 < t.den) :
    (∀ z ∈ (Op.pivot t p q).touched, len z ≤ 2 * d + 1) ∧ Tab.size (t.pivot p q) ≤ max d (2 * d + 1 - t.den.natAbs.log2) ∧
    (Wide t → (Op.pivot t p q).touched.length ≤ t.eqns.length * (4 * (t.columns.length + 1))) := by
  refine ⟨fun z hz => ?_, pivot_le hp (Nat.le_trans hd (Nat.le_max_left ..)) fun r hr x y hx hy => ?_, pivot_count⟩
  · have := need_fits _ z hz; have := need_size (q := q) hp; omega
  · have old {r : Eqn} (hr : r ∈ t.eqns) {z : Int} (hz : z ∈ numbers r) : len z ≤ d :=
      Nat.le_trans (le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩))) hd
    have entry {r : Eqn} (hr : r ∈ t.eqns) : len (r.entries.getD q 0) ≤ d := by
      rw [List.getD_eq_getElem?_getD]
      cases h : r.entries[q]? with
      | none => exact Nat.zero_le _
      | some z => exact old hr (List.mem_cons_of_mem _ (List.mem_of_getElem? h))
    exact Nat.le_trans (stored_len (old hr hx) (entry hp) (entry hr) (old hp hy) hD (Nat.le_trans (le_longest (List.mem_cons_self ..)) hd)
      (Nat.log2_self_le (by omega))) (Nat.le_max_right ..)

/-- **With a denominator above 1 the new table has at most `2d` digits**, and in general at least one digit fewer for each doubling of the denominator. -/
theorem cost_two {t : Tab} {p : Eqn} {q d : Nat} (hp : p ∈ t.eqns) (hd : Tab.size t ≤ d) (hD : 1 < t.den) : Tab.size (t.pivot p q) ≤ 2 * d := by
  have h := (cost (q := q) hp hd (by omega)).2.1
  have : 1 ≤ t.den.natAbs.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  omega

/-- The other place where numbers are multiplied, the comparison of two quotients, needs `2d` digits. -/
theorem ratio_cost {t : Tab} {q d : Nat} (hd : Tab.size t ≤ d) : ∀ z ∈ (Op.ratio t q).touched, len z ≤ 2 * d := by
  intro z hz
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  have old {r : Eqn} (hr : r ∈ leaving t q) {z : Int} (hz : z ∈ numbers r) : len z ≤ d :=
    Nat.le_trans (le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, (List.mem_filter.mp hr).1, hz⟩))) hd
  have h1 : len r.const ≤ d := old hr (List.mem_cons_self ..)
  have h2 : len (b.entries.getD q 0) ≤ d := by
    rw [List.getD_eq_getElem?_getD]
    cases h : b.entries[q]? with
    | none => exact Nat.zero_le _
    | some z => exact old hb (List.mem_cons_of_mem _ (List.mem_of_getElem? h))
  have := len_mul r.const (b.entries.getD q 0)
  unfold times at this
  split at this <;> omega

/-! ## The bounds are reached -/

/-- The three guards `D a + b ≥ 1`, `M a ≤ 0` and `M a + e b ≤ e`. They have the solution (0, 1). -/
def guards (D M e : Int) : List (Src × Row) := [(.row 0, ([-D, -1], 1)), (.row 1, ([M, 0], 0)), (.row 2, ([M, e], -e))]

/-- After one step, with the denominator `D`. All numbers but the denominator are 1 or `M`, up to the sign. -/
def middle (D M : Int) : Tab := ⟨D, [.row 0, .unknown 1], [⟨.unknown 0, [-1, 1], 1⟩, ⟨.row 1, [M, -M], -M⟩, ⟨.row 2, [M, M], M⟩]⟩

/-- After the second one. -/
def after (D M e : Int) : Tab := ⟨M, [.row 0, .row 1], [⟨.unknown 0, [0, 1], 0⟩, ⟨.unknown 1, [-M, -D], M⟩, ⟨.row 2, [M * e, M], 0⟩]⟩

section Sharp

variable {D M e : Int}

/-- **The first step** makes nothing longer than `2M`, and the denominator `D`. -/
theorem first_step (hD : 0 < D) (h : D * e = 2 * M) : (start 2 (guards D M e)).pivot ⟨.row 0, [-D, -1], -1⟩ 0 = middle D M := by
  have h2 : e * -D = -(2 * M) := by rw [Int.mul_neg, Int.mul_comm, h]
  let s : Int := if -D < 0 then -1 else 1
  have hs : s = -1 := ite_eq_left (by omega)
  show Tab.mk (s * -D) [.row 0, .unknown 1] [⟨.unknown 0, [s * 1, s * -1], s * -1⟩, ⟨.row 1, [s * -M, s * ((0 * -D - M * -1) / 1)], s * ((-0 * -D - M * -1) / 1)⟩,
    ⟨.row 2, [s * -M, s * ((e * -D - M * -1) / 1)], s * ((- -e * -D - M * -1) / 1)⟩] = middle D M
  rw [hs, Int.neg_neg, h2, Int.ediv_one, Int.ediv_one, Int.ediv_one, show -1 * -D = D by omega, show -1 * -M = M by omega,
    show -1 * (0 * -D - M * -1) = -M by omega, show -1 * (-0 * -D - M * -1) = -M by omega, show -1 * (-(2 * M) - M * -1) = M by omega]
  rfl

/-- The place that grows: `M · (-M) - M · M`. -/
theorem numerator_eq (h : D * e = 2 * M) : M * -M - M * M = D * -(M * e) := by
  have h1 : D * -(M * e) = -(M * (D * e)) := by rw [Int.mul_neg, Int.mul_left_comm]
  have h2 : M * (2 * M) = 2 * (M * M) := Int.mul_left_comm ..
  rw [h1, h, h2, Int.mul_neg]; omega

/-- **The second step** makes the `2M²`, and `M e` is what stays of it. In the equation of the first unknown and in the constants the two products cancel. -/
theorem second_step (hD : 0 < D) (hM : 0 < M) (h : D * e = 2 * M) : (middle D M).pivot ⟨.row 1, [M, -M], -M⟩ 1 = after D M e := by
  let s : Int := if -M < 0 then -1 else 1
  have hs : s = -1 := ite_eq_left (by omega)
  show Tab.mk (s * -M) [.row 0, .row 1] [⟨.unknown 0, [s * ((-1 * -M - 1 * M) / D), s * -1], s * ((1 * -M - 1 * -M) / D)⟩, ⟨.unknown 1, [s * M, s * D], s * -M⟩,
    ⟨.row 2, [s * ((M * -M - M * M) / D), s * -M], s * ((M * -M - M * -M) / D)⟩] = after D M e
  rw [hs, numerator_eq h, Int.mul_ediv_cancel_left _ (by omega : D ≠ 0), show -1 * -M - 1 * M = 0 by omega, show 1 * -M - 1 * -M = 0 by omega, Int.sub_self,
    Int.zero_ediv, show -1 * -(M * e) = M * e by omega, show -1 * -M = M by omega, show -1 * M = -M by omega, show -1 * D = -D by omega]
  rfl

/-- The equation that `Tab.settle` works on: the first one in the order that the corner doesn't satisfy. -/
def broken (t : Tab) : Option Eqn := t.eqns.foldl (init := none) fun best r =>
  if 0 ≤ r.const then best else match best with
  | some b => if Src.before r.owner b.owner then some r else best
  | none => some r

theorem settle_go {t : Tab} {r : Eqn} {q : Nat} (hr : broken t = some r) (hq : t.enters r (· < 0) = some q) (fuel : Nat) :
    t.settle (fuel + 1) = (t.pivot r q).settle fuel := by
  rw [Tab.settle]
  show (match broken t with | none => _ | some r => _) = _
  rw [hr]
  dsimp only
  rw [hq]

theorem settle_stop {t : Tab} (hr : broken t = none) (fuel : Nat) : t.settle fuel = (.reached t, fuel) := by
  rw [Tab.settle.eq_def]
  show (match broken t with | none => _ | some r => _) = _
  rw [hr]

/-- **The finder's own method takes these two steps**, whatever the numbers are, and then it is at a corner. -/
theorem settle_two (hD : 0 < D) (hM : 0 < M) (h : D * e = 2 * M) (fuel : Nat) :
    (start 2 (guards D M e)).settle (fuel + 2) = (.reached (after D M e), fuel) := by
  have r1 : broken (start 2 (guards D M e)) = some ⟨.row 0, [-D, -1], -1⟩ := by
    show (if 0 ≤ - -e then some _ else some _) = some (Eqn.mk (.row 0) [-D, -1] (-1))
    split <;> rfl
  have q1 : (start 2 (guards D M e)).enters ⟨.row 0, [-D, -1], -1⟩ (· < 0) = some 0 := by
    have h1 : ¬ D ≤ 0 := by omega
    simp [Tab.enters, start, List.range, List.range.loop, h1, Src.before, Src.key]
  have r2 : broken (middle D M) = some ⟨.row 1, [M, -M], -M⟩ := by
    show (if 0 ≤ M then (if 0 ≤ -M then none else some _) else _) = some (Eqn.mk (.row 1) [M, -M] (-M))
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  have q2 : (middle D M).enters ⟨.row 1, [M, -M], -M⟩ (· < 0) = some 1 := by
    have h1 : 0 ≤ M := by omega
    have h2 : ¬ M ≤ 0 := by omega
    simp [Tab.enters, middle, h1, h2]
  have r3 : broken (after D M e) = none := by
    show (if 0 ≤ M then none else some _) = none
    exact ite_eq_left (by omega)
  rw [settle_go r1 q1, first_step hD h, settle_go r2 q2, second_step hD hM h, settle_stop r3]

end Sharp

/-! ## Numbers of digits -/

/-- **`2d + 1` digits are needed for each `d` from 2 on**, where `M` has `d` digits, all of them 1. -/
theorem needs_all {d : Nat} (h : 2 ≤ d) : len (2 * (((2 ^ d - 1 : Nat) : Int) * ((2 ^ d - 1 : Nat) : Int))) = 2 * d + 1 := by
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = 2 ^ d := ⟨2 ^ d - 1, Nat.sub_add_cancel (Nat.two_pow_pos d)⟩
  rw [show 2 ^ d - 1 = M by omega]
  have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) h
  have h3 : 3 ≤ M := by omega
  have e : 2 ^ (2 * d) = (M + 1) * (M + 1) := by rw [hM, ← Nat.pow_add, show d + d = 2 * d by omega]
  have e' : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
  have h5 : 3 * M ≤ M * M := Nat.mul_le_mul_right M h3
  have hn : (2 * ((M : Int) * M)).natAbs = 2 * (M * M) := by rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; rfl
  have up : len (2 * ((M : Int) * M)) ≤ 2 * d + 1 := by rw [len_le, hn, Nat.pow_succ]; omega
  have low : ¬ len (2 * ((M : Int) * M)) ≤ 2 * d := by rw [len_le, hn]; omega
  omega

/-- **The first step from two guards needs them already**: `M b + M ≤ M a` and `M a + M b ≤ M`. -/
theorem first_needs {d : Nat} (h2 : 2 ≤ d) :
    let M : Int := (2 ^ d - 1 : Nat)
    ∃ z ∈ (Op.pivot (start 2 [(.row 0, ([-M, M], M)), (.row 1, ([M, M], -M))]) ⟨.row 0, [-M, M], -M⟩ 0).touched, len z = 2 * d + 1 := by
  refine ⟨_, List.mem_flatMap.mpr ⟨⟨.row 1, [_, _], _⟩, List.mem_filter.mpr ⟨.tail _ (.head _), rfl⟩, List.mem_flatMap.mpr ⟨(_, _), .tail _ (.tail _ (.head _)),
    .tail _ (.tail _ (.head _))⟩⟩, ?_⟩
  rw [← needs_all h2]
  generalize 2 ^ d - 1 = M
  show len ((M : Int) * -M - M * M) = _
  rw [show (M : Int) * -M - M * M = 2 * (M * M) * -1 by rw [Int.mul_neg]; omega, len, len, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, Nat.mul_one]

/-- With one digit the numbers are 0, 1 and -1, and `2 · 1 + 1` digits can't be reached. -/
theorem one_digit {x a b y : Int} (hx : len x ≤ 1) (ha : len a ≤ 1) (hb : len b ≤ 1) (hy : len y ≤ 1) : len (x * a - b * y) ≤ 2 := by
  have small {z : Int} (h : len z ≤ 1) : z.natAbs ≤ 1 := by have := len_le.mp h; omega
  have := numerator_le (small hx) (small ha) (small hb) (small hy)
  rw [len_le]; omega

/-- **A table that the finder reaches, whose next step needs all digits.** For each `d` from 2 on, and each denominator `D` that divides `2M`, with `M = 2 ^ d - 1`: the table is good, has
`d` digits, and is one step of `Tab.settle` away from three guards of `d` digits. Its next step, also that of `Tab.settle`, makes a number of `2d + 1` digits. The quotient `M e` stays,
which is `2M² / D`. -/
theorem sharp {d D e : Nat} (h2 : 2 ≤ d) (hD : 0 < D) (hd : D ≤ 2 ^ d - 1) (h : D * e = 2 * (2 ^ d - 1)) :
    let M : Int := (2 ^ d - 1 : Nat)
    let p : Eqn := ⟨.row 1, [M, -M], -M⟩
    Good (middle D M) ∧ Tab.size (middle D M) = d ∧ (∃ z ∈ (Op.pivot (middle D M) p 1).touched, len z = 2 * d + 1) ∧
    M * e ∈ Tab.all ((middle D M).pivot p 1) ∧ (D : Int) * (M * e) = 2 * (M * M) ∧
    ∀ fuel, (start 2 (guards D M e)).settle (fuel + 2) = (.reached ((middle D M).pivot p 1), fuel) := by
  have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) h2
  have hP : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel (Nat.two_pow_pos d)
  have hn := needs_all h2
  generalize 2 ^ d - 1 = M at *
  have hi : (D : Int) * e = 2 * M := by exact_mod_cast h
  dsimp only
  have hs := second_step (D := D) (M := M) (e := e) (by omega) (by omega) hi
  have hr : (⟨.row 2, [M, M], M⟩ : Eqn) ∈ (middle D M).eqns := .tail _ (.tail _ (.head _))
  refine ⟨?_, ?_, ⟨M * -M - M * M, ?_, ?_⟩, ?_, ?_, fun fuel => ?_⟩
  · rw [← first_step (e := e) (by omega) hi]
    refine (M87Exact.start_good fun f hf => ?_).pivot (.head _) (show (-(D : Int)) ≠ 0 by omega)
    rcases hf with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · cases h
  · refine Nat.le_antisymm (longest_le.mpr fun z hz => ?_) (Decidable.byContradiction fun hn => ?_)
    · have : z = D ∨ z = -1 ∨ z = 1 ∨ z = M ∨ z = -M := by
        simp only [Tab.all, middle, numbers, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        omega
      rw [len_le]; omega
    · have h1 : len (M : Int) ≤ Tab.size (middle D M) := le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hr, .head _⟩))
      have h2 := len_le.mp (show len (M : Int) ≤ d - 1 by omega)
      have h3 : 2 ^ d = 2 ^ (d - 1) * 2 := by rw [← Nat.pow_succ, show (d - 1).succ = d by omega]
      omega
  · exact List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hr, rfl⟩, List.mem_flatMap.mpr ⟨(M, M), .tail _ (.head _), .tail _ (.tail _ (.head _))⟩⟩
  · rw [← hn, show (M : Int) * -M - M * M = 2 * (M * M) * -1 by rw [Int.mul_neg]; omega, len, len, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, Nat.mul_one]
  · rw [hs]
    exact .tail _ (List.mem_flatMap.mpr ⟨⟨.row 2, [M * e, M], 0⟩, .tail _ (.tail _ (.head _)), .tail _ (.head _)⟩)
  · have := numerator_eq hi
    rw [Int.mul_neg, Int.mul_neg] at this; omega
  · rw [settle_two (by omega) (by omega) hi, hs]

end Cleap.Bridge.M110Over
