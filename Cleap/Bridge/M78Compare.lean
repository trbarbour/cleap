import Cleap.Bridge.M44Scale
import Cleap.Bridge.M52Norm

/-!
# Cleap.Bridge.M78Compare: rows compared whatever positive factor they carry (step M78, an experiment)

doc/TASK-LEAN-AFTER-754.md M78; doc/reports/REPORT-M78.md. Step M42 compares two rows coefficient by coefficient, so `3 ≤ 2a` covers `3 ≤ 2a + 3t`. Step M52 divides
rows, and the first one becomes `2 ≤ a`, which doesn't cover the second any more. Here a row may be multiplied before it is compared. **No rule of the library and no
table reads this module**, and the chains are step M52's.

* `Covers`: some positive multiple of `r` follows from a multiple of `s` by step M42's comparison, or `s` holds nowhere. `covers_ok`: what this says of the solutions.
* `covers`: the decision, which computes the one factor that has to be tried. `covers_iff`: it is exact.
* `covers_scale_left`, `covers_scale_right`: **positive factors don't change it.** `covers_of_pointwise`: step M42's comparison is a case of it.
* `norm_same`: rows with proportional coefficients have the same ones after step M52's division, so only their constants are compared.
* `scaled`: step M42's rule with this comparison. Where two rows cover each other, `first` says which one stays. `cleaner`: divide, then compare.
* `mem_clean`: **which rows are left**, for each rule that is an order. `clean_perm`: neither the order of the rows nor a repetition matters.
* `run_same_rows`: **the same for a whole chain**, with step M52's driver: the rows may come in another order, more than once, and with positive factors.
-/

namespace Cleap.Bridge.M78Compare

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M35Chain (leaves)
open Cleap.Bridge.M42Thin (Rule atMost negative negative_iff negative_ok pointwise clean_sublist)
open Cleap.Bridge.M44Scale (scale value_scale scale_iff cAt_scale scale_one)
open Cleap.Bridge.M52Norm (norm common normal Cleaner Chain go run)

/-! ## The comparison -/

/-- **A row that no natural numbers satisfy**, seen from its signs. -/
def impossible (r : Row) : Bool := r.1.all (fun c => decide (0 ≤ c)) && decide (0 < r.2)

/-- Step M42's comparison between a multiple of `s` and a multiple of `r`. -/
def fits (a b : Nat) (s r : Row) : Bool := pointwise.from_ (scale a s) (scale b r)

/-- **Up to positive factors**, `r` follows from `s`. The factor of `s` may be 0: then `r` holds everywhere. -/
def Covers (s r : Row) : Prop := impossible s = true ∨ ∃ a b : Nat, 0 < b ∧ fits a b s r = true

theorem atMost_iff : ∀ {cs ds : List Int}, atMost cs ds = true ↔ ∀ i, cAt cs i ≤ cAt ds i
  | [], ds => by
    unfold atMost
    rw [List.all_eq_true]
    constructor
    · intro h i
      show 0 ≤ cAt ds i
      by_cases hd : cAt ds i = 0
      · rw [hd]; exact Int.le_refl 0
      · exact of_decide_eq_true (h _ (M52Norm.cAt_mem hd))
    · intro h
      induction ds with
      | nil => exact nofun
      | cons d ds ih => exact List.forall_mem_cons.mpr ⟨decide_eq_true (h 0), ih fun i => h (i + 1)⟩
  | c :: cs, [] => by
    unfold atMost
    rw [List.all_eq_true]
    constructor
    · intro h i
      show cAt (c :: cs) i ≤ 0
      by_cases hc : cAt (c :: cs) i = 0
      · rw [hc]; exact Int.le_refl 0
      · exact of_decide_eq_true (h _ (M52Norm.cAt_mem hc))
    · intro h
      generalize c :: cs = es at h
      induction es with
      | nil => exact nofun
      | cons d ds ih => exact List.forall_mem_cons.mpr ⟨decide_eq_true (h 0), ih fun i => h (i + 1)⟩
  | c :: cs, d :: ds => by
    unfold atMost
    rw [Bool.and_eq_true, decide_eq_true_iff, atMost_iff]
    exact ⟨fun h i => match i with | 0 => h.1 | i + 1 => h.2 i, fun h => ⟨h 0, fun i => h (i + 1)⟩⟩

/-- In numbers. -/
theorem fits_iff {a b : Nat} {s r : Row} : fits a b s r = true ↔ (∀ i, (b : Int) * cAt r.1 i ≤ a * cAt s.1 i) ∧ (b : Int) * r.2 ≤ a * s.2 := by
  show (atMost (scale b r).1 (scale a s).1 && decide ((b : Int) * r.2 ≤ a * s.2)) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_iff, atMost_iff]
  refine and_congr (forall_congr' fun i => ?_) Iff.rfl
  show cAt (r.1.map ((b : Int) * ·)) i ≤ cAt (s.1.map ((a : Int) * ·)) i ↔ _
  rw [cAt_scale, cAt_scale]

theorem impossible_iff {r : Row} : impossible r = true ↔ (∀ i, 0 ≤ cAt r.1 i) ∧ 0 < r.2 := by
  unfold impossible
  rw [Bool.and_eq_true, decide_eq_true_iff]
  exact and_congr (atMost_iff (cs := []) (ds := r.1)) Iff.rfl

theorem impossible_ok {r : Row} (h : impossible r = true) (y : List Nat) : ¬ value r y ≤ 0 := by
  have h := Bool.and_eq_true_iff.mp h
  have := M42Thin.dot_nonneg (fun c hc => of_decide_eq_true (List.all_eq_true.mp h.1 c hc)) y
  have := of_decide_eq_true h.2
  unfold value; omega

/-- **What it says of the solutions**: numbers that satisfy `s` satisfy `r`. -/
theorem covers_ok {s r : Row} (h : Covers s r) (y : List Nat) (hs : value s y ≤ 0) : value r y ≤ 0 := by
  rcases h with h | ⟨a, b, hb, h⟩
  · exact absurd hs (impossible_ok h y)
  · refine (scale_iff hb r y).mp (pointwise.from_ok h y ?_)
    rw [value_scale]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) hs

/-! ## Factors -/

theorem mul_cancel {a : Nat} (ha : 0 < a) {x y : Int} : (a : Int) * x ≤ a * y ↔ x ≤ y :=
  Int.mul_le_mul_left (Int.natCast_pos.mpr ha)

theorem Covers.refl (r : Row) : Covers r r := .inr ⟨1, 1, Nat.one_pos, fits_iff.mpr ⟨fun _ => Int.le_refl _, Int.le_refl _⟩⟩

theorem fits_trans {a b a' b' : Nat} {s r t : Row} (h : fits a b s r = true) (h' : fits a' b' r t = true) : fits (a' * a) (b * b') s t = true := by
  have key : ∀ x y z : Int, (b : Int) * y ≤ a * x → (b' : Int) * z ≤ a' * y → ((b * b' : Nat) : Int) * z ≤ ((a' * a : Nat) : Int) * x := fun x y z h h' => by
    have h1 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a')
    have h2 := Int.mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg b)
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc, Int.mul_assoc]
    refine Int.le_trans h2 ?_
    rw [← Int.mul_assoc, Int.mul_comm (b : Int) a', Int.mul_assoc]; exact h1
  have h := fits_iff.mp h
  have h' := fits_iff.mp h'
  exact fits_iff.mpr ⟨fun i => key _ _ _ (h.1 i) (h'.1 i), key _ _ _ h.2 h'.2⟩

/-- **A row that covers an impossible one is impossible itself.** -/
theorem impossible_of_covers {s r : Row} (h : Covers s r) (hr : impossible r = true) : impossible s = true := by
  rcases h with h | ⟨a, b, hb, h⟩
  · exact h
  · have h := fits_iff.mp h
    have hr := impossible_iff.mp hr
    have hb : (0 : Int) < b := Int.natCast_pos.mpr hb
    have hk : (0 : Int) < a * s.2 := Int.lt_of_lt_of_le (Int.mul_pos hb hr.2) h.2
    have ha : 0 < a := Nat.pos_of_ne_zero fun e => by rw [e, Int.natCast_zero, Int.zero_mul] at hk; exact Int.lt_irrefl 0 hk
    refine impossible_iff.mpr ⟨fun i => (mul_cancel ha).mp ?_, Int.not_le.mp fun h' =>
      Int.not_le.mpr hk (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) h')⟩
    rw [Int.mul_zero]
    exact Int.le_trans (Int.mul_nonneg (Int.le_of_lt hb) (hr.1 i)) (h.1 i)

theorem Covers.trans {s r t : Row} (h : Covers s r) (h' : Covers r t) : Covers s t := by
  rcases h' with h' | ⟨a', b', hb', h'⟩
  · exact .inl (impossible_of_covers h h')
  · rcases h with h | ⟨a, b, hb, h⟩
    · exact .inl h
    · exact .inr ⟨a' * a, b * b', Nat.mul_pos hb hb', fits_trans h h'⟩

/-- A positive multiple and the row cover each other. -/
theorem covers_scale {m : Nat} (hm : 0 < m) (r : Row) : Covers (scale m r) r ∧ Covers r (scale m r) := by
  have e : ∀ x : Int, ((1 : Nat) : Int) * (m * x) = m * x := fun x => Int.one_mul _
  constructor
  · refine .inr ⟨1, m, hm, fits_iff.mpr ⟨fun i => ?_, by rw [show (scale m r).2 = m * r.2 from rfl, e]; exact Int.le_refl _⟩⟩
    rw [show cAt (scale m r).1 i = m * cAt r.1 i from cAt_scale m r.1 i, e]; exact Int.le_refl _
  · refine .inr ⟨m, 1, Nat.one_pos, fits_iff.mpr ⟨fun i => ?_, by rw [show (scale m r).2 = m * r.2 from rfl, e]; exact Int.le_refl _⟩⟩
    rw [show cAt (scale m r).1 i = m * cAt r.1 i from cAt_scale m r.1 i, e]; exact Int.le_refl _

/-! ## The one factor that has to be tried -/

/-- The largest `d / c` over the places with `0 < c`, and at least 0. As a pair, whose second number isn't 0. -/
def largest : (cs ds : List Int) → Nat × Nat
  | [], _ => (0, 1)
  | c :: cs, ds =>
    let t := largest cs ds.tail
    let d := (cAt ds 0).toNat
    if 0 < c ∧ t.1 * c.toNat < d * t.2 then (d, c.toNat) else t

/-- The smallest `d / c` over the places with `c < 0`, if there is one. -/
def smallest : (cs ds : List Int) → Option (Nat × Nat)
  | [], _ => none
  | c :: cs, ds =>
    let d := (-cAt ds 0).toNat
    match smallest cs ds.tail with
    | none => if c < 0 then some (d, (-c).toNat) else none
    | some t => if c < 0 ∧ d * t.2 < t.1 * (-c).toNat then some (d, (-c).toNat) else some t

/-- **The factor for the row `s`**, as a fraction: a positive constant wants a large one, any other a small one. -/
def factor (s r : Row) : Nat × Nat := if 0 < s.2 then (smallest s.1 r.1).getD (0, 1) else largest s.1 r.1

/-- **The decision.** -/
def covers (s r : Row) : Bool := impossible s || let t := factor s r; decide (0 < t.2) && fits t.1 t.2 s r

theorem cAt_tail (ds : List Int) (i : Nat) : cAt ds.tail i = cAt ds (i + 1) := by
  cases ds with
  | nil => cases i <;> rfl
  | cons d ds => rfl

/-- Among fractions with positive denominators: `x ≤ p / q` and `p / q ≤ p' / q'` give `x ≤ p' / q'`. -/
theorem frac_trans {x y p q p' q' : Int} (hq : 0 < q) (hy : 0 ≤ y) (hq' : 0 ≤ q') (h : x * q ≤ p * y) (h' : p * q' ≤ p' * q) : x * q' ≤ p' * y := by
  refine Int.le_of_mul_le_mul_right ?_ hq
  calc x * q' * q = x * q * q' := by ac_rfl
    _ ≤ p * y * q' := Int.mul_le_mul_of_nonneg_right h hq'
    _ = p * q' * y := by ac_rfl
    _ ≤ p' * q * y := Int.mul_le_mul_of_nonneg_right h' hy
    _ = p' * y * q := by ac_rfl

theorem toNat_pos {c : Int} (h : 0 < c) : 0 < c.toNat := Int.natCast_pos.mp (by rw [Int.toNat_of_nonneg (Int.le_of_lt h)]; exact h)

theorem largest_pos : ∀ cs ds : List Int, 0 < (largest cs ds).2
  | [], _ => Nat.one_pos
  | c :: cs, ds => by
    unfold largest
    dsimp only
    split
    · rename_i h; exact toNat_pos h.1
    · exact largest_pos cs ds.tail

theorem largest_ge : ∀ {cs ds : List Int} (i : Nat), 0 < cAt cs i → cAt ds i * (largest cs ds).2 ≤ (largest cs ds).1 * cAt cs i
  | [], _, i, h => by cases i <;> exact absurd h (Int.lt_irrefl 0)
  | c :: cs, ds, i, h => by
    have hq : (0 : Int) < (largest cs ds.tail).2 := Int.natCast_pos.mpr (largest_pos cs ds.tail)
    have hd : cAt ds 0 ≤ ((cAt ds 0).toNat : Int) := Int.self_le_toNat _
    unfold largest
    dsimp only
    split
    · rename_i hc
      have ec : (c.toNat : Int) = c := Int.toNat_of_nonneg (Int.le_of_lt hc.1)
      have hlt : ((largest cs ds.tail).1 : Int) * c < (cAt ds 0).toNat * (largest cs ds.tail).2 := by
        have := Int.ofNat_lt.mpr hc.2; rw [Int.natCast_mul, Int.natCast_mul, ec] at this; exact this
      show cAt ds i * (c.toNat : Int) ≤ ((cAt ds 0).toNat : Int) * cAt (c :: cs) i
      rw [ec]
      cases i with
      | zero => exact Int.mul_le_mul_of_nonneg_right hd (Int.le_of_lt hc.1)
      | succ i =>
        have ih := largest_ge (cs := cs) (ds := ds.tail) i h
        rw [cAt_tail] at ih
        exact frac_trans hq (Int.le_of_lt h) (Int.le_of_lt hc.1) ih (Int.le_of_lt hlt)
    · rename_i hc
      cases i with
      | zero =>
        have h : 0 < c := h
        have hle := Nat.not_lt.mp fun h' => hc ⟨h, h'⟩
        have := Int.ofNat_le.mpr hle
        rw [Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt h)] at this
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hd (Int.le_of_lt hq)) this
      | succ i => have ih := largest_ge (cs := cs) (ds := ds.tail) i h; rw [cAt_tail] at ih; exact ih

/-- **Each factor that fits is at least this one.** -/
theorem largest_le {a b : Nat} : ∀ {cs ds : List Int}, (∀ i, (b : Int) * cAt ds i ≤ a * cAt cs i) → (largest cs ds).1 * b ≤ a * (largest cs ds).2
  | [], _, _ => by unfold largest; rw [Nat.zero_mul]; exact Nat.zero_le _
  | c :: cs, ds, h => by
    unfold largest
    dsimp only
    split
    · rename_i hc
      have ec : (c.toNat : Int) = c := Int.toNat_of_nonneg (Int.le_of_lt hc.1)
      refine Int.ofNat_le.mp ?_
      rw [Int.natCast_mul, Int.natCast_mul, ec]
      rcases Int.le_total (cAt ds 0) 0 with hd | hd
      · rw [Int.toNat_of_nonpos hd, Int.natCast_zero, Int.zero_mul]; exact Int.mul_nonneg (Int.natCast_nonneg a) (Int.le_of_lt hc.1)
      · rw [Int.toNat_of_nonneg hd, Int.mul_comm]; exact h 0
    · exact largest_le fun i => by rw [cAt_tail]; exact h (i + 1)

theorem smallest_none : ∀ {cs ds : List Int}, smallest cs ds = none → ∀ i, 0 ≤ cAt cs i
  | [], _, _, i => by cases i <;> exact Int.le_refl 0
  | c :: cs, ds, h, i => by
    unfold smallest at h
    dsimp only at h
    split at h
    · rename_i hs
      split at h
      · cases h
      · rename_i hc
        cases i with
        | zero => exact Int.not_lt.mp hc
        | succ i => exact smallest_none hs i
    · split at h <;> cases h

theorem smallest_pos : ∀ {cs ds : List Int} {t : Nat × Nat}, smallest cs ds = some t → 0 < t.2
  | [], _, _, h => by cases h
  | c :: cs, ds, t, h => by
    unfold smallest at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hc; cases h; exact toNat_pos (Int.neg_pos_of_neg hc)
      · cases h
    · rename_i hs
      split at h
      · rename_i hc; cases h; exact toNat_pos (Int.neg_pos_of_neg hc.1)
      · cases h; exact smallest_pos hs

theorem smallest_le : ∀ {cs ds : List Int} {t : Nat × Nat}, smallest cs ds = some t → ∀ i, cAt cs i < 0 → cAt ds i ≤ 0 → t.1 * -cAt cs i ≤ -cAt ds i * t.2
  | [], _, _, h, _, _, _ => by cases h
  | c :: cs, ds, t, h, i, hi, hd => by
    unfold smallest at h
    dsimp only at h
    split at h
    · rename_i hs
      split at h
      · rename_i hc
        cases h
        cases i with
        | zero => show ((-cAt ds 0).toNat : Int) * -c ≤ -cAt ds 0 * ((-c).toNat : Int); rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; exact Int.le_refl _
        | succ i => exact absurd hi (Int.not_lt.mpr (smallest_none hs i))
      · cases h
    · rename_i u hs
      have hu : (0 : Int) < u.2 := Int.natCast_pos.mpr (smallest_pos hs)
      have ih : ∀ i, cAt cs i < 0 → cAt ds (i + 1) ≤ 0 → (u.1 : Int) * -cAt cs i ≤ -cAt ds (i + 1) * u.2 := fun i hi hd => by
        have := smallest_le hs i hi (by rw [cAt_tail]; exact hd); rwa [cAt_tail] at this
      split at h
      · rename_i hc
        cases h
        have ec : ((-c).toNat : Int) = -c := Int.toNat_of_nonneg (by omega)
        have hlt : ((-cAt ds 0).toNat : Int) * u.2 < u.1 * -c := by have := Int.ofNat_lt.mpr hc.2; rw [Int.natCast_mul, Int.natCast_mul, ec] at this; exact this
        cases i with
        | zero => show ((-cAt ds 0).toNat : Int) * -c ≤ -cAt ds 0 * ((-c).toNat : Int); rw [ec, Int.toNat_of_nonneg (by omega)]; exact Int.le_refl _
        | succ i =>
          show ((-cAt ds 0).toNat : Int) * -cAt cs i ≤ -cAt ds (i + 1) * ((-c).toNat : Int)
          rw [ec]
          have hi : cAt cs i < 0 := hi
          refine Int.le_of_mul_le_mul_right ?_ hu
          calc ((-cAt ds 0).toNat : Int) * -cAt cs i * u.2 = ((-cAt ds 0).toNat : Int) * u.2 * -cAt cs i := by ac_rfl
            _ ≤ u.1 * -c * -cAt cs i := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) (by omega)
            _ = u.1 * -cAt cs i * -c := by ac_rfl
            _ ≤ -cAt ds (i + 1) * u.2 * -c := Int.mul_le_mul_of_nonneg_right (ih i hi hd) (by omega)
            _ = -cAt ds (i + 1) * -c * u.2 := by ac_rfl
      · rename_i hc
        cases h
        cases i with
        | zero =>
          have hi : c < 0 := hi
          have hle := Int.ofNat_le.mpr (Nat.not_lt.mp fun h' => hc ⟨hi, h'⟩)
          rw [Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hle
          exact hle
        | succ i => exact ih i hi hd

/-- **Each factor that fits is at most this one.** -/
theorem smallest_ge {a b : Nat} : ∀ {cs ds : List Int} {t : Nat × Nat}, smallest cs ds = some t → (∀ i, (b : Int) * cAt ds i ≤ a * cAt cs i) → a * t.2 ≤ t.1 * b
  | [], _, _, h, _ => by cases h
  | c :: cs, ds, t, h, hf => by
    have here : c < 0 → a * (-c).toNat ≤ (-cAt ds 0).toNat * b := fun hc => by
      refine Int.ofNat_le.mp ?_
      rw [Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg (by omega)]
      have h0 : (b : Int) * cAt ds 0 ≤ a * c := hf 0
      have h1 : -cAt ds 0 * (b : Int) ≤ (-cAt ds 0).toNat * b := Int.mul_le_mul_of_nonneg_right (Int.self_le_toNat _) (Int.natCast_nonneg b)
      rw [Int.neg_mul, Int.mul_comm] at h1
      rw [Int.mul_neg]; omega
    unfold smallest at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hc; cases h; exact here hc
      · cases h
    · rename_i hs
      split at h
      · rename_i hc; cases h; exact here hc.1
      · cases h; exact smallest_ge hs fun i => by rw [cAt_tail]; exact hf (i + 1)

/-- **The decision is exact.** -/
theorem covers_iff {s r : Row} : covers s r = true ↔ Covers s r := by
  unfold covers
  rw [Bool.or_eq_true]
  dsimp only
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · exact fun h => h.elim .inl fun h => .inr ⟨_, _, h⟩
  · rintro (h | ⟨a, b, hb, h⟩)
    · exact .inl h
    cases hi : impossible s with
    | true => exact .inl rfl
    | false =>
      right
      obtain ⟨h1, h2⟩ := fits_iff.mp h
      have hb' : (0 : Int) < b := Int.natCast_pos.mpr hb
      -- `up`: the new factor isn't smaller than the old one, `down`: it isn't larger.
      have up : ∀ {p q : Nat} {x y : Int}, a * q ≤ p * b → 0 ≤ x → (b : Int) * y ≤ a * x → (q : Int) * y ≤ p * x := fun {p q x y} hpq hx hxy => by
        refine (mul_cancel hb).mp ?_
        have hpq := Int.ofNat_le.mpr hpq
        rw [Int.natCast_mul, Int.natCast_mul] at hpq
        calc (b : Int) * (q * y) = q * (b * y) := by ac_rfl
          _ ≤ q * (a * x) := Int.mul_le_mul_of_nonneg_left hxy (Int.natCast_nonneg q)
          _ = a * q * x := by ac_rfl
          _ ≤ p * b * x := Int.mul_le_mul_of_nonneg_right hpq hx
          _ = b * (p * x) := by ac_rfl
      have down : ∀ {p q : Nat} {x y : Int}, p * b ≤ a * q → x ≤ 0 → (b : Int) * y ≤ a * x → (q : Int) * y ≤ p * x := fun {p q x y} hpq hx hxy => by
        refine (mul_cancel hb).mp ?_
        have hpq := Int.ofNat_le.mpr hpq
        rw [Int.natCast_mul, Int.natCast_mul] at hpq
        calc (b : Int) * (q * y) = q * (b * y) := by ac_rfl
          _ ≤ q * (a * x) := Int.mul_le_mul_of_nonneg_left hxy (Int.natCast_nonneg q)
          _ = a * q * x := by ac_rfl
          _ ≤ p * b * x := Int.mul_le_mul_of_nonpos_right hpq hx
          _ = b * (p * x) := by ac_rfl
      unfold factor
      by_cases hk : 0 < s.2
      · rw [ite_eq_left hk]
        cases ht : smallest s.1 r.1 with
        | none => rw [impossible_iff.mpr ⟨smallest_none ht, hk⟩] at hi; cases hi
        | some t =>
          show 0 < t.2 ∧ fits t.1 t.2 s r = true
          have hg := smallest_ge ht h1
          refine ⟨smallest_pos ht, fits_iff.mpr ⟨fun i => ?_, up hg (Int.le_of_lt hk) h2⟩⟩
          rcases Int.lt_or_le (cAt s.1 i) 0 with hc | hc
          · have hd : cAt r.1 i ≤ 0 := by
              refine (mul_cancel hb).mp (Int.le_trans (h1 i) ?_)
              rw [Int.mul_zero]; exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) (Int.le_of_lt hc)
            have := smallest_le ht i hc hd
            rw [Int.mul_neg, Int.neg_mul, Int.mul_comm (cAt r.1 i)] at this
            omega
          · exact up hg hc (h1 i)
      · rw [ite_eq_right hk]
        have hg := largest_le h1
        refine ⟨largest_pos _ _, fits_iff.mpr ⟨fun i => ?_, down hg (Int.not_lt.mp hk) h2⟩⟩
        rcases Int.lt_or_le 0 (cAt s.1 i) with hc | hc
        · rw [Int.mul_comm]; exact largest_ge i hc
        · exact down hg hc (h1 i)

theorem bool_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := Bool.eq_iff_iff.mpr h

/-- **A positive factor on either side changes nothing.** This is for all rows, also those without coefficients. -/
theorem covers_scale_left {m : Nat} (hm : 0 < m) (s r : Row) : covers (scale m s) r = covers s r :=
  bool_eq (covers_iff.trans (.trans ⟨(covers_scale hm s).2.trans, (covers_scale hm s).1.trans⟩ covers_iff.symm))

theorem covers_scale_right {m : Nat} (hm : 0 < m) (s r : Row) : covers s (scale m r) = covers s r :=
  bool_eq (covers_iff.trans (.trans ⟨(·.trans (covers_scale hm r).1), (·.trans (covers_scale hm r).2)⟩ covers_iff.symm))

/-- **Step M42's comparison is a case of it.** -/
theorem covers_of_pointwise {s r : Row} (h : pointwise.from_ s r = true) : covers s r = true :=
  covers_iff.mpr (.inr ⟨1, 1, Nat.one_pos, by unfold fits; rw [scale_one, scale_one]; exact h⟩)

/-- **Rows with proportional coefficients have the same coefficients after the division.** So only their constants are left to compare. -/
theorem norm_same {a b : Nat} (ha : 0 < a) (hb : 0 < b) {s r : Row} (h : (scale a s).1 = (scale b r).1) : (norm s).1 = (norm r).1 := by
  have key : ∀ {m : Nat}, 0 < m → ∀ t : Row, (norm (scale m t)).1 = (norm t).1 := fun {m} hm t => by
    by_cases h0 : common t.1 = 0
    · have hz := M52Norm.common_zero.mp h0
      have e : (scale m t).1 = t.1 := (List.map_congr_left fun c hc => by rw [hz c hc]; exact Int.mul_zero _).trans (List.map_id' t.1)
      rw [M52Norm.norm_zero hz, M52Norm.norm_zero (by rw [e]; exact hz)]; exact e
    · exact congrArg Prod.fst (M52Norm.norm_scale hm h0)
  have only : ∀ {t u : Row}, t.1 = u.1 → (norm t).1 = (norm u).1 := fun {t u} h => by
    unfold norm
    rw [h]
    split
    · exact h
    · show t.1.map _ = u.1.map _; rw [h]
  rw [← key ha s, ← key hb r]; exact only h

/-! ## Which of two rows stays -/

/-- The order of the dictionary. -/
def lex : List Int → List Int → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, d :: ds => decide (c < d) || (decide (c = d) && lex cs ds)

theorem lex_cons {c d : Int} {cs ds : List Int} : lex (c :: cs) (d :: ds) = true ↔ c < d ∨ (c = d ∧ lex cs ds = true) := by
  show (decide (c < d) || (decide (c = d) && lex cs ds)) = true ↔ _
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

theorem lex_refl : ∀ xs : List Int, lex xs xs = true
  | [] => rfl
  | _ :: xs => lex_cons.mpr (.inr ⟨rfl, lex_refl xs⟩)

theorem lex_trans : ∀ {xs ys zs : List Int}, lex xs ys = true → lex ys zs = true → lex xs zs = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | x :: xs, y :: ys, z :: zs, h, h' => by
    refine lex_cons.mpr ?_
    rcases lex_cons.mp h with h | ⟨h, ht⟩ <;> rcases lex_cons.mp h' with h' | ⟨h', ht'⟩
    · exact .inl (Int.lt_trans h h')
    · exact .inl (h' ▸ h)
    · exact .inl (h ▸ h')
    · exact .inr ⟨h.trans h', lex_trans ht ht'⟩

theorem lex_antisymm : ∀ {xs ys : List Int}, lex xs ys = true → lex ys xs = true → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, h, h' => by
    rcases lex_cons.mp h with h | ⟨h, ht⟩ <;> rcases lex_cons.mp h' with h' | ⟨h', ht'⟩
    · exact absurd h' (Int.lt_asymm h)
    · exact absurd h (h' ▸ Int.lt_irrefl _)
    · exact absurd h' (h ▸ Int.lt_irrefl _)
    · rw [h, lex_antisymm ht ht']

theorem lex_total : ∀ xs ys : List Int, lex xs ys = true ∨ lex ys xs = true
  | [], _ => .inl rfl
  | _ :: _, [] => .inr rfl
  | x :: xs, y :: ys => by
    rcases Int.lt_trichotomy x y with h | h | h
    · exact .inl (lex_cons.mpr (.inl h))
    · exact (lex_total xs ys).imp (fun ht => lex_cons.mpr (.inr ⟨h, ht⟩)) fun ht => lex_cons.mpr (.inr ⟨h.symm, ht⟩)
    · exact .inr (lex_cons.mpr (.inl h))

/-- **A row's place among those that say the same**: smaller coefficients first, since a large one can stop step M35's elimination. The rest makes different rows
different. -/
def rank (r : Row) : List Int := (r.1.foldr (fun c n => c.natAbs + n) 0 : Nat) :: r.2 :: r.1

def first (s r : Row) : Bool := lex (rank s) (rank r)

theorem first_antisymm {s r : Row} (h : first s r = true) (h' : first r s = true) : s = r := by
  have e := (List.cons.inj (lex_antisymm h h')).2
  exact Prod.ext (List.cons.inj e).2 (List.cons.inj e).1

/-- **When `r` goes beside `s`**: it follows from it, and if they say the same, `s` comes first. -/
def beats (s r : Row) : Bool := covers s r && (!covers r s || first s r)

theorem beats_iff {s r : Row} : beats s r = true ↔ Covers s r ∧ (Covers r s → first s r = true) := by
  unfold beats
  rw [Bool.and_eq_true, covers_iff]
  refine and_congr_right fun _ => ?_
  rw [Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro (h | h) hc
    · rw [covers_iff.mpr hc] at h; cases h
    · exact h
  · intro h
    cases hc : covers r s with
    | false => exact .inl rfl
    | true => exact .inr (h (covers_iff.mp hc))

/-- **Step M42's rule with the new comparison.** -/
def scaled : Rule := ⟨negative, beats, negative_ok, fun h => covers_ok (beats_iff.mp h).1⟩

/-- **Divide each row, then compare them up to positive factors.** The division rounds the constants, so that bounds with the same integer points become equal. -/
def cleaner : Cleaner := normal scaled

/-! ## Which rows are left -/

/-- **A rule that is an order**: the reason why a row goes can't go in a circle. -/
structure Ordered (R : Rule) : Prop where
  refl : ∀ r, R.from_ r r = true
  trans : ∀ {s r t}, R.from_ s r = true → R.from_ r t = true → R.from_ s t = true
  antisymm : ∀ {s r}, R.from_ s r = true → R.from_ r s = true → s = r

theorem scaled_ordered : Ordered scaled where
  refl r := beats_iff.mpr ⟨.refl r, fun _ => lex_refl _⟩
  trans h h' := by
    obtain ⟨h1, h2⟩ := beats_iff.mp h
    obtain ⟨h1', h2'⟩ := beats_iff.mp h'
    exact beats_iff.mpr ⟨h1.trans h1', fun hc => lex_trans (h2 (h1'.trans hc)) (h2' (hc.trans h1))⟩
  antisymm h h' := by
    obtain ⟨h1, h2⟩ := beats_iff.mp h
    obtain ⟨h1', h2'⟩ := beats_iff.mp h'
    exact first_antisymm (h2 h1') (h2' h1)

variable {R : Rule} {rows rows' : List Row}

theorem clean_cons (q : Row) (rows : List Row) : R.clean (q :: rows) =
    if R.alone q || (R.clean rows).any (R.from_ · q) then R.clean rows else q :: (R.clean rows).filter fun s => !R.from_ q s := rfl

/-- Each row that goes has its reason among those that are left. -/
theorem clean_covers (hR : Ordered R) : ∀ {rows : List Row}, ∀ s ∈ rows, R.alone s = false → ∃ t ∈ R.clean rows, R.from_ t s = true
  | q :: rows, s, hs, ha => by
    rw [clean_cons]
    have old : ∀ s ∈ rows, R.alone s = false → ∃ t ∈ R.clean rows, R.from_ t s = true := fun s hs ha => clean_covers hR s hs ha
    split
    · rename_i hc
      cases hs with
      | tail _ hs => exact old s hs ha
      | head => rw [ha, Bool.false_or] at hc; exact List.any_eq_true.mp hc
    · cases hs with
      | head => exact ⟨q, .head _, hR.refl q⟩
      | tail _ hs =>
        obtain ⟨t, ht, h⟩ := old s hs ha
        cases hq : R.from_ q t with
        | true => exact ⟨q, .head _, hR.trans hq h⟩
        | false => exact ⟨t, .tail _ (List.mem_filter.mpr ⟨ht, by rw [hq]; rfl⟩), h⟩

/-- **Exactly which rows are left**: those that can fail and follow from no other row that can. -/
theorem mem_clean (hR : Ordered R) {r : Row} : ∀ {rows : List Row}, r ∈ R.clean rows ↔ r ∈ rows ∧ R.alone r = false ∧ ∀ s ∈ rows, R.alone s = false → R.from_ s r = true → s = r
  | [] => ⟨nofun, fun h => nomatch h.1⟩
  | q :: rows => by
    have ih := mem_clean hR (r := r) (rows := rows)
    rw [clean_cons]
    split
    · rename_i hc
      constructor
      · intro h
        obtain ⟨h1, h2, h3⟩ := ih.mp h
        refine ⟨.tail _ h1, h2, List.forall_mem_cons.mpr ⟨fun ha hf => ?_, h3⟩⟩
        rw [ha, Bool.false_or] at hc
        obtain ⟨t, ht, hq⟩ := List.any_eq_true.mp hc
        obtain ⟨h4, h5, -⟩ := (mem_clean hR).mp ht
        have e := h3 t h4 h5 (hR.trans hq hf)
        exact hR.antisymm hf (e ▸ hq)
      · rintro ⟨h1, h2, h3⟩
        have h3 := List.forall_mem_cons.mp h3
        cases h1 with
        | tail _ h1 => exact ih.mpr ⟨h1, h2, h3.2⟩
        | head =>
          rw [h2, Bool.false_or] at hc
          obtain ⟨t, ht, hq⟩ := List.any_eq_true.mp hc
          obtain ⟨h4, h5, -⟩ := (mem_clean hR).mp ht
          exact h3.2 t h4 h5 hq ▸ ht
    · rename_i hc
      have hc := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hc)
      have none : ∀ t ∈ R.clean rows, R.from_ t q = false := fun t ht => Bool.eq_false_iff.mpr fun h => by
        rw [List.any_eq_true.mpr ⟨t, ht, h⟩] at hc; cases hc.2
      rw [List.mem_cons, List.mem_filter]
      constructor
      · rintro (rfl | ⟨h, hq⟩)
        · refine ⟨.head _, hc.1, List.forall_mem_cons.mpr ⟨fun _ _ => rfl, fun s hs ha hf => ?_⟩⟩
          obtain ⟨t, ht, h⟩ := clean_covers hR s hs ha
          have := none t ht
          rw [hR.trans h hf] at this; cases this
        · obtain ⟨h1, h2, h3⟩ := ih.mp h
          exact ⟨.tail _ h1, h2, List.forall_mem_cons.mpr ⟨fun _ hf => (by rw [hf] at hq; cases hq), h3⟩⟩
      · rintro ⟨h1, h2, h3⟩
        have h3 := List.forall_mem_cons.mp h3
        cases h1 with
        | head => exact .inl rfl
        | tail _ h1 =>
          have hm := ih.mpr ⟨h1, h2, h3.2⟩
          cases hq : R.from_ q r with
          | true => exact .inl (h3.1 hc.1 hq).symm
          | false => exact .inr ⟨hm, rfl⟩

/-- **No row twice.** -/
theorem clean_nodup (hR : Ordered R) : ∀ rows : List Row, (R.clean rows).Pairwise (· ≠ ·)
  | [] => .nil
  | q :: rows => by
    rw [clean_cons]
    split
    · exact clean_nodup hR rows
    · refine .cons (fun s hs e => ?_) ((clean_nodup hR rows).sublist List.filter_sublist)
      have := (List.mem_filter.mp hs).2
      rw [← e, hR.refl q] at this; cases this

/-- Two lists without repetitions and with the same members differ in their order only. -/
theorem perm_of_mem {α : Type} : ∀ {xs ys : List α}, xs.Pairwise (· ≠ ·) → ys.Pairwise (· ≠ ·) → (∀ x, x ∈ xs ↔ x ∈ ys) → xs.Perm ys
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, h => nomatch (h y).mpr (.head _)
  | x :: xs, ys, hx, hy, h => by
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem ((h x).mp (.head _))
    have hx := List.pairwise_cons.mp hx
    have hy' : (x :: (as ++ bs)).Pairwise (· ≠ ·) := (List.perm_middle.pairwise_iff fun h => Ne.symm h).mp hy
    have hy' := List.pairwise_cons.mp hy'
    refine .trans (.cons x (perm_of_mem hx.2 hy'.2 fun z => ?_)) List.perm_middle.symm
    have hz : z ∈ x :: xs ↔ z ∈ x :: (as ++ bs) := (h z).trans List.perm_middle.mem_iff
    constructor
    · intro hm
      cases hz.mp (.tail _ hm) with
      | head => exact absurd rfl (hx.1 _ hm)
      | tail _ h => exact h
    · intro hm
      cases hz.mpr (.tail _ hm) with
      | head => exact absurd rfl (hy'.1 _ hm)
      | tail _ h => exact h

/-- **Neither the order of the rows nor a repetition changes which rows are left.** -/
theorem clean_perm (hR : Ordered R) (h : ∀ r, r ∈ rows ↔ r ∈ rows') : (R.clean rows).Perm (R.clean rows') :=
  perm_of_mem (clean_nodup hR _) (clean_nodup hR _) fun r => by
    rw [mem_clean hR, mem_clean hR, h r]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun a s hs => a s ((h s).mpr hs), fun a s hs => a s ((h s).mp hs)⟩

/-! ## A whole chain -/

/-- The rows with the coefficient `c` at place `i`, without that place. -/
def pick (i : Nat) (c : Int) (rows : List Row) : List Row := (rows.filter fun r => decide (cAt r.1 i = c)).map fun r => (without i r.1, r.2)

theorem pick_cons {i : Nat} {c : Int} {r : Row} {rows : List Row} : pick i c (r :: rows) = if cAt r.1 i = c then (without i r.1, r.2) :: pick i c rows else pick i c rows := by
  unfold pick
  rw [List.filter_cons]
  by_cases h : cAt r.1 i = c
  · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by rw [decide_eq_false h]; exact Bool.false_ne_true)]

/-- **When step M29's elimination goes through, and what its parts are.** -/
theorem split_ok {i : Nat} : ∀ {rows : List Row} {j : Nat} {p : Parts}, split i j rows = .ok p ↔
    (∀ r ∈ rows, cAt r.1 i = 0 ∨ cAt r.1 i = -1 ∨ cAt r.1 i = 1) ∧ p = ⟨pick i 0 rows, pick i (-1) rows, pick i 1 rows⟩
  | [], _, _ => ⟨fun h => by cases h; exact ⟨nofun, rfl⟩, fun h => by rw [h.2]; rfl⟩
  | r :: rows, j, p => by
    have ih : ∀ {q}, split i (j + 1) rows = .ok q ↔ _ := split_ok (rows := rows) (j := j + 1)
    have go : ∀ {f : Parts → Parts}, (split i (j + 1) rows).map f = .ok p ↔
        (∀ r ∈ rows, cAt r.1 i = 0 ∨ cAt r.1 i = -1 ∨ cAt r.1 i = 1) ∧ p = f ⟨pick i 0 rows, pick i (-1) rows, pick i 1 rows⟩ := fun {f} => by
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := map_ok h
        have h := ih.mp hq
        exact ⟨h.1, congrArg f h.2⟩
      · rintro ⟨h, rfl⟩; rw [ih.mpr ⟨h, rfl⟩]; rfl
    unfold split
    dsimp only
    rw [List.forall_mem_cons, pick_cons, pick_cons, pick_cons]
    split
    · rename_i h0
      rw [go, ite_eq_right (by rw [h0]; decide), ite_eq_right (by rw [h0]; decide)]
      exact and_congr_left fun _ => ⟨fun h => ⟨.inl h0, h⟩, And.right⟩
    · rename_i h0
      split
      · rename_i h1
        rw [go, ite_eq_right (by rw [h1]; decide)]
        exact and_congr_left fun _ => ⟨fun h => ⟨.inr (.inl h1), h⟩, And.right⟩
      · rename_i h1
        split
        · rename_i h2
          rw [go]
          exact and_congr_left fun _ => ⟨fun h => ⟨.inr (.inr h2), h⟩, And.right⟩
        · rename_i h2
          exact ⟨nofun, fun h => absurd h.1.1 fun h => h.elim h0 fun h => h.elim h1 h2⟩

theorem pick_perm {i : Nat} {c : Int} (h : rows.Perm rows') : (pick i c rows).Perm (pick i c rows') := (h.filter _).map _

theorem split_perm {i j : Nat} {p : Parts} (h : rows.Perm rows') (hs : split i j rows = .ok p) :
    ∃ p', split i j rows' = .ok p' ∧ p.free.Perm p'.free ∧ p.lowers.Perm p'.lowers ∧ p.uppers.Perm p'.uppers := by
  obtain ⟨h1, rfl⟩ := split_ok.mp hs
  exact ⟨_, split_ok.mpr ⟨fun r hr => h1 r (h.mem_iff.mpr hr), rfl⟩, pick_perm h, pick_perm h, pick_perm h⟩

theorem pairs_perm {α β γ : Type} (f : α → β → γ) {xs xs' : List α} {ys ys' : List β} (hx : xs.Perm xs') (hy : ys.Perm ys') :
    (xs.flatMap fun x => ys.map (f x)).Perm (xs'.flatMap fun x => ys'.map (f x)) := by
  refine .trans ?_ (hx.flatMap_right _)
  clear hx
  induction xs with
  | nil => exact .nil
  | cons x xs ih => rw [List.flatMap_cons, List.flatMap_cons]; exact (hy.map _).append ih

theorem project_perm {p p' : Parts} (hf : p.free.Perm p'.free) (hl : p.lowers.Perm p'.lowers) (hu : p.uppers.Perm p'.uppers) : p.project.Perm p'.project :=
  (hf.append hu).append (pairs_perm meet hl hu)

theorem cleaner_perm (h : ∀ r, r ∈ rows.map norm ↔ r ∈ rows'.map norm) : (cleaner.clean rows).Perm (cleaner.clean rows') := clean_perm scaled_ordered h

theorem go_perm {limit : Nat} : ∀ {order names : List Nat} {after : Nat} {rows rows' : List Row} {r : (out : List Row) × Chain cleaner rows out}, rows.Perm rows' →
    go cleaner limit names order after rows = .ok r → ∃ r' : (out : List Row) × Chain cleaner rows' out, go cleaner limit names order after rows' = .ok r' ∧
      r'.2.counts = r.2.counts ∧ r'.1.Perm r.1
  | [], _, _, _, _, _, hp, h => by cases h; exact ⟨⟨_, .done⟩, rfl, rfl, hp.symm⟩
  | x :: order, names, after, rows, rows', r, hp, h => by
    unfold go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p hs
        split at h
        · rename_i hl
          split at h
          · cases h
          · rename_i r₁ hr
            cases h
            obtain ⟨p', h1, hf, hlo, hup⟩ := split_perm hp hs
            have hpr := project_perm hf hlo hup
            have he : leaves p' = leaves p := by rw [← M35Chain.project_length, ← M35Chain.project_length]; exact hpr.symm.length_eq
            have hc : (cleaner.clean p.project).Perm (cleaner.clean p'.project) := cleaner_perm fun r => (hpr.map norm).mem_iff
            obtain ⟨r', g1, g2, g3⟩ := go_perm hc hr
            refine ⟨⟨r'.1, .take _ p' h1 r'.2⟩, M52Norm.go_take hx h1 (he ▸ hl) g1, ?_, g3⟩
            show (leaves p', (cleaner.clean p'.project).length) :: r'.2.counts = (leaves p, (cleaner.clean p.project).length) :: r₁.2.counts
            rw [he, g2, hc.length_eq]
        · cases h
    · cases h

/-- **Whether an order comes to the end depends on the divided rows alone**, not on their order or on how often one is there. The numbers of rows after each link are
the same too, so the limit can't tell the two either, and the last rows are the same but for their order. -/
theorem run_same_rows {limit n : Nat} {order : List Nat} {r : M52Norm.Result cleaner rows} (h : ∀ r, r ∈ rows.map norm ↔ r ∈ rows'.map norm)
    (hr : run cleaner limit n order rows = .ok r) :
    ∃ r' : M52Norm.Result cleaner rows', run cleaner limit n order rows' = .ok r' ∧ r'.chain.counts = r.chain.counts ∧ r'.out.Perm r.out := by
  obtain ⟨r', h1, h2, h3⟩ := go_perm (cleaner_perm h) (M52Norm.go_of_run hr)
  exact ⟨⟨r'.1, r'.2⟩, by unfold run; rw [h1], h2, h3⟩

/-- **So positive factors don't matter**, for rows that have a coefficient other than 0. -/
theorem scale_same (f : Row → Nat) (hf : ∀ r ∈ rows, 0 < f r) (h0 : ∀ r ∈ rows, common r.1 ≠ 0) : (rows.map fun r => scale (f r) r).map norm = rows.map norm := by
  rw [List.map_map]
  exact List.map_congr_left fun r hr => M52Norm.norm_scale (hf r hr) (h0 r hr)

end Cleap.Bridge.M78Compare
