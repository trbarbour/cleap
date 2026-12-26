import Cleap.Bridge.M23Round

/-!
# Cleap.Bridge.M66Width: how large the numbers of a sum of rows can get, before it is made (step M66, an experiment)

doc/TASK-LEAN-AFTER-726.md M66; doc/reports/REPORT-M66.md. Step M23's rule `sum` adds up rows with multipliers. Its products and running sums can be much longer than
the row that comes out. Here their length is estimated from the lengths and signs of the factors and from the number of products. **No product is made for it.**

* `size`: the length of a number in bits. `prodSize`: an estimate for a product, from its factors. It is at most one too large (`prodSize_le`).
* `Load`: some products of one sign, by the estimate of the largest and their number. `Column`: the products for one unknown, or for the constants, by their sign.
* `loads`: the columns of a sum. It fails exactly where the sum does (`loads_error`).
* `formed`: every number that step M23's `total` makes, products and running sums. `formed_size`: **none is longer than the estimate**.
* `width_le`: the estimate passes the longest product by at most 1 and the length of the number of parts.
* `sumWithin`: the sum, or its estimate where that passes a limit. `checkWithin`: step M23's check for a derivation from outside, with that limit on every sum.
-/

namespace Cleap.Bridge.M66Width

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.AbsCases (lin2)

/-! ## Lengths -/

/-- The length in bits, 0 for 0. -/
def size (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1

theorem size_le {x w : Nat} : size x ≤ w ↔ x < 2 ^ w := by
  unfold size
  split
  · rename_i h; subst h; exact ⟨fun _ => Nat.two_pow_pos w, fun _ => Nat.zero_le _⟩
  · rename_i h; exact Nat.log2_lt h

theorem lt_size (x : Nat) : x < 2 ^ size x := size_le.mp (Nat.le_refl _)

/-- The least `e` with `x ≤ 2 ^ e`, so a power of two costs no extra bit. -/
def exponent (x : Nat) : Nat := size (x - 1)

theorem le_exponent (x : Nat) : x ≤ 2 ^ exponent x := by have := lt_size (x - 1); unfold exponent; omega

theorem size_mono {x y : Nat} (h : x ≤ y) : size x ≤ size y := size_le.mpr (Nat.lt_of_le_of_lt h (lt_size y))

theorem exponent_mono {x y : Nat} (h : x ≤ y) : exponent x ≤ exponent y := size_mono (by omega)

/-- An estimate for the length of `a * b`. The product isn't made. -/
def prodSize (a b : Nat) : Nat := if a = 0 ∨ b = 0 then 0 else min (exponent a + size b) (size a + exponent b)

theorem mul_lt_prodSize (a b : Nat) : a * b < 2 ^ prodSize a b := by
  unfold prodSize
  split
  · rename_i h
    have : a * b = 0 := Nat.mul_eq_zero.mpr h
    omega
  · rename_i h
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have h1 : a * b < 2 ^ (exponent a + size b) := by
      rw [Nat.pow_add]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_size b) ha) (Nat.mul_le_mul_right _ (le_exponent a))
    have h2 : a * b < 2 ^ (size a + exponent b) := by
      rw [Nat.pow_add]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_size a) hb) (Nat.mul_le_mul_left _ (le_exponent b))
    rcases Nat.le_total (exponent a + size b) (size a + exponent b) with h | h
    · rw [Nat.min_eq_left h]; exact h1
    · rw [Nat.min_eq_right h]; exact h2

theorem pow_le_of_lt_size {x e : Nat} (h : e < size x) : 2 ^ e ≤ x :=
  Nat.not_lt.mp fun hx => Nat.not_lt.mpr (size_le.mpr hx) h

/-- **The estimate for one product is at most one bit too large.** -/
theorem prodSize_le (a b : Nat) : prodSize a b ≤ size (a * b) + 1 := by
  unfold prodSize
  split
  · exact Nat.zero_le _
  · rename_i h
    have pos : ∀ {x : Nat}, 0 < x → 0 < size x := fun {x} hx => Nat.pos_of_ne_zero fun h0 => by
      have := lt_size x
      rw [h0] at this; omega
    have ha := pos (x := a) (by omega)
    have hb := pos (x := b) (by omega)
    refine Nat.le_trans (Nat.min_le_left ..) ?_
    have h1 : exponent a ≤ size a := size_mono (Nat.sub_le ..)
    have h2 := Nat.mul_le_mul (pow_le_of_lt_size (e := size a - 1) (x := a) (by omega)) (pow_le_of_lt_size (e := size b - 1) (x := b) (by omega))
    rw [← Nat.pow_add] at h2
    have h3 : ¬ size (a * b) ≤ size a - 1 + (size b - 1) := fun h => Nat.not_lt.mpr h2 (size_le.mp h)
    omega

/-! ## Products of one sign -/

/-- `count` numbers other than 0, none longer than `widest`. -/
structure Load where
  widest : Nat := 0
  count : Nat := 0
  deriving DecidableEq, Repr

def Load.bits (l : Load) : Nat := if l.count = 0 then 0 else l.widest + exponent l.count

def Load.more (l : Load) (w : Nat) : Load := ⟨max l.widest w, l.count + 1⟩

/-- The number `x` is a sum of that kind. Each of the `count` numbers leaves at least 1 to `2 ^ widest`. -/
def Load.Bounds (l : Load) (x : Nat) : Prop := x + l.count ≤ l.count * 2 ^ l.widest

theorem Load.Bounds.lt {l : Load} {x : Nat} (h : l.Bounds x) : size x ≤ l.bits := by
  unfold Load.Bounds at h
  unfold Load.bits
  rw [size_le]
  split
  · rename_i h0; rw [h0, Nat.zero_mul] at h; omega
  · have := Nat.mul_le_mul_right (2 ^ l.widest) (le_exponent l.count)
    rw [Nat.add_comm, Nat.pow_add]; omega

theorem Load.Bounds.more {l : Load} {x p w : Nat} (h : l.Bounds x) (hp : p < 2 ^ w) : (l.more w).Bounds (x + p) := by
  unfold Load.Bounds Load.more at *
  have h1 := Nat.mul_le_mul_left l.count (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left l.widest w))
  have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right l.widest w)
  dsimp only
  rw [Nat.succ_mul]; omega

theorem Load.bits_more (l : Load) (w : Nat) : l.bits ≤ (l.more w).bits ∧ w ≤ (l.more w).bits := by
  have h : (l.more w).bits = max l.widest w + exponent (l.count + 1) := ite_eq_right (Nat.succ_ne_zero _)
  rw [h]
  refine ⟨?_, Nat.le_trans (Nat.le_max_right l.widest w) (Nat.le_add_right ..)⟩
  unfold Load.bits
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add (Nat.le_max_left ..) (exponent_mono (Nat.le_succ _))

/-- `l` has no more and no longer numbers than these. -/
def Load.Within (l : Load) (w k : Nat) : Prop := l.widest ≤ w ∧ l.count ≤ k

theorem Load.Within.bits {l : Load} {w k : Nat} (h : l.Within w k) : l.bits ≤ w + exponent k := by
  have h1 := h.1
  have := exponent_mono h.2
  unfold Load.bits; split <;> omega

/-! ## Columns -/

/-- The products for one unknown: the positive ones and the negative ones. -/
structure Column where
  pos : Load := {}
  neg : Load := {}
  deriving DecidableEq, Repr

/-- The larger of the two sides. All running sums, in any order, lie between the negative side and the positive one. -/
def Column.bits (c : Column) : Nat := max c.pos.bits c.neg.bits

/-- One more product, `m * x`, by its sign and the lengths of its factors. -/
def Column.more (c : Column) (m x : Int) : Column :=
  if m = 0 ∨ x = 0 then c else
  let w := prodSize m.natAbs x.natAbs
  if (0 ≤ m) = (0 ≤ x) then { c with pos := c.pos.more w } else { c with neg := c.neg.more w }

def Column.Bounds (c : Column) (x : Int) : Prop := ∃ p q : Nat, c.pos.Bounds p ∧ c.neg.Bounds q ∧ x = p - q

theorem Column.Bounds.size {c : Column} {x : Int} (h : c.Bounds x) : size x.natAbs ≤ c.bits := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  have h1 : M66Width.size ((p : Int) - q).natAbs ≤ M66Width.size (max p q) := size_mono (by omega)
  have h2 := hp.lt
  have h3 := hq.lt
  unfold Column.bits
  rcases Nat.le_total p q with h | h
  · rw [Nat.max_eq_right h] at h1; omega
  · rw [Nat.max_eq_left h] at h1; omega

theorem Column.Bounds.more {c : Column} {x : Int} (h : c.Bounds x) (m y : Int) : (c.more m y).Bounds (m * y + 1 * x) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  have hw := mul_lt_prodSize m.natAbs y.natAbs
  rw [← Int.natAbs_mul] at hw
  unfold Column.more
  split
  · rename_i h0
    have : m * y = 0 := Int.mul_eq_zero.mpr h0
    exact ⟨p, q, hp, hq, by omega⟩
  · dsimp only
    split
    · rename_i hs
      have : 0 ≤ m * y := by
        by_cases hm : 0 ≤ m
        · exact Int.mul_nonneg hm (hs ▸ hm)
        · have hy : ¬ 0 ≤ y := hs ▸ hm
          exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact ⟨p + (m * y).natAbs, q, hp.more hw, hq, by omega⟩
    · rename_i hs
      have : m * y ≤ 0 := by
        by_cases hm : 0 ≤ m
        · have hy : ¬ 0 ≤ y := fun hy => hs (propext ⟨fun _ => hy, fun _ => hm⟩)
          exact Int.mul_nonpos_of_nonneg_of_nonpos hm (by omega)
        · have hy : 0 ≤ y := Int.not_lt.mp fun hy => hs (propext ⟨fun h => absurd h hm, fun h => absurd hy (Int.not_lt.mpr h)⟩)
          exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hy
      exact ⟨p, q + (m * y).natAbs, hp, hq.more hw, by omega⟩

theorem Column.bits_more (c : Column) (m x : Int) : c.bits ≤ (c.more m x).bits ∧ size (m * x).natAbs ≤ (c.more m x).bits := by
  have hw := size_le.mpr (mul_lt_prodSize m.natAbs x.natAbs)
  rw [← Int.natAbs_mul] at hw
  unfold Column.more
  split
  · rename_i h0
    have : m * x = 0 := Int.mul_eq_zero.mpr h0
    rw [this]; exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  · dsimp only
    unfold Column.bits
    split
    · obtain ⟨h1, h2⟩ := c.pos.bits_more (prodSize m.natAbs x.natAbs)
      exact ⟨Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left ..), Nat.le_max_right ..⟩, Nat.le_trans hw (Nat.le_trans h2 (Nat.le_max_left ..))⟩
    · obtain ⟨h1, h2⟩ := c.neg.bits_more (prodSize m.natAbs x.natAbs)
      exact ⟨Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans h1 (Nat.le_max_right ..)⟩, Nat.le_trans hw (Nat.le_trans h2 (Nat.le_max_right ..))⟩

def Column.Within (c : Column) (w k : Nat) : Prop := c.pos.Within w k ∧ c.neg.Within w k

theorem Column.Within.more {c : Column} {w k : Nat} (h : c.Within (w + 1) k) {m x : Int} (hx : size (m * x).natAbs ≤ w) : (c.more m x).Within (w + 1) (k + 1) := by
  have hp := prodSize_le m.natAbs x.natAbs
  rw [← Int.natAbs_mul] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold Column.more
  split
  · exact ⟨⟨h1, Nat.le_succ_of_le h2⟩, h3, Nat.le_succ_of_le h4⟩
  · dsimp only
    split
    · exact ⟨⟨by show max _ _ ≤ _; omega, Nat.succ_le_succ h2⟩, h3, Nat.le_succ_of_le h4⟩
    · exact ⟨⟨h1, Nat.le_succ_of_le h2⟩, by show max _ _ ≤ _; omega, Nat.succ_le_succ h4⟩

/-! ## The columns of a sum -/

/-- For each unknown, and for the constants. -/
structure Loads where
  coefficients : List Column
  constant : Column
  deriving DecidableEq, Repr

/-- A row more in the columns. Where the row is shorter, a column stays, so no estimate shrinks. -/
def moreAll (m : Int) : List Int → List Column → List Column
  | x :: xs, c :: cs => c.more m x :: moreAll m xs cs
  | _, cs => cs

/-- The columns of a sum, or step M23's reason why there is no sum. -/
def loads (n : Nat) (look : Src → Except Why Row) : List (Int × Src) → Except Why Loads
  | [] => .ok ⟨List.replicate n {}, {}⟩
  | (m, s) :: ps =>
    if m < 0 then .error (.negative m) else
    match look s, loads n look ps with
    | .ok r, .ok l => .ok ⟨moreAll m r.1 l.coefficients, l.constant.more m r.2⟩
    | .error w, _ | .ok _, .error w => .error w

def widest (cs : List Column) : Nat := cs.foldr (fun c w => max c.bits w) 0

/-- **The estimate for a whole sum**, in bits. -/
def Loads.bits (l : Loads) : Nat := max (widest l.coefficients) l.constant.bits

/-- **What step M23's `total` makes on its way**: the products, and the running sums with the last one among them. Nobody needs to run this but a test. -/
def formed (n : Nat) (look : Src → Except Why Row) : List (Int × Src) → List Int
  | [] => []
  | (m, s) :: ps => match look s, total n look ps with
    | .ok r, .ok t => (r.1.zip t.1).map (m * ·.1) ++ [m * r.2] ++ (plus m r t).1 ++ [(plus m r t).2] ++ formed n look ps
    | _, _ => []

/-- The columns bound the entries, one by one. There may be more columns than entries. -/
def BoundAll : List Column → List Int → Prop
  | _, [] => True
  | [], _ :: _ => False
  | c :: cs, x :: xs => c.Bounds x ∧ BoundAll cs xs

theorem boundAll_zeros : ∀ n : Nat, BoundAll (List.replicate n {}) (List.replicate n 0)
  | 0 => trivial
  | n + 1 => ⟨⟨0, 0, Nat.le_refl _, Nat.le_refl _, rfl⟩, boundAll_zeros n⟩

theorem BoundAll.more (m : Int) : ∀ (r : List Int) {cs : List Column} {xs : List Int}, BoundAll cs xs → BoundAll (moreAll m r cs) (lin2 m r 1 xs)
  | [], _, _, _ => by unfold lin2; rw [List.zipWith_nil_left]; unfold BoundAll; trivial
  | _ :: _, _, [], _ => by unfold lin2; rw [List.zipWith_nil_right]; unfold BoundAll; trivial
  | _ :: _, [], _ :: _, h => h.elim
  | y :: r, _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.more m y, BoundAll.more m r h2⟩

theorem BoundAll.size : ∀ {cs : List Column} {xs : List Int}, BoundAll cs xs → ∀ x ∈ xs, size x.natAbs ≤ widest cs
  | _, [], _, _, h => nomatch h
  | [], _ :: _, h, _, _ => h.elim
  | c :: cs, _ :: _, ⟨h1, h2⟩, x, hx => by
    show _ ≤ max c.bits (widest cs)
    cases hx with
    | head => exact Nat.le_trans h1.size (Nat.le_max_left ..)
    | tail _ hx => exact Nat.le_trans (h2.size x hx) (Nat.le_max_right ..)

theorem widest_more (m : Int) : ∀ (r : List Int) (cs : List Column), widest cs ≤ widest (moreAll m r cs)
  | [], _ => Nat.le_refl _
  | _ :: _, [] => Nat.le_refl _
  | y :: r, c :: cs => by
    show max c.bits (widest cs) ≤ max (c.more m y).bits (widest (moreAll m r cs))
    have := (c.bits_more m y).1
    have := widest_more m r cs
    omega

theorem products_size (m : Int) : ∀ (r xs : List Int) (cs : List Column), BoundAll cs xs →
    ∀ x ∈ (r.zip xs).map (m * ·.1), size x.natAbs ≤ widest (moreAll m r cs)
  | [], _, _, _, _, h => by rw [List.zip_nil_left] at h; cases h
  | _ :: _, [], _, _, _, h => by rw [List.zip_nil_right] at h; cases h
  | _ :: _, _ :: _, [], hb, _, _ => hb.elim
  | y :: r, _ :: xs, c :: cs, ⟨_, hb⟩, x, h => by
    show _ ≤ max (c.more m y).bits (widest (moreAll m r cs))
    cases h with
    | head => exact Nat.le_trans (c.bits_more m y).2 (Nat.le_max_left ..)
    | tail _ h => exact Nat.le_trans (products_size m r xs cs hb x h) (Nat.le_max_right ..)

section Sum

variable {n : Nat} {look : Src → Except Why Row}

/-- **There are columns exactly where there is a sum**, and otherwise the reason is the same. The columns bound the sum. -/
theorem loads_total : ∀ ps : List (Int × Src),
    (∃ r l, total n look ps = .ok r ∧ loads n look ps = .ok l ∧ BoundAll l.coefficients r.1 ∧ l.constant.Bounds r.2) ∨
    (∃ w, total n look ps = .error w ∧ loads n look ps = .error w)
  | [] => .inl ⟨_, _, rfl, rfl, boundAll_zeros n, 0, 0, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | (m, s) :: ps => by
    rw [total, loads]
    split
    · exact .inr ⟨_, rfl, rfl⟩
    · cases look s with
      | error w => exact .inr ⟨w, rfl, rfl⟩
      | ok r =>
        rcases loads_total ps with ⟨t, l, h1, h2, h3, h4⟩ | ⟨w, h1, h2⟩
        · rw [h1, h2]
          refine .inl ⟨_, _, rfl, rfl, h3.more m r.1, ?_⟩
          have := h4.more m r.2
          rwa [Int.one_mul] at this
        · rw [h1, h2]; exact .inr ⟨w, rfl, rfl⟩

theorem loads_error {ps : List (Int × Src)} {w : Why} : loads n look ps = .error w ↔ total n look ps = .error w := by
  rcases loads_total (n := n) (look := look) ps with ⟨r, l, h1, h2, -⟩ | ⟨w', h1, h2⟩
  · rw [h1, h2]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · rw [h1, h2]; exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- **No number on the way to the sum is longer than the estimate**: no product, no running sum, and so not the sum either. -/
theorem formed_size : ∀ {ps : List (Int × Src)} {l : Loads}, loads n look ps = .ok l → ∀ x ∈ formed n look ps, size x.natAbs ≤ l.bits
  | [], _, _, _, h => nomatch h
  | (m, s) :: ps, l, hl, x, hx => by
    rw [loads] at hl
    rw [formed] at hx
    split at hl
    · cases hl
    · cases hs : look s with
      | error w => rw [hs] at hl; cases hl
      | ok r =>
        rcases loads_total (n := n) (look := look) ps with ⟨t, l', h1, h2, h3, h4⟩ | ⟨w, h1, h2⟩
        · rw [hs, h2] at hl
          rw [hs, h1] at hx
          cases hl
          have hk := h4.more m r.2
          rw [Int.one_mul] at hk
          have ih := formed_size h2 x
          show _ ≤ max (widest (moreAll m r.1 l'.coefficients)) (l'.constant.more m r.2).bits
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (((h | h) | h) | h) | h
          · exact Nat.le_trans (products_size m r.1 t.1 _ h3 x h) (Nat.le_max_left ..)
          · subst h; exact Nat.le_trans (l'.constant.bits_more m r.2).2 (Nat.le_max_right ..)
          · exact Nat.le_trans ((h3.more m r.1).size x h) (Nat.le_max_left ..)
          · subst h; exact Nat.le_trans hk.size (Nat.le_max_right ..)
          · have h5 := ih h
            have h6 := widest_more m r.1 l'.coefficients
            have h7 := (l'.constant.bits_more m r.2).1
            unfold Loads.bits at h5
            omega
        · rw [hs, h2] at hl; cases hl

/-- The row that comes out. -/
theorem total_size {ps : List (Int × Src)} {l : Loads} {r : Row} (hl : loads n look ps = .ok l) (hr : total n look ps = .ok r) :
    (∀ c ∈ r.1, size c.natAbs ≤ l.bits) ∧ size r.2.natAbs ≤ l.bits := by
  rcases loads_total (n := n) (look := look) ps with ⟨r', l', h1, h2, h3, h4⟩ | ⟨w, h1, h2⟩
  · rw [h1] at hr; rw [h2] at hl; cases hr; cases hl
    exact ⟨fun c hc => Nat.le_trans (h3.size c hc) (Nat.le_max_left ..), Nat.le_trans h4.size (Nat.le_max_right ..)⟩
  · rw [h2] at hl; cases hl

/-! ## The estimate isn't far off -/

theorem within_more {w k : Nat} {m : Int} : ∀ {r : List Int} {cs : List Column}, (∀ x ∈ r, size (m * x).natAbs ≤ w) → (∀ c ∈ cs, c.Within (w + 1) k) →
    ∀ c ∈ moreAll m r cs, c.Within (w + 1) (k + 1)
  | [], _, _, h, c, hc => ⟨⟨(h c hc).1.1, Nat.le_succ_of_le (h c hc).1.2⟩, (h c hc).2.1, Nat.le_succ_of_le (h c hc).2.2⟩
  | _ :: _, [], _, _, _, hc => nomatch hc
  | y :: r, c' :: cs, hr, h, c, hc => by
    cases hc with
    | head => exact (h c' (.head _)).more (hr y (.head _))
    | tail _ hc => exact within_more (fun x hx => hr x (.tail _ hx)) (fun c hc => h c (.tail _ hc)) c hc

theorem widest_le {b : Nat} : ∀ {cs : List Column}, (∀ c ∈ cs, c.bits ≤ b) → widest cs ≤ b
  | [], _ => Nat.zero_le _
  | c :: _, h => Nat.max_le.mpr ⟨h c (.head _), widest_le fun c hc => h c (.tail _ hc)⟩

/-- **The estimate passes the longest product by at most 1 and the length of the number of parts.** So a sum is refused only if one of its products is
nearly as long as the limit. -/
theorem width_le {w : Nat} {ps : List (Int × Src)} {l : Loads} (hl : loads n look ps = .ok l)
    (h : ∀ m s r, (m, s) ∈ ps → look s = .ok r → (∀ c ∈ r.1, size (m * c).natAbs ≤ w) ∧ size (m * r.2).natAbs ≤ w) :
    l.bits ≤ w + 1 + exponent ps.length := by
  have key : ∀ (ps : List (Int × Src)) {l : Loads}, loads n look ps = .ok l →
      (∀ m s r, (m, s) ∈ ps → look s = .ok r → (∀ c ∈ r.1, size (m * c).natAbs ≤ w) ∧ size (m * r.2).natAbs ≤ w) →
      (∀ c ∈ l.coefficients, c.Within (w + 1) ps.length) ∧ l.constant.Within (w + 1) ps.length := by
    intro ps
    induction ps with
    | nil =>
      intro l hl _
      cases hl
      have h0 : ({} : Column).Within (w + 1) 0 := ⟨⟨Nat.zero_le _, Nat.le_refl _⟩, Nat.zero_le _, Nat.le_refl _⟩
      exact ⟨fun c hc => by rw [List.eq_of_mem_replicate hc]; exact h0, h0⟩
    | cons p ps ih =>
      obtain ⟨m, s⟩ := p
      intro l hl h
      rw [loads] at hl
      split at hl
      · cases hl
      · split at hl
        · rename_i r l' hs hl'
          cases hl
          have hr := h m s r (.head _) hs
          have := ih hl' fun m s r hp => h m s r (.tail _ hp)
          exact ⟨within_more hr.1 this.1, this.2.more hr.2⟩
        · cases hl
        · cases hl
  have := key ps hl h
  exact Nat.max_le.mpr ⟨widest_le fun c hc => Nat.max_le.mpr ⟨(this.1 c hc).1.bits, (this.1 c hc).2.bits⟩, Nat.max_le.mpr ⟨this.2.1.bits, this.2.2.bits⟩⟩

/-! ## A sum with a limit -/

/-- What was asked for, or the estimate that passes the limit. **The second says nothing about the rows.** -/
inductive Within (α : Type) where
  | made (a : α)
  | wide (bits : Nat)
  deriving DecidableEq, Repr

/-- The sum of step M23, if no number on the way to it can be longer than `limit`. -/
def sumWithin (limit n : Nat) (look : Src → Except Why Row) (ps : List (Int × Src)) : Within (Except Why Row) :=
  match loads n look ps with
  | .error w => .made (.error w)
  | .ok l => if l.bits ≤ limit then .made (total n look ps) else .wide l.bits

/-- **A sum that is made is the original one**, and nothing on the way was longer than the limit. -/
theorem sumWithin_made {limit : Nat} {ps : List (Int × Src)} {a : Except Why Row} (h : sumWithin limit n look ps = .made a) :
    a = total n look ps ∧ ∀ r, a = .ok r → ∀ x ∈ formed n look ps, size x.natAbs ≤ limit := by
  unfold sumWithin at h
  split at h
  · rename_i w hl
    cases h
    exact ⟨(loads_error.mp hl).symm, nofun⟩
  · rename_i l hl
    split at h
    · rename_i hb
      cases h
      exact ⟨rfl, fun _ _ x hx => Nat.le_trans (formed_size hl x hx) hb⟩
    · cases h

/-- A wide sum has rows and no other fault, and the estimate that is reported passes the limit. -/
theorem sumWithin_wide {limit b : Nat} {ps : List (Int × Src)} (h : sumWithin limit n look ps = .wide b) :
    limit < b ∧ (∃ r, total n look ps = .ok r) ∧ ∀ more, b ≤ more → sumWithin more n look ps = .made (total n look ps) := by
  unfold sumWithin at h
  split at h
  · cases h
  · rename_i l hl
    split at h
    · cases h
    · rename_i hb
      cases h
      refine ⟨Nat.not_le.mp hb, ?_, fun more hm => ?_⟩
      · rcases loads_total (n := n) (look := look) ps with ⟨r, -, h1, -⟩ | ⟨w, -, h2⟩
        · exact ⟨r, h1⟩
        · rw [h2] at hl; cases hl
      · unfold sumWithin; rw [hl]; exact ite_eq_left hm

end Sum

/-! ## Step M23's check with a limit -/

/-- A line of a derivation from outside. A division makes no number longer than the row has. -/
def deriveWithin (limit n : Nat) (look : Src → Except Why Row) : Rule → Within (Except Why Row)
  | .sum ps => sumWithin limit n look ps
  | .div d s => .made (derive n look (.div d s))

def firstWrongWithin (limit n : Nat) (gs : List Con) (all : List Line) : Nat → List Line → Within (Option Refused)
  | _, [] => .made none
  | i, l :: ls => match deriveWithin limit n (find n gs all i) l.how with
    | .wide b => .wide b
    | .made (.error w) => .made (some (.line i w))
    | .made (.ok r) => if r = l.says then firstWrongWithin limit n gs all (i + 1) ls else .made (some (.line i (.differs r)))

/-- **The check of a supplied derivation that makes no long sum.** It says what step M23's check says, or that a sum was too wide for it. -/
def checkWithin (limit n : Nat) (gs : List Con) (D : Derivation) : Within (Option Refused) :=
  match firstWrongWithin limit n gs D.lines 0 D.lines with
  | .wide b => .wide b
  | .made (some r) => .made (some r)
  | .made none => .made (match find n gs D.lines D.lines.length D.last with
    | .error w => some (.last w)
    | .ok r => (ends r).map .last)

theorem deriveWithin_made {limit n : Nat} {look : Src → Except Why Row} {R : Rule} {a : Except Why Row} (h : deriveWithin limit n look R = .made a) :
    a = derive n look R := by
  cases R with
  | sum ps => exact (sumWithin_made h).1
  | div d s => cases h; rfl

theorem firstWrongWithin_made {limit n : Nat} {gs : List Con} {all : List Line} : ∀ {ls : List Line} {i : Nat} {a : Option Refused},
    firstWrongWithin limit n gs all i ls = .made a → a = firstWrong n gs all i ls
  | [], _, _, h => by cases h; rfl
  | l :: ls, i, a, h => by
    unfold firstWrongWithin at h
    unfold firstWrong wrong
    split at h
    · cases h
    · rename_i hd
      cases h
      rw [← deriveWithin_made hd]
    · rename_i r hd
      rw [← deriveWithin_made hd]
      dsimp only
      split at h
      · rename_i hr
        rw [ite_eq_left hr]; exact firstWrongWithin_made h
      · rename_i hr
        cases h
        rw [ite_eq_right hr]

/-- **An answer is that of step M23's check**, so an accepted derivation leaves no solution (`check_sound`). -/
theorem checkWithin_made {limit n : Nat} {gs : List Con} {D : Derivation} {a : Option Refused} (h : checkWithin limit n gs D = .made a) : a = check n gs D := by
  unfold checkWithin at h
  unfold check
  split at h
  · cases h
  · rename_i r hf
    cases h
    rw [← firstWrongWithin_made hf]
  · rename_i hf
    cases h
    rw [← firstWrongWithin_made hf]
    rfl

theorem checkWithin_sound {limit n : Nat} {gs : List Con} {D : Derivation} (h : checkWithin limit n gs D = .made none) (y : List Nat) : ¬ Sol gs y :=
  check_sound (checkWithin_made h).symm

end Cleap.Bridge.M66Width
