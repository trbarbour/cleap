import Cleap.Bridge.M57Bits
import Cleap.Bridge.M87Exact

/-!
# Cleap.Bridge.M96Gate: exact checks before a pivot, and what its quotients can be (step M96, an experiment)

doc/TASK-LEAN-AFTER-867.md M96; doc/reports/REPORT-M96.md. Step M57 bounds the products of a pivot from lengths alone. Its bound can be up to two digits too
long, so a step can be refused although all its numbers are within the limit. Here is a check that refuses no such step, and never makes a longer number itself.

* `under`: whether a product is within the limit, from one division and without the product. `apart`: the same for a difference.
* `precise`, `precise_iff`: whether **every** number that an operation makes is within the limit. `making_fits`, `share_fits`, `look_fits`: the check makes only such numbers.
* `gate`, `gate_iff`: step M57's bound first, and `precise` only if that refuses. `gate_close`: what is gained is at most two digits.
* `quotient_fits`, `after_size`: a separate bound for the new table. The quotients are shorter than the differences by the length of the denominator,
  because step M87's divisions are exact.
* `products_twice`, `differences_twice`: if a table and the next one are within `d` digits, then everything in between is within `2 · d`.

**Nothing here is trusted**, and no rule, table or command reads this module. No result of step M95 is used.
-/

namespace Cleap.Bridge.M96Gate

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits hiding find seek seekValue seek_excl seekValue_excl seek_result find_same find_more
open Cleap.Bridge.M87Exact (Good zip_getD)

/-! ## One product, one difference -/

/-- The largest number with so many digits. -/
def top : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * (2 ^ k - 1) + 1

theorem top_eq : ∀ lim, top lim = 2 ^ lim - 1
  | 0 => rfl
  | k + 1 => by
    have := Nat.two_pow_pos k
    show 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1
    rw [Nat.pow_succ]; omega

theorem le_top {z : Int} {lim : Nat} : z.natAbs ≤ top lim ↔ len z ≤ lim := by
  have := Nat.two_pow_pos lim
  rw [len_le, top_eq]
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- What `top` makes on its way. `2 ^ lim` itself has a digit too many, so it isn't among them. -/
def making : Nat → List Nat
  | 0 => [0]
  | k + 1 => [2 ^ k, 2 ^ k - 1, 2 * (2 ^ k - 1), top (k + 1)]

theorem making_fits : ∀ lim, ∀ z ∈ making lim, len z ≤ lim
  | 0, z, h => by rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | k + 1, z, h => by
    have pos := Nat.two_pow_pos k
    refine le_top.mp ?_
    rw [Int.natAbs_natCast, top_eq, Nat.pow_succ]
    simp only [making, top, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega

/-- **Whether `x · a` is at most `T`**, for numbers of 0 or more. The product isn't made. `share` is `T / a`, which one row needs only once. -/
def under (share a x : Nat) : Bool := a == 0 || decide (x ≤ share)

theorem under_iff {T a x : Nat} : under (T / a) a x = true ↔ x * a ≤ T := by
  unfold under
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff]
  constructor
  · rintro (rfl | h)
    · exact Nat.zero_le _
    · by_cases ha : a = 0
      · rw [ha]; exact Nat.zero_le _
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha)).mp h
  · intro h
    by_cases ha : a = 0
    · exact .inl ha
    · exact .inr ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha)).mpr h)

/-- **Whether `X - Y` is at most `T`**, if `X` and `Y` are. With one sign it always is. -/
def apart (T : Nat) (X Y : Int) : Bool := decide (0 ≤ X) == decide (0 ≤ Y) || decide (X.natAbs ≤ T - Y.natAbs)

theorem apart_iff {T : Nat} {X Y : Int} (hX : X.natAbs ≤ T) (hY : Y.natAbs ≤ T) : apart T X Y = true ↔ (X - Y).natAbs ≤ T := by
  have neg {Z : Int} (h : Z < 0) : decide (0 ≤ Z) = false := decide_eq_false (Int.not_le.mpr h)
  unfold apart
  rcases Int.lt_or_le X 0 with k | k <;> rcases Int.lt_or_le Y 0 with l | l
  · rw [neg k, neg l]; exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [neg k, decide_eq_true l]; exact decide_eq_true_iff.trans ⟨fun h => by omega, fun h => by omega⟩
  · rw [decide_eq_true k, neg l]; exact decide_eq_true_iff.trans ⟨fun h => by omega, fun h => by omega⟩
  · rw [decide_eq_true k, decide_eq_true l]; exact ⟨fun _ => by omega, fun _ => rfl⟩

/-! ## The precise check -/

/-- The two products of one place, and their difference. `A` and `B` are `T / |a|` and `T / |b|`. -/
def cellOk (T A B : Nat) (a b x y : Int) : Bool :=
  under A a.natAbs x.natAbs && under B b.natAbs y.natAbs && apart T (x * a) (b * y)

/-- What `cellOk` makes on its way: a product only once it is known to fit, what the difference has to be compared with, and the difference if it fits. -/
def look (T A B : Nat) (a b x y : Int) : List Int :=
  if under A a.natAbs x.natAbs then
    x * a :: if under B b.natAbs y.natAbs then b * y :: (T - (b * y).natAbs : Nat) :: if apart T (x * a) (b * y) then [x * a - b * y] else [] else []
  else []

theorem cell_iff {lim : Nat} {den a b x y : Int} :
    cellOk (top lim) (top lim / a.natAbs) (top lim / b.natAbs) a b x y = true ↔ ∀ z ∈ cell den a b x y, len z ≤ lim := by
  have e1 : x.natAbs * a.natAbs = (x * a).natAbs := (Int.natAbs_mul x a).symm
  have e2 : y.natAbs * b.natAbs = (b * y).natAbs := by rw [Int.natAbs_mul, Nat.mul_comm]
  unfold cellOk
  rw [Bool.and_eq_true, Bool.and_eq_true, under_iff, under_iff, e1, e2]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ z hz
    have h3 := le_top.mp ((apart_iff h1 h2).mp h3)
    cases hz with
    | head => exact le_top.mp h1
    | tail _ hz => cases hz with
      | head => exact le_top.mp h2
      | tail _ hz => cases hz with
        | head => exact h3
        | tail _ hz => cases hz with
          | head => exact Nat.le_trans (len_div ..) h3
          | tail _ hz => cases hz
  · intro h
    have h1 := le_top.mpr (h _ (.head _))
    have h2 := le_top.mpr (h _ (.tail _ (.head _)))
    exact ⟨⟨h1, h2⟩, (apart_iff h1 h2).mpr (le_top.mpr (h _ (.tail _ (.tail _ (.head _)))))⟩

/-- The threshold and its shares, `T / |a|` and `T / |b|`. They are made once for a pivot and once for a row. -/
theorem share_fits (lim a : Nat) : len (top lim / a : Nat) ≤ lim := le_top.mp (Nat.div_le_self ..)

/-- **The check makes no number above the limit**, whether it allows the place or not. The threshold is `making_fits`, and its shares are `share_fits`. -/
theorem look_fits {lim : Nat} {a b x y : Int} : ∀ z ∈ look (top lim) (top lim / a.natAbs) (top lim / b.natAbs) a b x y, len z ≤ lim := by
  have e1 : x.natAbs * a.natAbs = (x * a).natAbs := (Int.natAbs_mul x a).symm
  have e2 : y.natAbs * b.natAbs = (b * y).natAbs := by rw [Int.natAbs_mul, Nat.mul_comm]
  intro z hz
  unfold look at hz
  split at hz
  · next h1 =>
    rw [under_iff, e1] at h1
    cases hz with
    | head => exact le_top.mp h1
    | tail _ hz =>
      split at hz
      · next h2 =>
        rw [under_iff, e2] at h2
        cases hz with
        | head => exact le_top.mp h2
        | tail _ hz => cases hz with
          | head => exact le_top.mp (Nat.sub_le ..)
          | tail _ hz =>
            split at hz
            · next h3 =>
              rw [List.mem_singleton.mp hz]; exact le_top.mp ((apart_iff h1 h2).mp h3)
            · cases hz
      · cases hz
  · cases hz

/-- The largest absolute value. -/
def largest (zs : List Int) : Nat := zs.foldl (fun m z => max m z.natAbs) 0

/-- **Whether every number of an operation is within the limit.** For a pivot this looks at the pairs that `Tab.pivot` multiplies, and not at the longest of a row. -/
def precise (lim : Nat) : Op → Bool
  | .pivot t p q =>
    let T := top lim
    let a := p.entries.getD q 0
    let A := T / a.natAbs
    (others t p).all fun r =>
      let b := r.entries.getD q 0
      let B := T / b.natAbs
      ((r.const, p.const) :: r.entries.zip p.entries).all fun (x, y) => cellOk T A B a b x y
  | .ratio t q =>
    let x := largest ((leaving t q).map (·.const))
    let a := largest ((leaving t q).map (·.entries.getD q 0))
    under (top lim / a) a x

theorem largest_le {zs : List Int} {k : Nat} : largest zs ≤ k ↔ ∀ z ∈ zs, z.natAbs ≤ k :=
  foldl_max_le.trans ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩

theorem largest_mem {zs : List Int} (h : largest zs ≠ 0) : ∃ z ∈ zs, z.natAbs = largest zs :=
  (foldl_max_mem (zs := zs) (m := 0)).resolve_left h

/-- **The precise check is precise**, on every table, also on one with rows of different lengths. -/
theorem precise_iff {lim : Nat} : ∀ {op : Op}, precise lim op = true ↔ ∀ z ∈ op.touched, len z ≤ lim
  | .pivot t p q => by
    show (List.all (others t p) _) = true ↔ _
    rw [List.all_eq_true]
    constructor
    · intro h z hz
      obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨xy, hxy, hz⟩ := List.mem_flatMap.mp hz
      exact cell_iff.mp (List.all_eq_true.mp (h r hr) xy hxy) z hz
    · intro h r hr
      refine List.all_eq_true.mpr fun xy hxy => (cell_iff (den := t.den)).mpr fun z hz => ?_
      exact h z (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨xy, hxy, hz⟩⟩)
  | .ratio t q => by
    show under _ _ _ = true ↔ _
    rw [under_iff]
    constructor
    · intro h z hz
      obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      refine le_top.mp (Nat.le_trans ?_ h)
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (largest_le.mp (Nat.le_refl _) _ (List.mem_map_of_mem hr))
        (largest_le.mp (Nat.le_refl _) _ (List.mem_map_of_mem (f := (·.entries.getD q 0)) hb))
    · intro h
      by_cases h1 : largest ((leaving t q).map (·.const)) = 0
      · rw [h1, Nat.zero_mul]; exact Nat.zero_le _
      by_cases h2 : largest ((leaving t q).map (·.entries.getD q 0)) = 0
      · rw [h2]; exact Nat.zero_le _
      obtain ⟨x, hx, e1⟩ := largest_mem h1
      obtain ⟨a, ha, e2⟩ := largest_mem h2
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [← e1, ← e2, ← Int.natAbs_mul]
      exact le_top.mpr (h _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨b, hb, rfl⟩⟩))

/-! ## The gate -/

/-- **Step M57's bound, and only where that refuses, the precise check.** -/
def gate (lim : Nat) (op : Op) : Bool := decide (op.need ≤ lim) || precise lim op

/-- It allows exactly the operations whose numbers are all within the limit. So it allows whatever step M57 allows. -/
theorem gate_iff {lim : Nat} {op : Op} : gate lim op = true ↔ ∀ z ∈ op.touched, len z ≤ lim := by
  unfold gate
  rw [Bool.or_eq_true, decide_eq_true_iff, precise_iff]
  exact ⟨fun h => h.elim (fun h z hz => Nat.le_trans (need_fits op z hz) h) id, .inr⟩

/-- **A pivot behind the gate.** -/
def pivot? (lim : Nat) (t : Tab) (p : Eqn) (q : Nat) : Option Tab :=
  if p.entries.getD q 0 = 0 then none else if gate lim (.pivot t p q) then some (t.pivot p q) else none

/-- **Agreement**: what comes out is step M30's table, and then every number on the way was within the limit. -/
theorem pivot_agrees {lim : Nat} {t u : Tab} {p : Eqn} {q : Nat} :
    pivot? lim t p q = some u ↔ p.entries.getD q 0 ≠ 0 ∧ (∀ z ∈ (Op.pivot t p q).touched, len z ≤ lim) ∧ t.pivot p q = u := by
  unfold pivot?
  constructor
  · intro h
    split at h
    · cases h
    · next ha =>
      split at h
      · next hg => exact ⟨ha, gate_iff.mp hg, Option.some.inj h⟩
      · cases h
  · rintro ⟨ha, hg, rfl⟩
    rw [ite_eq_right ha, ite_eq_left (gate_iff.mpr hg)]

/-- **The gain is small.** If step M57 refuses a pivot that is within the limit after all, then its bound is over the limit by one digit or two. -/
theorem gate_close {lim : Nat} {t : Tab} {p : Eqn} {q : Nat} (w : Wide t) (hp : p ∈ t.eqns) (h : gate lim (.pivot t p q) = true) :
    (Op.pivot t p q).need ≤ lim + 2 := by
  by_cases h0 : (Op.pivot t p q).need = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨z, hz, k⟩ := need_tight w hp h0
    exact Nat.le_trans k (Nat.add_le_add_right (gate_iff.mp h z hz) 2)

/-! ## Quotients -/

/-- **An exact quotient is shorter than the number divided**, by all digits of the divisor but one. -/
theorem quotient_fits {num den : Int} {k : Nat} (hd : den ≠ 0) (h : den ∣ num) (hk : len num ≤ k) : len (num / den) ≤ k + 1 - len den := by
  have h1 := times_len (num / den) den
  rw [Int.ediv_mul_cancel h] at h1
  have h2 : len den ≠ 0 := fun e => hd (len_zero.mp e)
  unfold times at h1
  split at h1
  · next h => rcases h with h | h <;> omega
  · omega

/-- The bound for the new table: from lengths alone, and before the step. -/
def after (t : Tab) (p : Eqn) (q : Nat) : Nat := max (Tab.size t) ((Op.pivot t p q).need + 1 - len t.den)

/-- What `Tab.pivot` puts into a table, but for the sign. -/
theorem pivot_numbers {t : Tab} {p : Eqn} {q : Nat} (hp : p ∈ t.eqns) {z : Int} (hz : z ∈ Tab.all (t.pivot p q)) :
    (∃ y ∈ Tab.all t, len z ≤ len y) ∨ z = 0 ∨ ∃ r ∈ others t p, ∃ xy ∈ (numbers r).zip (numbers p),
      len z = len ((xy.1 * p.entries.getD q 0 - r.entries.getD q 0 * xy.2) / t.den) := by
  have entry {r : Eqn} (hr : r ∈ t.eqns) : (∃ y ∈ Tab.all t, len (r.entries.getD q 0) ≤ len y) ∨ r.entries.getD q 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : r.entries[q]? with
    | none => exact .inr rfl
    | some z => exact .inl ⟨z, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ (List.mem_of_getElem? h)⟩), Nat.le_refl _⟩
  have old {r : Eqn} (hr : r ∈ t.eqns) {z : Int} (hz : z ∈ numbers r) : z ∈ Tab.all t := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩)
  have sg : (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = 1 ∨ (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = -1 := by
    split
    · exact .inr rfl
    · exact .inl rfl
  have null {s z : Int} (h : z = 0) : s * z = 0 := by rw [h, Int.mul_zero]
  unfold Tab.all Tab.pivot at hz
  dsimp only at hz
  generalize (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = s at hz sg
  rcases List.mem_cons.mp hz with rfl | hz
  · rcases entry hp with ⟨y, hy, h⟩ | h
    · exact .inl ⟨y, hy, by rw [len_sign sg]; exact h⟩
    · exact .inr (.inl (null h))
  · obtain ⟨r', hr', hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨r, hr, e⟩ := List.mem_map.mp hr'
    split at e
    · subst e
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inl ⟨_, old hp (.head _), by rw [len_sign sg]; exact Nat.le_refl _⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact .inl ⟨_, old hp (.tail _ hy), by rw [len_sign sg]; exact Nat.le_refl _⟩
        · exact .inl ⟨_, .head _, by rw [len_sign sg]; exact Nat.le_refl _⟩
    · next ho =>
      have hm : r ∈ others t p := List.mem_filter.mpr ⟨hr, decide_eq_true ho⟩
      subst e
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inr (.inr ⟨r, hm, _, .head _, len_sign sg⟩)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · rw [← List.map_uncurry_zip_eq_zipWith] at hy
          obtain ⟨xw, hxw, rfl⟩ := List.mem_map.mp hy
          exact .inr (.inr ⟨r, hm, xw, .tail _ hxw, len_sign sg⟩)
        · have e : len (s * -r.entries.getD q 0) = len (r.entries.getD q 0) := by rw [len_sign sg, len, Int.natAbs_neg, ← len]
          rcases entry hr with ⟨y, hy, h⟩ | h
          · exact .inl ⟨y, hy, by rw [e]; exact h⟩
          · exact .inr (.inl (null (by rw [h]; rfl)))

/-- **The new table is within its own bound**, if the divisions are exact. That bound is shorter than step M57's by the length of the denominator, but for one digit. -/
theorem after_size {t : Tab} (g : Good t) {p : Eqn} (hp : p ∈ t.eqns) (q : Nat) : Tab.size (t.pivot p q) ≤ after t p q := by
  refine longest_le.mpr fun z hz => ?_
  rcases pivot_numbers hp hz with ⟨y, hy, h⟩ | rfl | ⟨r, hr, xy, hxy, h⟩
  · exact Nat.le_trans (Nat.le_trans h (le_longest hy)) (Nat.le_max_left ..)
  · exact Nat.zero_le _
  · rw [h]
    refine Nat.le_trans (quotient_fits (Int.ne_of_gt g.pos) (g.exact hp (List.mem_filter.mp hr).1 q xy hxy) (need_fits (.pivot t p q) _ ?_)) (Nat.le_max_right ..)
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨xy, hxy, .tail _ (.tail _ (.head _))⟩⟩

/-! ## Twice the length is enough -/

theorem entry_size {t : Tab} {r : Eqn} (hr : r ∈ t.eqns) (q : Nat) : len (r.entries.getD q 0) ≤ Tab.size t := by
  rw [List.getD_eq_getElem?_getD]
  cases h : r.entries[q]? with
  | none => exact Nat.zero_le _
  | some z => exact le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ (List.mem_of_getElem? h)⟩))

theorem times_twice {u v d : Nat} (hu : u ≤ d) (hv : v ≤ d) : times u v ≤ 2 * d := by unfold times; split <;> omega

/-- **The products**, from the length of the table before. -/
theorem products_twice {t : Tab} {p r : Eqn} (hp : p ∈ t.eqns) (hr : r ∈ t.eqns) (q : Nat) {xy : Int × Int} (h : xy ∈ (numbers r).zip (numbers p)) :
    len (xy.1 * p.entries.getD q 0) ≤ 2 * Tab.size t ∧ len (r.entries.getD q 0 * xy.2) ≤ 2 * Tab.size t := by
  have old {r : Eqn} (hr : r ∈ t.eqns) {z : Int} (hz : z ∈ numbers r) : len z ≤ Tab.size t :=
    le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩))
  exact ⟨Nat.le_trans (len_mul ..) (times_twice (old hr (List.of_mem_zip h).1) (entry_size hp q)),
    Nat.le_trans (len_mul ..) (times_twice (entry_size hr q) (old hp (List.of_mem_zip h).2))⟩

/-- **A difference is a number of the next table times the denominator.** So it is within the two lengths together, even where the products nearly cancel. -/
theorem differences_twice {t : Tab} (g : Good t) {p r : Eqn} (hp : p ∈ t.eqns) (hr : r ∈ others t p) (q : Nat) {xy : Int × Int} (h : xy ∈ (numbers r).zip (numbers p)) :
    len (xy.1 * p.entries.getD q 0 - r.entries.getD q 0 * xy.2) ≤ len t.den + Tab.size (t.pivot p q) := by
  have hr' := (List.mem_filter.mp hr).1
  have ho : ¬ r.owner = p.owner := of_decide_eq_true (List.mem_filter.mp hr).2
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
  have sg : (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = 1 ∨ (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = -1 := by
    split
    · exact .inr rfl
    · exact .inl rfl
  -- The quotient stands in the new table, except in the pivot's own column, where the difference is 0.
  have place : xy.1 * p.entries.getD q 0 - r.entries.getD q 0 * xy.2 = 0 ∨
      len ((xy.1 * p.entries.getD q 0 - r.entries.getD q 0 * xy.2) / t.den) ≤ Tab.size (t.pivot p q) := by
    have new : ∀ z ∈ numbers ⟨r.owner, ((r.entries.zipWith (fun x y => (x * p.entries.getD q 0 - r.entries.getD q 0 * y) / t.den) p.entries).set q
        (-r.entries.getD q 0)).map ((if p.entries.getD q 0 < 0 then (-1 : Int) else 1) * ·),
        (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) * ((r.const * p.entries.getD q 0 - r.entries.getD q 0 * p.const) / t.den)⟩, len z ≤ Tab.size (t.pivot p q) :=
      fun z hz => le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨r, hr', ite_eq_right ho⟩, hz⟩))
    cases i with
    | zero =>
      have e1 : xy.1 = r.const := (Option.some.inj h1).symm
      have e2 : xy.2 = p.const := (Option.some.inj h2).symm
      have := new _ (.head _)
      rw [len_sign sg] at this
      rw [e1, e2]; exact .inr this
    | succ i =>
      have h1 : r.entries[i]? = some xy.1 := h1
      have h2 : p.entries[i]? = some xy.2 := h2
      by_cases e : q = i
      · subst e
        refine .inl ?_
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, h2]; exact Int.sub_self _
      · have := new _ (.tail _ (List.mem_map_of_mem (List.mem_of_getElem? (i := i) (a := (xy.1 * p.entries.getD q 0 - r.entries.getD q 0 * xy.2) / t.den) (by
          rw [List.getElem?_set, ite_eq_right e, List.getElem?_zipWith, h1, h2]))))
        rw [len_sign sg] at this; exact .inr this
  rcases place with e | h3
  · rw [e]; exact Nat.zero_le _
  · have h4 := g.exact hp hr' q xy h
    rw [← Int.mul_ediv_cancel' h4]
    refine Nat.le_trans (len_mul ..) (Nat.le_trans (times_mono (Nat.le_refl _) h3) ?_)
    unfold times; split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

/-- **A limit for tables is a limit for everything**, at twice the length: if a table and the next one are within `d` digits, all numbers on the way are within `2 · d`. -/
theorem all_twice {d : Nat} {t : Tab} (g : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (h1 : Tab.size t ≤ d) (h2 : Tab.size (t.pivot p q) ≤ d) :
    ∀ z ∈ (Op.pivot t p q).touched, len z ≤ 2 * d := by
  intro z hz
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨xy, hxy, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨h3, h4⟩ := products_twice hp (List.mem_filter.mp hr).1 q hxy
  have hden : len t.den ≤ d := Nat.le_trans (le_longest (.head _)) h1
  have h5 : len (xy.1 * p.entries.getD q 0 - r.entries.getD q 0 * xy.2) ≤ 2 * d := Nat.le_trans (differences_twice g hp hr q hxy) (by omega)
  cases hz with
  | head => exact Nat.le_trans h3 (by omega)
  | tail _ hz => cases hz with
    | head => exact Nat.le_trans h4 (by omega)
    | tail _ hz => cases hz with
      | head => exact h5
      | tail _ hz => cases hz with
        | head => exact Nat.le_trans (len_div ..) h5
        | tail _ hz => cases hz

end Cleap.Bridge.M96Gate
