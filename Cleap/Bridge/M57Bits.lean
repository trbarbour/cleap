import Cleap.Bridge.M30Bound

/-!
# Cleap.Bridge.M57Bits: a bound on the numbers of one simplex step, checked before the step (step M57, an experiment)

doc/TASK-LEAN-AFTER-692.md M57; doc/reports/REPORT-M57.md. Step M30's finder limits how many rounds, steps and facts there are, and not how long the
numbers get. Here each step says first how many binary digits its numbers can have. The bound is worked out from lengths alone, so no product is
made for it. If it is over the limit, the finder stops and says so.

* `Op`: what multiplies in the simplex method: a pivot, and the comparison of ratios before it. `Op.touched` has every number that it makes,
  products before the division included. `Op.need`: the bound.
* `need_fits`: no number is longer than the bound. `need_tight`: for a pivot, some number is at most two digits shorter.
* `pivot_size`, `pivots_size`: how a table can grow in one step, and in `k` steps without a limit. The second is a different and much weaker statement.
* `find`: step M30's finder with the limit. `find_same`: a reply is the one of step M30, with the same work. `find_more`: a higher limit keeps it.
  `find_noted`: every operation of a run is within the limit.

A stop at the limit says nothing about the rows. The sums that make a new fact from a table (`State.add`, `push`) are step M30's, without a limit.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M57Bits

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound hiding find seek seekValue seek_excl seekValue_excl seek_result

/-! ## Lengths -/

/-- The number of binary digits. Zero has none. -/
def len (z : Int) : Nat := if z.natAbs = 0 then 0 else z.natAbs.log2 + 1

theorem len_le {z : Int} {k : Nat} : len z ≤ k ↔ z.natAbs < 2 ^ k := by
  unfold len
  split
  · next h => rw [h]; exact ⟨fun _ => Nat.two_pow_pos k, fun _ => Nat.zero_le k⟩
  · next h => exact Nat.log2_lt h

theorem lt_len (z : Int) : z.natAbs < 2 ^ len z := len_le.mp (Nat.le_refl _)

theorem len_mono {x y : Int} (h : x.natAbs ≤ y.natAbs) : len x ≤ len y := len_le.mpr (Nat.lt_of_le_of_lt h (lt_len y))

theorem len_zero {z : Int} : len z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have := lt_len z
    rw [h] at this
    exact Int.natAbs_eq_zero.mp (Nat.lt_one_iff.mp this)
  · rintro rfl; rfl

/-- The length that a product can have, from those of its factors. -/
def times (u v : Nat) : Nat := if u = 0 ∨ v = 0 then 0 else u + v

/-- The length that a difference can have. -/
def minus (u v : Nat) : Nat := if u = 0 ∨ v = 0 then max u v else max u v + 1

theorem times_mono {u u' v v' : Nat} (h : u ≤ u') (k : v ≤ v') : times u v ≤ times u' v' := by
  unfold times; split <;> split <;> omega

theorem le_minus (u v : Nat) : max u v ≤ minus u v := by unfold minus; split <;> omega

theorem minus_mono {u u' v v' : Nat} (h : u ≤ u') (k : v ≤ v') : minus u v ≤ minus u' v' := by
  unfold minus; split <;> split <;> omega

theorem len_mul (x y : Int) : len (x * y) ≤ times (len x) (len y) := by
  unfold times
  split
  · next h =>
    have : x * y = 0 := by rcases h with h | h <;> simp [len_zero.mp h]
    rw [this]; exact Nat.le_refl _
  · rw [len_le, Int.natAbs_mul, Nat.pow_add]
    exact Nat.mul_lt_mul'' (lt_len x) (lt_len y)

/-- Two digits at most are lost: one here, and one for the difference. -/
theorem times_len (x y : Int) : times (len x) (len y) ≤ len (x * y) + 1 := by
  unfold times
  split
  · exact Nat.zero_le _
  · next h =>
    have hx : x.natAbs ≠ 0 := fun k => h (.inl (by simp [len, k]))
    have hy : y.natAbs ≠ 0 := fun k => h (.inr (by simp [len, k]))
    have lx : len x = x.natAbs.log2 + 1 := by simp [len, hx]
    have ly : len y = y.natAbs.log2 + 1 := by simp [len, hy]
    have : ¬ len (x * y) ≤ x.natAbs.log2 + y.natAbs.log2 := by
      rw [len_le, Int.natAbs_mul, Nat.pow_add, Nat.not_lt]
      exact Nat.mul_le_mul (Nat.log2_self_le hx) (Nat.log2_self_le hy)
    omega

theorem len_sub (x y : Int) : len (x - y) ≤ minus (len x) (len y) := by
  unfold minus
  split
  · next h =>
    rcases h with h | h
    · rw [len_zero.mp h, Int.zero_sub]
      exact Nat.le_trans (len_mono (by rw [Int.natAbs_neg]; exact Nat.le_refl _)) (Nat.le_max_right ..)
    · rw [len_zero.mp h, Int.sub_zero]; exact Nat.le_max_left ..
  · rw [len_le, Nat.pow_succ]
    have hx := len_le.mp (Nat.le_max_left (len x) (len y))
    have hy := len_le.mp (Nat.le_max_right (len x) (len y))
    omega

theorem len_div (x d : Int) : len (x / d) ≤ len x := len_mono (Int.natAbs_ediv_le_natAbs x d)

/-- The longest of a list. Only the largest number is measured. -/
def longest (zs : List Int) : Nat := len (zs.foldl (fun m z => max m z.natAbs) 0 : Nat)

theorem foldl_max_le {zs : List Int} {m k : Nat} : zs.foldl (fun m z => max m z.natAbs) m ≤ k ↔ m ≤ k ∧ ∀ z ∈ zs, z.natAbs ≤ k := by
  induction zs generalizing m with
  | nil => simp
  | cons z zs ih => rw [List.foldl_cons, ih, List.forall_mem_cons, Nat.max_le, and_assoc]

theorem longest_le {zs : List Int} {k : Nat} : longest zs ≤ k ↔ ∀ z ∈ zs, len z ≤ k := by
  have pos := Nat.two_pow_pos k
  rw [longest, len_le, Int.natAbs_natCast]
  constructor
  · intro h z hz
    exact len_le.mpr (Nat.lt_of_le_of_lt ((foldl_max_le.mp (Nat.le_refl _)).2 z hz) h)
  · intro h
    refine Nat.lt_of_le_pred pos (foldl_max_le.mpr ⟨Nat.zero_le _, fun z hz => Nat.le_pred_of_lt (len_le.mp (h z hz))⟩)

theorem le_longest {zs : List Int} {z : Int} (h : z ∈ zs) : len z ≤ longest zs := longest_le.mp (Nat.le_refl _) z h

theorem foldl_max_mem {zs : List Int} : ∀ {m : Nat}, zs.foldl (fun m z => max m z.natAbs) m = m ∨
    ∃ z ∈ zs, z.natAbs = zs.foldl (fun m z => max m z.natAbs) m := by
  induction zs with
  | nil => exact .inl rfl
  | cons z zs ih =>
    intro m
    rw [List.foldl_cons]
    rcases ih (m := max m z.natAbs) with h | ⟨y, hy, h⟩
    · rw [h]
      by_cases k : z.natAbs ≤ m
      · exact .inl (Nat.max_eq_left k)
      · exact .inr ⟨z, List.mem_cons_self .., by omega⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem longest_mem {zs : List Int} (h : longest zs ≠ 0) : ∃ z ∈ zs, len z = longest zs := by
  rcases foldl_max_mem (zs := zs) (m := 0) with e | ⟨z, hz, e⟩
  · exact absurd (by rw [longest, e]; rfl) h
  · exact ⟨z, hz, by rw [longest, ← e, len, len, Int.natAbs_natCast]⟩

/-! ## What one step makes -/

def numbers (r : Eqn) : List Int := r.const :: r.entries

/-- The numbers of a table. -/
def Tab.all (t : Tab) : List Int := t.den :: t.eqns.flatMap numbers

/-- The digits of the longest number in the table. -/
def Tab.size (t : Tab) : Nat := longest (Tab.all t)

/-- **What multiplies in the simplex method.** -/
inductive Op where
  /-- `Tab.pivot`: the column `q` and the owner of `p` change places. -/
  | pivot (t : Tab) (p : Eqn) (q : Nat)
  /-- The comparison in `Tab.bound` that decides which equation leaves for the column `q`. -/
  | ratio (t : Tab) (q : Nat)

/-- The two products for one place of a table, their difference and the quotient. -/
def cell (den a b x y : Int) : List Int := [x * a, b * y, x * a - b * y, (x * a - b * y) / den]

def pivotRow (den a : Int) (p : Eqn) (q : Nat) (r : Eqn) : List Int :=
  ((r.const, p.const) :: r.entries.zip p.entries).flatMap fun (x, y) => cell den a (r.entries.getD q 0) x y

def others (t : Tab) (p : Eqn) : List Eqn := t.eqns.filter (·.owner ≠ p.owner)

/-- The equations that can leave. -/
def leaving (t : Tab) (q : Nat) : List Eqn := t.eqns.filter (0 < ·.entries.getD q 0)

/-- **Every number that the operation makes**, the products before the division included. For `ratio` these are the products of all pairs, whichever
of them are compared. -/
def Op.touched : Op → List Int
  | .pivot t p q => (others t p).flatMap (pivotRow t.den (p.entries.getD q 0) p q)
  | .ratio t q => (leaving t q).flatMap fun r => (leaving t q).map fun b => r.const * b.entries.getD q 0

/-- The bound for one equation of a pivot. -/
def rowNeed (a : Int) (p : Eqn) (q : Nat) (r : Eqn) : Nat :=
  minus (times (longest (numbers r)) (len a)) (times (len (r.entries.getD q 0)) (longest (numbers p)))

/-- The same, for a caller that has the two lengths for `p` already. -/
def rowNeedWith (a y q : Nat) (r : Eqn) : Nat := minus (times (longest (numbers r)) a) (times (len (r.entries.getD q 0)) y)

/-- **The bound**, from lengths. It makes no product of numbers in the table. -/
def Op.need : Op → Nat
  | .pivot t p q =>
    let a := len (p.entries.getD q 0)
    let y := longest (numbers p)
    (others t p).foldr (fun r m => max (rowNeedWith a y q r) m) 0
  | .ratio t q => times (longest ((leaving t q).map (·.const))) (longest ((leaving t q).map (·.entries.getD q 0)))

theorem foldr_max_le {α : Type} {f : α → Nat} {k : Nat} : ∀ {rs : List α}, rs.foldr (fun r m => max (f r) m) 0 ≤ k ↔ ∀ r ∈ rs, f r ≤ k
  | [] => by simp
  | r :: rs => by
    rw [List.forall_mem_cons, ← foldr_max_le (rs := rs)]
    exact Nat.max_le

theorem foldr_max_mem {α : Type} {f : α → Nat} : ∀ {rs : List α}, rs.foldr (fun r m => max (f r) m) 0 ≠ 0 →
    ∃ r ∈ rs, f r = rs.foldr (fun r m => max (f r) m) 0
  | [], h => absurd rfl h
  | r :: rs, h => by
    rw [List.foldr_cons] at h ⊢
    by_cases k : rs.foldr (fun r m => max (f r) m) 0 ≤ f r
    · exact ⟨r, List.mem_cons_self .., by omega⟩
    · have ⟨y, m, hy⟩ := foldr_max_mem (f := f) (rs := rs) (by omega)
      exact ⟨y, List.mem_cons_of_mem _ m, by omega⟩

theorem cell_fits {den a b x y : Int} {X Y : Nat} (hx : len x ≤ X) (hy : len y ≤ Y) :
    ∀ z ∈ cell den a b x y, len z ≤ minus (times X (len a)) (times (len b) Y) := by
  have h1 : len (x * a) ≤ times X (len a) := Nat.le_trans (len_mul ..) (times_mono hx (Nat.le_refl _))
  have h2 : len (b * y) ≤ times (len b) Y := Nat.le_trans (len_mul ..) (times_mono (Nat.le_refl _) hy)
  have h3 : len (x * a - b * y) ≤ _ := Nat.le_trans (len_sub ..) (minus_mono h1 h2)
  have m := le_minus (times X (len a)) (times (len b) Y)
  intro z hz
  simp only [cell, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact h3
  · exact Nat.le_trans (len_div ..) h3

theorem row_fits {den a : Int} {p r : Eqn} {q : Nat} : ∀ z ∈ pivotRow den a p q r, len z ≤ rowNeed a p q r := by
  intro z hz
  have ⟨(x, y), hxy, hz⟩ := List.mem_flatMap.mp hz
  have ⟨hx, hy⟩ : x ∈ numbers r ∧ y ∈ numbers p := by
    rcases List.mem_cons.mp hxy with h | h
    · cases h; exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
    · exact ⟨List.mem_cons_of_mem _ (List.of_mem_zip h).1, List.mem_cons_of_mem _ (List.of_mem_zip h).2⟩
  exact cell_fits (le_longest hx) (le_longest hy) z hz

/-- **No number of the operation is longer than the bound.** -/
theorem need_fits : ∀ (op : Op), ∀ z ∈ op.touched, len z ≤ op.need
  | .pivot t p q, z, hz => by
    have ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
    exact Nat.le_trans (row_fits z hz) (foldr_max_le.mp (Nat.le_refl _) r hr)
  | .ratio t q, z, hz => by
    have ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
    have ⟨b, hb, hz⟩ := List.mem_map.mp hz
    subst hz
    exact Nat.le_trans (len_mul ..) (times_mono (le_longest (List.mem_map_of_mem hr)) (le_longest (List.mem_map_of_mem (f := (·.entries.getD q 0)) hb)))

/-- Each equation has one entry for each column. -/
def Wide (t : Tab) : Prop := ∀ r ∈ t.eqns, r.entries.length = t.columns.length

theorem row_tight {den a : Int} {p r : Eqn} {q : Nat} (w : r.entries.length = p.entries.length) (h : rowNeed a p q r ≠ 0) :
    ∃ z ∈ pivotRow den a p q r, rowNeed a p q r ≤ len z + 2 := by
  have pair {x y : Int} (hxy : (x, y) ∈ (r.const, p.const) :: r.entries.zip p.entries) {z : Int} (hz : z ∈ cell den a (r.entries.getD q 0) x y) :
      z ∈ pivotRow den a p q r := List.mem_flatMap.mpr ⟨(x, y), hxy, hz⟩
  have left {x : Int} (hx : x ∈ numbers r) : ∃ y, (x, y) ∈ (r.const, p.const) :: r.entries.zip p.entries := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self ..⟩
    · have ⟨i, hi, e⟩ := List.getElem_of_mem hx
      exact ⟨p.entries[i]'(w ▸ hi), List.mem_cons_of_mem _ (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by simp [e]⟩)⟩
  have right {y : Int} (hy : y ∈ numbers p) : ∃ x, (x, y) ∈ (r.const, p.const) :: r.entries.zip p.entries := by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self ..⟩
    · have ⟨i, hi, e⟩ := List.getElem_of_mem hy
      exact ⟨r.entries[i]'(w ▸ hi), List.mem_cons_of_mem _ (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by simp [e]⟩)⟩
  have top : rowNeed a p q r ≤ max (times (longest (numbers r)) (len a)) (times (len (r.entries.getD q 0)) (longest (numbers p))) + 1 := by
    unfold rowNeed minus; split <;> omega
  have some : max (times (longest (numbers r)) (len a)) (times (len (r.entries.getD q 0)) (longest (numbers p))) ≠ 0 := by
    intro e; apply h; unfold rowNeed minus; split <;> omega
  have z : times 0 (len a) = 0 := ite_eq_left (.inl rfl)
  have z' : times (len (r.entries.getD q 0)) 0 = 0 := ite_eq_left (.inr rfl)
  by_cases k : times (len (r.entries.getD q 0)) (longest (numbers p)) ≤ times (longest (numbers r)) (len a)
  · have ⟨x, hx, e⟩ := longest_mem (zs := numbers r) (by intro e; rw [e, z] at k some; omega)
    have ⟨y, hxy⟩ := left hx
    refine ⟨x * a, pair hxy (by simp [cell]), ?_⟩
    have := times_len x a
    rw [e] at this
    omega
  · have ⟨y, hy, e⟩ := longest_mem (zs := numbers p) (by intro e; rw [e, z'] at k; omega)
    have ⟨x, hxy⟩ := right hy
    refine ⟨r.entries.getD q 0 * y, pair hxy (by simp [cell]), ?_⟩
    have := times_len (r.entries.getD q 0) y
    rw [e] at this
    omega

/-- **The bound of a pivot isn't loose**: one of the numbers has all of its digits but two, or more. -/
theorem need_tight {t : Tab} {p : Eqn} {q : Nat} (w : Wide t) (hp : p ∈ t.eqns) (h : (Op.pivot t p q).need ≠ 0) :
    ∃ z ∈ (Op.pivot t p q).touched, (Op.pivot t p q).need ≤ len z + 2 := by
  have ⟨r, hr, e⟩ := foldr_max_mem (f := rowNeed (p.entries.getD q 0) p q) h
  have e : rowNeed (p.entries.getD q 0) p q r = (Op.pivot t p q).need := e
  have ⟨z, hz, k⟩ := row_tight (den := t.den) (a := p.entries.getD q 0) (q := q) ((w r (List.mem_filter.mp hr).1).trans (w p hp).symm) (e ▸ h)
  exact ⟨z, List.mem_flatMap.mpr ⟨r, hr, hz⟩, e ▸ k⟩

/-- **How many numbers a pivot makes**: four for each place of the table, constants included. With `need_fits` this bounds all their digits. -/
theorem pivot_count {t : Tab} {p : Eqn} {q : Nat} (w : Wide t) :
    (Op.pivot t p q).touched.length ≤ t.eqns.length * (4 * (t.columns.length + 1)) := by
  have row (r : Eqn) (hr : r ∈ t.eqns) : (pivotRow t.den (p.entries.getD q 0) p q r).length ≤ 4 * (t.columns.length + 1) := by
    have flat : ∀ (l : List (Int × Int)) (b : Int), (l.flatMap fun (x, y) => cell t.den (p.entries.getD q 0) b x y).length = 4 * l.length := by
      intro l b
      induction l with
      | nil => rfl
      | cons c l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp only [cell, List.length_cons, List.length_nil]; omega
    rw [pivotRow, flat, List.length_cons, List.length_zip, w r hr]
    omega
  have : ∀ rs : List Eqn, (∀ r ∈ rs, r ∈ t.eqns) →
      (rs.flatMap (pivotRow t.den (p.entries.getD q 0) p q)).length ≤ rs.length * (4 * (t.columns.length + 1)) := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rs ih =>
      intro h
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := row r (h r (List.mem_cons_self ..))
      have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      omega
  exact Nat.le_trans (this _ fun r hr => (List.mem_filter.mp hr).1) (Nat.mul_le_mul_right _ (List.length_filter_le ..))

/-! ## How a table grows -/

theorem len_sign {s z : Int} (h : s = 1 ∨ s = -1) : len (s * z) = len z := by
  rcases h with rfl | rfl
  · rw [Int.one_mul]
  · rw [Int.neg_mul, Int.one_mul, len, len, Int.natAbs_neg]

/-- **One step.** The new table is no longer than the bound, or than what was there. -/
theorem pivot_size {t : Tab} {p : Eqn} {q : Nat} (hp : p ∈ t.eqns) : Tab.size (t.pivot p q) ≤ max (Tab.size t) (Op.pivot t p q).need := by
  have old {r : Eqn} (hr : r ∈ t.eqns) {z : Int} (hz : z ∈ numbers r) : len z ≤ Tab.size t :=
    le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩))
  have entry {r : Eqn} (hr : r ∈ t.eqns) : len (r.entries.getD q 0) ≤ Tab.size t := by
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
  · rw [len_sign sg]; exact Nat.le_trans (entry hp) (Nat.le_max_left ..)
  · have ⟨r', hr', hz⟩ := List.mem_flatMap.mp hz
    have ⟨r, hr, e⟩ := List.mem_map.mp hr'
    split at e
    · subst e
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [len_sign sg]; exact Nat.le_trans (old hp (List.mem_cons_self ..)) (Nat.le_max_left ..)
      · have ⟨y, hy, e⟩ := List.mem_map.mp hz
        subst e
        rw [len_sign sg]
        refine Nat.le_trans ?_ (Nat.le_max_left ..)
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact old hp (List.mem_cons_of_mem _ hy)
        · exact le_longest (List.mem_cons_self ..)
    · next ho =>
      have new {x y : Int} (hxy : (x, y) ∈ (r.const, p.const) :: r.entries.zip p.entries) :
          len ((x * p.entries.getD q 0 - r.entries.getD q 0 * y) / t.den) ≤ (Op.pivot t p q).need :=
        need_fits (.pivot t p q) _ (List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using ho⟩,
          List.mem_flatMap.mpr ⟨(x, y), hxy, by simp [cell]⟩⟩)
      subst e
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [len_sign sg]; exact Nat.le_trans (new (List.mem_cons_self ..)) (Nat.le_max_right ..)
      · have ⟨y, hy, e⟩ := List.mem_map.mp hz
        subst e
        rw [len_sign sg]
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · rw [← List.map_uncurry_zip_eq_zipWith] at hy
          have ⟨(x, w), hxw, e⟩ := List.mem_map.mp hy
          subst e
          exact Nat.le_trans (new (List.mem_cons_of_mem _ hxw)) (Nat.le_max_right ..)
        · rw [len, Int.natAbs_neg, ← len]; exact Nat.le_trans (entry hr) (Nat.le_max_left ..)

/-- The bound from the length of the table alone. -/
theorem need_size {t : Tab} {p : Eqn} {q : Nat} (hp : p ∈ t.eqns) : (Op.pivot t p q).need ≤ 2 * Tab.size t + 1 := by
  have row {r : Eqn} (hr : r ∈ t.eqns) : longest (numbers r) ≤ Tab.size t :=
    longest_le.mpr fun z hz => le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩))
  have entry {r : Eqn} (hr : r ∈ t.eqns) : len (r.entries.getD q 0) ≤ Tab.size t := by
    rw [List.getD_eq_getElem?_getD]
    cases h : r.entries[q]? with
    | none => exact Nat.zero_le _
    | some z => exact Nat.le_trans (le_longest (List.mem_cons_of_mem _ (List.mem_of_getElem? h))) (row hr)
  refine foldr_max_le.mpr fun r hr => ?_
  have hr := (List.mem_filter.mp hr).1
  have := row hr; have := row hp; have := entry hr; have := entry hp
  unfold rowNeedWith minus times
  repeat' split
  all_goals omega

/-- Steps one after another, with nothing to stop them. -/
inductive Pivots : Nat → Tab → Tab → Prop where
  | none (t : Tab) : Pivots 0 t t
  | more {k : Nat} {t u : Tab} (h : Pivots k t u) (p : Eqn) (hp : p ∈ u.eqns) (q : Nat) : Pivots (k + 1) t (u.pivot p q)

/-- **Many steps without a limit.** All that the bound of one step gives for `k` of them: the length doubles each time. -/
theorem pivots_size {k : Nat} {t u : Tab} (h : Pivots k t u) : Tab.size u + 1 ≤ 2 ^ k * (Tab.size t + 1) := by
  induction h with
  | none => simp
  | @more k t u h p hp q ih =>
    have a := pivot_size (q := q) hp
    have b := need_size (q := q) hp
    rw [Nat.pow_succ, Nat.mul_right_comm]
    omega

/-! ## The simplex method with a limit -/

/-- **Why the simplex method stopped before a step.** -/
inductive Halt where
  /-- The bound of the next operation, which is over the limit. -/
  | long (need : Nat)
  /-- A pivot on 0. `find_pivots` says that the finder never asks for one. -/
  | zero
  deriving DecidableEq, Repr

/-- The limit, and what is noted of each operation before it is done. A client chooses `σ`: nothing, the largest bound, or all operations. -/
structure Gauge (σ : Type) where
  digits : Nat
  note : Op → σ → σ

/-- The notes are kept with a halt as well. -/
abbrev Run (σ α : Type) := Except (Halt × σ) (α × σ)

variable {σ : Type}

/-- **The check.** Nothing of `op` has been worked out yet. -/
def Gauge.allow (g : Gauge σ) (op : Op) (s : σ) : Except (Halt × σ) σ :=
  if op.need ≤ g.digits then .ok (g.note op s) else .error (.long op.need, s)

/-- **One step with the check.** -/
def Gauge.pivot (g : Gauge σ) (t : Tab) (p : Eqn) (q : Nat) (s : σ) : Run σ Tab :=
  if p.entries.getD q 0 = 0 then .error (.zero, s) else
  match g.allow (.pivot t p q) s with
  | .error e => .error e
  | .ok s => .ok (t.pivot p q, s)

/-- `Tab.settle`. -/
def Gauge.settle (g : Gauge σ) : Nat → Tab → σ → Run σ (Corner × Nat)
  | fuel, t, s =>
    let bad := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
      if 0 ≤ r.const then best else match best with
      | some b => if Src.before r.owner b.owner then some r else best
      | none => some r
    match bad with
    | none => .ok ((.reached t, fuel), s)
    | some r => match t.enters r (· < 0) with
      | none => .ok ((.clash t r, fuel), s)
      | some q => match fuel with
        | 0 => .ok ((.spent, 0), s)
        | fuel + 1 => match g.pivot t r q s with
          | .error e => .error e
          | .ok (t, s) => g.settle fuel t s

/-- `Tab.bound`. The comparison of ratios is checked as well. -/
def Gauge.bound (g : Gauge σ) (j : Nat) : Nat → Tab → σ → Run σ (Best × Nat)
  | fuel, t, s =>
    let owned : Option Eqn := t.eqns.find? (·.owner == .unknown j)
    let enters : Option Nat := match owned with
      | some r => t.enters r (· < 0)
      | none => t.columns.findIdx? (· == Src.unknown j)
    match enters, owned with
    | none, some r => .ok ((.bounded t r, fuel), s)
    | none, none => .ok ((.unbounded t, fuel), s)
    | some q, _ => match g.allow (.ratio t q) s with
      | .error e => .error e
      | .ok s =>
        let leaves := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
          let x := r.entries.getD q 0
          if x ≤ 0 then best else match best with
          | none => some r
          | some b =>
            let y := b.entries.getD q 0
            if r.const * y < b.const * x || (r.const * y == b.const * x && Src.before r.owner b.owner) then some r else best
        match leaves, fuel with
        | none, _ => .ok ((.unbounded t, fuel), s)
        | some _, 0 => .ok ((.spent, 0), s)
        | some p, fuel + 1 => match g.pivot t p q s with
          | .error e => .error e
          | .ok (t, s) => g.bound j fuel t s

/-! ## The finder with a limit -/

variable {n : Nat} {gs : List Con}

/-- `M30Bound.bounds`. -/
def Gauge.bounds (g : Gauge σ) (n : Nat) (gs : List Con) (limit : Nat) : List Nat → Nat → Tab → State → σ → Run σ ((Reply n gs ⊕ State) × Nat)
  | [], fuel, _, st, s => .ok ((.inr st, fuel), s)
  | j :: js, fuel, t, st, s =>
    let next := fun (t : Tab) (st : State) (fuel : Nat) (s : σ) => match (t.corner n).bind (tryPoint n gs) with
      | some r => .ok ((.inl r, fuel), s)
      | none => g.bounds n gs limit js fuel t st s
    match g.bound j fuel t s with
    | .error e => .error e
    | .ok ((.spent, fuel), s) => .ok ((.inl (.stopped .pivots), fuel), s)
    | .ok ((.unbounded t, fuel), s) => next t st fuel s
    | .ok ((.bounded t r, fuel), s) => next t (st.add n gs limit (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel s

/-- `M30Bound.rounds`. -/
def Gauge.rounds (g : Gauge σ) (n : Nat) (gs : List Con) (limit : Nat) : Nat → Nat → State → σ → Run σ (Reply n gs × Nat × Nat × Nat)
  | 0, fuel, st, s => .ok ((.stopped .rounds, 0, fuel, st.facts.length), s)
  | k + 1, fuel, st, s =>
    match g.settle fuel (start n st.facts) s with
    | .error e => .error e
    | .ok ((.spent, fuel), s) => .ok ((.stopped .pivots, k + 1, fuel, st.facts.length), s)
    | .ok ((.clash t r, fuel), s) =>
      let reply := match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, l, _) => accept n gs (pruned ⟨lines, l⟩)
        | none => .stopped (.refused none)
      .ok ((reply, k + 1, fuel, st.facts.length), s)
    | .ok ((.reached t, fuel), s) => match (t.corner n).bind (tryPoint n gs) with
      | some r => .ok ((r, k + 1, fuel, st.facts.length), s)
      | none => match g.bounds n gs limit (List.range n) fuel t st s with
        | .error e => .error e
        | .ok ((.inl r, fuel), s) => .ok ((r, k + 1, fuel, st.facts.length), s)
        | .ok ((.inr st', fuel), s) =>
          let st' := (cuts st.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st'
          if st'.facts.length = st.facts.length then .ok ((.stopped (if st'.full then .facts else .closed), k + 1, fuel, st.facts.length), s)
          else g.rounds n gs limit k fuel st' s

/-- **The finder with a limit**, for `n` unknowns and the rows `gs`. A halt is no reply: nothing is known then. -/
def find (g : Gauge σ) (s : σ) (lim : Limits) (n : Nat) (gs : List Con) : Run σ (Reply n gs × Work) :=
  match g.rounds n gs lim.facts lim.rounds lim.pivots ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩ s with
  | .error e => .error e
  | .ok ((r, k, fuel, facts), s) => .ok ((r, ⟨lim.rounds - k, lim.pivots - fuel, facts⟩), s)

/-! ## A reply is step M30's -/

theorem foldl_some {α β : Type} {P : α → Prop} {f : Option α → β → Option α} {rs : List β}
    (step : ∀ b r, r ∈ rs → (∀ a, b = some a → P a) → ∀ a, f b r = some a → P a) :
    ∀ {b : Option α}, (∀ a, b = some a → P a) → ∀ a, rs.foldl f b = some a → P a := by
  induction rs with
  | nil => exact fun h => h
  | cons r rs ih => exact fun h => ih (fun b s hs => step b s (List.mem_cons_of_mem _ hs)) (step _ r (List.mem_cons_self ..) h)

/-- What `enters` gives is accepted by `ok`, so it isn't 0. -/
theorem enters_ok {t : Tab} {p : Eqn} {ok : Int → Bool} {q : Nat} (h : t.enters p ok = some q) : ok (p.entries.getD q 0) = true := by
  unfold Tab.enters at h
  have ⟨(s, q'), hf, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  refine foldl_some (P := fun a : Src × Nat => ok (p.entries.getD a.2 0) = true) ?_ (b := none) (fun _ h => nomatch h) _ hf
  rintro b ⟨⟨s, x⟩, i⟩ hm hb a ha
  have hx : p.entries.getD i 0 = x := by
    have := List.mem_zipIdx_iff_getElem?.mp hm
    have := (List.getElem?_zip_eq_some.mp this).2
    rw [List.getD_eq_getElem?_getD, this]; rfl
  dsimp only at ha
  cases k : ok x with
  | false => rw [k] at ha; exact hb a ha
  | true =>
    have new : ok (p.entries.getD i 0) = true := hx ▸ k
    rw [k] at ha
    cases b with
    | none => cases ha; exact new
    | some b =>
      simp only [Bool.not_true] at ha
      cases l : Src.before s b.1 with
      | true => simp only [l, ↓reduceIte] at ha; cases ha; exact new
      | false => simp only [l, Bool.false_eq_true, ↓reduceIte] at ha; exact hb a ha

variable {τ α : Type} {g : Gauge σ} {g' : Gauge τ}

/-- What a run says, against the result `o` of step M30 and a run `r'` with a higher limit: the same result in both, or a halt at the limit. -/
def Agrees (r : Run σ α) (o : α) (r' : Run τ α) : Prop :=
  match r with
  | .ok (x, _) => x = o ∧ ∃ s, r' = .ok (x, s)
  | .error (h, _) => ∃ need, h = .long need

theorem allow_cases (le : g.digits ≤ g'.digits) (op : Op) (s : σ) (s' : τ) :
    (g.allow op s = .ok (g.note op s) ∧ g'.allow op s' = .ok (g'.note op s')) ∨ g.allow op s = .error (.long op.need, s) := by
  unfold Gauge.allow
  by_cases h : op.need ≤ g.digits
  · exact .inl ⟨ite_eq_left h, ite_eq_left (Nat.le_trans h le)⟩
  · exact .inr (ite_eq_right h)

theorem pivot_cases (le : g.digits ≤ g'.digits) (t : Tab) {p : Eqn} {q : Nat} (nz : p.entries.getD q 0 ≠ 0) (s : σ) (s' : τ) :
    (∃ s₁ s₂, g.pivot t p q s = .ok (t.pivot p q, s₁) ∧ g'.pivot t p q s' = .ok (t.pivot p q, s₂)) ∨
      g.pivot t p q s = .error (.long (Op.pivot t p q).need, s) := by
  unfold Gauge.pivot
  rw [ite_eq_right nz, ite_eq_right nz]
  rcases allow_cases le (.pivot t p q) s s' with ⟨h, h'⟩ | h
  · rw [h, h']; exact .inl ⟨_, _, rfl, rfl⟩
  · rw [h]; exact .inr rfl

theorem settle_agrees (le : g.digits ≤ g'.digits) : ∀ (fuel : Nat) (t : Tab) (s : σ) (s' : τ),
    Agrees (g.settle fuel t s) (t.settle fuel) (g'.settle fuel t s') := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s s'
    unfold Gauge.settle Tab.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨rfl, _, rfl⟩
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact ⟨rfl, _, rfl⟩
      | some q => exact ⟨rfl, _, rfl⟩
  | succ fuel ih =>
    intro t s s'
    unfold Gauge.settle Tab.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨rfl, _, rfl⟩
    | some r =>
      dsimp only
      cases e : t.enters r (· < 0) with
      | none => exact ⟨rfl, _, rfl⟩
      | some q =>
        have nz : r.entries.getD q 0 ≠ 0 := by have := of_decide_eq_true (enters_ok e); omega
        dsimp only
        rcases pivot_cases le t nz s s' with ⟨s₁, s₂, h, h'⟩ | h
        · rw [h, h']; exact ih _ s₁ s₂
        · rw [h]; exact ⟨_, rfl⟩

theorem leaves_pos {t : Tab} {q : Nat} {f : Option Eqn → Eqn → Option Eqn}
    (hf : ∀ b r, f b r = if r.entries.getD q 0 ≤ 0 then b else match b with
      | none => some r
      | some b => if r.const * b.entries.getD q 0 < b.const * r.entries.getD q 0 ||
          (r.const * b.entries.getD q 0 == b.const * r.entries.getD q 0 && Src.before r.owner b.owner) then some r else some b)
    {p : Eqn} (h : t.eqns.foldl f none = some p) : p.entries.getD q 0 ≠ 0 := by
  have : 0 < p.entries.getD q 0 := by
    refine foldl_some (P := fun r : Eqn => 0 < r.entries.getD q 0) ?_ (b := none) (fun _ h => nomatch h) _ h
    intro b r _ hb a ha
    rw [hf] at ha
    split at ha
    · exact hb a ha
    · next k =>
      have k := Int.not_le.mp k
      cases b with
      | none => cases ha; exact k
      | some b =>
        dsimp only at ha
        split at ha
        · cases ha; exact k
        · exact hb a ha
  omega

theorem bound_agrees (le : g.digits ≤ g'.digits) (j : Nat) : ∀ (fuel : Nat) (t : Tab) (s : σ) (s' : τ),
    Agrees (g.bound j fuel t s) (t.bound j fuel) (g'.bound j fuel t s') := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s s'
    unfold Gauge.bound Tab.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨rfl, _, rfl⟩
      | some q =>
        dsimp only
        rcases allow_cases le (.ratio t q) s s' with ⟨h, h'⟩ | h
        · rw [h, h']
          dsimp only
          generalize t.eqns.foldl _ _ = leaves
          cases leaves <;> exact ⟨rfl, _, rfl⟩
        · rw [h]; exact ⟨_, rfl⟩
  | succ fuel ih =>
    intro t s s'
    unfold Gauge.bound Tab.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨rfl, _, rfl⟩
      | some q =>
        dsimp only
        rcases allow_cases le (.ratio t q) s s' with ⟨h, h'⟩ | h
        · rw [h, h']
          dsimp only
          generalize e : t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => exact ⟨rfl, _, rfl⟩
          | some p =>
            have nz := leaves_pos (q := q) (fun b r => by cases b <;> rfl) e
            dsimp only
            rcases pivot_cases le t nz (g.note (.ratio t q) s) (g'.note (.ratio t q) s') with ⟨s₁, s₂, h, h'⟩ | h
            · rw [h, h']; exact ih _ s₁ s₂
            · rw [h]; exact ⟨_, rfl⟩
        · rw [h]; exact ⟨_, rfl⟩

theorem bounds_agrees (le : g.digits ≤ g'.digits) (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : State) (s : σ) (s' : τ),
    Agrees (g.bounds n gs limit js fuel t st s) (bounds n gs limit js fuel t st) (g'.bounds n gs limit js fuel t st s') := by
  intro js
  induction js with
  | nil => intro fuel t st s s'; exact ⟨rfl, _, rfl⟩
  | cons j js ih =>
    intro fuel t st s s'
    unfold Gauge.bounds M30Bound.bounds
    dsimp only
    have b := bound_agrees le j fuel t s s'
    generalize g.bound j fuel t s = r at b ⊢
    match r, b with
    | .error (h, _), ⟨k, e⟩ => exact ⟨k, e⟩
    | .ok ((best, fuel), s₁), ⟨e, s₂, e'⟩ =>
      rw [← e, e']
      cases best with
      | spent => exact ⟨rfl, _, rfl⟩
      | unbounded t =>
        dsimp only
        cases (t.corner n).bind (tryPoint n gs) with
        | some r => exact ⟨rfl, _, rfl⟩
        | none => exact ih ..
      | bounded t r =>
        dsimp only
        cases (t.corner n).bind (tryPoint n gs) with
        | some r => exact ⟨rfl, _, rfl⟩
        | none => exact ih ..

theorem rounds_agrees (le : g.digits ≤ g'.digits) (limit : Nat) : ∀ (k fuel : Nat) (st : State) (s : σ) (s' : τ),
    Agrees (g.rounds n gs limit k fuel st s) (rounds n gs limit k fuel st) (g'.rounds n gs limit k fuel st s') := by
  intro k
  induction k with
  | zero => intro fuel st s s'; exact ⟨rfl, _, rfl⟩
  | succ k ih =>
    intro fuel st s s'
    unfold Gauge.rounds M30Bound.rounds
    dsimp only
    have b := settle_agrees le fuel (start n st.facts) s s'
    generalize g.settle fuel (start n st.facts) s = r at b ⊢
    match r, b with
    | .error (h, _), ⟨k, e⟩ => exact ⟨k, e⟩
    | .ok ((corner, fuel), s₁), ⟨e, s₂, e'⟩ =>
      rw [← e, e']
      cases corner with
      | spent => exact ⟨rfl, _, rfl⟩
      | clash t r => exact ⟨rfl, _, rfl⟩
      | reached t =>
        dsimp only
        cases (t.corner n).bind (tryPoint n gs) with
        | some r => exact ⟨rfl, _, rfl⟩
        | none =>
          dsimp only
          have b := bounds_agrees (n := n) (gs := gs) le limit (List.range n) fuel t st s₁ s₂
          generalize g.bounds n gs limit (List.range n) fuel t st s₁ = r at b ⊢
          match r, b with
          | .error (h, _), ⟨k, e⟩ => exact ⟨k, e⟩
          | .ok ((.inl r, fuel), s₁), ⟨e, s₂, e'⟩ => rw [← e, e']; exact ⟨rfl, _, rfl⟩
          | .ok ((.inr st', fuel), s₁), ⟨e, s₂, e'⟩ =>
            rw [← e, e']
            dsimp only
            generalize (cuts st.facts).foldl _ st' = st''
            by_cases c : st''.facts.length = st.facts.length
            · simp only [c, ↓reduceIte]; exact ⟨rfl, _, rfl⟩
            · simp only [c, ↓reduceIte]; exact ih ..

theorem find_agrees (le : g.digits ≤ g'.digits) (lim : Limits) (n : Nat) (gs : List Con) (s : σ) (s' : τ) :
    Agrees (find g s lim n gs) (M30Bound.find lim n gs) (find g' s' lim n gs) := by
  unfold find M30Bound.find
  have b := rounds_agrees (n := n) (gs := gs) le lim.facts lim.rounds lim.pivots
    ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩ s s'
  generalize g.rounds n gs lim.facts lim.rounds lim.pivots _ s = r at b ⊢
  match r, b with
  | .error (h, _), ⟨k, e⟩ => exact ⟨k, e⟩
  | .ok ((r, k, fuel, facts), s₁), ⟨e, s₂, e'⟩ => rw [← e, e']; exact ⟨rfl, _, rfl⟩

/-- **A reply is the one of step M30**, with the same work. -/
theorem find_same {lim : Limits} {s s₁ : σ} {r : Reply n gs × Work} (h : find g s lim n gs = .ok (r, s₁)) : r = M30Bound.find lim n gs := by
  have := find_agrees (Nat.le_refl g.digits) lim n gs s s
  rw [h] at this
  exact this.1

/-- **A higher limit keeps it**, whatever is noted. -/
theorem find_more {lim : Limits} {s s₁ : σ} (s' : τ) {r : Reply n gs × Work} (le : g.digits ≤ g'.digits) (h : find g s lim n gs = .ok (r, s₁)) :
    ∃ s₂, find g' s' lim n gs = .ok (r, s₂) := by
  have := find_agrees le lim n gs s s'
  rw [h] at this
  exact this.2

/-- **The finder never asks for a pivot on 0**: a halt is one at the limit. -/
theorem find_pivots {lim : Limits} {s s₁ : σ} {h : Halt} (e : find g s lim n gs = .error (h, s₁)) : ∃ need, h = .long need := by
  have := find_agrees (Nat.le_refl g.digits) lim n gs s s
  rw [e] at this
  exact this

/-! ## Every operation of a run is within the limit -/

/-- What the run has noted, also when it halted. -/
def Run.notes : Run σ α → σ
  | .ok (_, s) => s
  | .error (_, s) => s

section Notes

variable {I : σ → Prop} (keep : ∀ op s, op.need ≤ g.digits → I s → I (g.note op s))
include keep

theorem allow_notes (op : Op) {s : σ} (hs : I s) : match g.allow op s with
    | .ok s => I s
    | .error (_, s) => I s := by
  unfold Gauge.allow
  by_cases h : op.need ≤ g.digits
  · rw [ite_eq_left h]; exact keep op s h hs
  · rw [ite_eq_right h]; exact hs

theorem pivot_notes (t : Tab) (p : Eqn) (q : Nat) {s : σ} (hs : I s) : I (Run.notes (g.pivot t p q s)) := by
  unfold Gauge.pivot
  by_cases h : p.entries.getD q 0 = 0
  · rw [ite_eq_left h]; exact hs
  · rw [ite_eq_right h]
    have a := allow_notes keep (.pivot t p q) hs
    generalize g.allow (.pivot t p q) s = r at a ⊢
    match r, a with
    | .ok _, a => exact a
    | .error _, a => exact a

theorem settle_notes : ∀ (fuel : Nat) (t : Tab) {s : σ}, I s → I (Run.notes (g.settle fuel t s)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s hs
    unfold Gauge.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact hs
    | some r => dsimp only; cases t.enters r (· < 0) <;> exact hs
  | succ fuel ih =>
    intro t s hs
    unfold Gauge.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact hs
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact hs
      | some q =>
        dsimp only
        have a := pivot_notes keep t r q hs
        generalize g.pivot t r q s = r at a ⊢
        match r, a with
        | .error _, a => exact a
        | .ok _, a => exact ih _ a

theorem bound_notes (j : Nat) : ∀ (fuel : Nat) (t : Tab) {s : σ}, I s → I (Run.notes (g.bound j fuel t s)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s hs
    unfold Gauge.bound
    dsimp only
    generalize (match t.eqns.find? (·.owner == .unknown j) with
      | some r => t.enters r (· < 0)
      | none => t.columns.findIdx? (· == Src.unknown j)) = enters
    generalize t.eqns.find? _ = owned
    cases enters with
    | none => cases owned <;> exact hs
    | some q =>
      dsimp only
      have a := allow_notes keep (.ratio t q) hs
      generalize g.allow (.ratio t q) s = r at a ⊢
      match r, a with
      | .error _, a => exact a
      | .ok _, a =>
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves <;> exact a
  | succ fuel ih =>
    intro t s hs
    unfold Gauge.bound
    dsimp only
    generalize (match t.eqns.find? (·.owner == .unknown j) with
      | some r => t.enters r (· < 0)
      | none => t.columns.findIdx? (· == Src.unknown j)) = enters
    generalize t.eqns.find? _ = owned
    cases enters with
    | none => cases owned <;> exact hs
    | some q =>
      dsimp only
      have a := allow_notes keep (.ratio t q) hs
      generalize g.allow (.ratio t q) s = r at a ⊢
      match r, a with
      | .error _, a => exact a
      | .ok s, a =>
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact a
        | some p =>
          dsimp only
          have a := pivot_notes keep t p q a
          generalize g.pivot t p q s = r at a ⊢
          match r, a with
          | .error _, a => exact a
          | .ok _, a => exact ih _ a

theorem bounds_notes (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : State) {s : σ}, I s →
    I (Run.notes (g.bounds n gs limit js fuel t st s)) := by
  intro js
  induction js with
  | nil => intro fuel t st s hs; exact hs
  | cons j js ih =>
    intro fuel t st s hs
    unfold Gauge.bounds
    dsimp only
    have a := bound_notes keep j fuel t hs
    generalize g.bound j fuel t s = r at a ⊢
    match r, a with
    | .error _, a => exact a
    | .ok ((.spent, _), _), a => exact a
    | .ok ((.unbounded t, _), _), a =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact a
      | none => exact ih _ _ _ a
    | .ok ((.bounded t r, _), _), a =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact a
      | none => exact ih _ _ _ a

theorem rounds_notes (limit : Nat) : ∀ (k fuel : Nat) (st : State) {s : σ}, I s → I (Run.notes (g.rounds n gs limit k fuel st s)) := by
  intro k
  induction k with
  | zero => intro fuel st s hs; exact hs
  | succ k ih =>
    intro fuel st s hs
    unfold Gauge.rounds
    dsimp only
    have a := settle_notes keep fuel (start n st.facts) hs
    generalize g.settle fuel (start n st.facts) s = r at a ⊢
    match r, a with
    | .error _, a => exact a
    | .ok ((.spent, _), _), a => exact a
    | .ok ((.clash .., _), _), a => exact a
    | .ok ((.reached t, fuel), s), a =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact a
      | none =>
        dsimp only
        have a : I s := a
        have a := bounds_notes (n := n) (gs := gs) keep limit (List.range n) fuel t st a
        generalize g.bounds n gs limit (List.range n) fuel t st s = r at a ⊢
        match r, a with
        | .error _, a => exact a
        | .ok ((.inl _, _), _), a => exact a
        | .ok ((.inr st', _), _), a =>
          dsimp only
          generalize (cuts st.facts).foldl _ st' = st''
          by_cases c : st''.facts.length = st.facts.length
          · simp only [c, ↓reduceIte]; exact a
          · simp only [c, ↓reduceIte]; exact ih _ _ a

/-- What holds of the notes at the start, and is kept by each admitted operation, holds at the end or at the halt. -/
theorem find_notes (lim : Limits) (n : Nat) (gs : List Con) {s : σ} (hs : I s) : I (Run.notes (find g s lim n gs)) := by
  unfold find
  have a := rounds_notes (gs := gs) (n := n) keep lim.facts lim.rounds lim.pivots
    ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩ hs
  generalize g.rounds n gs lim.facts lim.rounds lim.pivots _ s = r at a ⊢
  match r, a with
  | .error _, a => exact a
  | .ok _, a => exact a

end Notes

/-- Notes every operation. -/
def Gauge.all (digits : Nat) : Gauge (List Op) := ⟨digits, List.cons⟩

/-- Notes nothing. -/
def Gauge.plain (digits : Nat) : Gauge Unit := ⟨digits, fun _ s => s⟩

/-- **The guarantee for a whole run**: no number that a pivot or a comparison of ratios makes is longer than the limit, however many there are and
whether or not the run ends in a reply. The limit is checked at each step, so this needs no statement about how tables grow. -/
theorem find_noted (digits : Nat) (lim : Limits) (n : Nat) (gs : List Con) :
    ∀ op ∈ Run.notes (find (Gauge.all digits) [] lim n gs), ∀ z ∈ op.touched, len z ≤ digits := by
  have := find_notes (g := Gauge.all digits) (I := fun ops => ∀ op ∈ ops, op.need ≤ digits)
    (fun op s h hs o ho => (List.mem_cons.mp ho).elim (fun e => e ▸ h) (hs o)) lim n gs (s := []) (fun _ h => nomatch h)
  exact fun op ho z hz => Nat.le_trans (need_fits op z hz) (this op ho)

/-! ## What a reply says of the original term -/

/-- The reply, if there is one. -/
def Run.reply? : Run σ (Reply n gs × Work) → Option (Reply n gs)
  | .ok ((r, _), _) => some r
  | .error _ => none

def Run.excludes (r : Run σ (Reply n gs × Work)) : Bool := (Run.reply? r).any Reply.excludes

def Run.solves (r : Run σ (Reply n gs × Work)) : Bool := (Run.reply? r).any Reply.solves

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits} {digits : Nat}

/-- The finder on the guards of a request, for any value. -/
def seek (digits : Nat) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Run Unit (Reply (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work) :=
  find (Gauge.plain digits) () lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (digits : Nat) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    Run Unit (Reply (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work) := find (Gauge.plain digits) () lim _ _

theorem same_flag {f : Reply n gs → Bool} {r : Run σ (Reply n gs × Work)} {s : σ} (hr : r = find g s lim n gs)
    (h : (Run.reply? r).any f = true) : f (M30Bound.find lim n gs).1 = true := by
  match r, hr, h with
  | .ok ((x, w), s₁), hr, h => rw [← find_same hr.symm]; exact h

/-- **An exclusion is one of the original term**: it has no total value. -/
theorem seek_excl (h : Run.excludes (seek digits lim ρ e) = true) : Cleap.Bridge.AbsRules.Excl ρ e :=
  M30Bound.seek_excl (lim := lim) (same_flag rfl h)

theorem seekValue_excl (h : Run.excludes (seekValue digits lim ρ e v) = true) (hv : Total v) : ¬ Derives ρ e v :=
  M30Bound.seekValue_excl (lim := lim) (same_flag rfl h) hv

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : Run.solves (seek digits lim ρ e) = true) :
    ∃ v, Total v ∧ Derives ρ e v :=
  M30Bound.seek_result (lim := lim) hg (same_flag rfl h)

end Request

end Cleap.Bridge.M57Bits
