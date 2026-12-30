import Cleap.Bridge.M187Enough
import Cleap.Bridge.M92Joint

/-!
# Cleap.Bridge.M204Bound: the search for the bound of an unknown ends (step M204)

doc/TASK-LEAN-AFTER-1508.md M204; doc/reports/REPORT-M204.md. `Tab.bound` (step M30) goes from corner to corner until an unknown is as large as it can be. Its steps are chosen by a ratio, and a step may change no number at all, so it isn't clear that it ends. Step M196 named this as the first missing lemma.

**It never comes to the same columns twice** (`Walk.new`), from any corner where no constant is negative, which is where `Tab.settle` leaves it. So it takes fewer steps than there are choices of columns (`bound_ends`).

The proof has two halves. The unknown never gets smaller, and it stays the same only if a step's constant is 0 (`Walk.up`). So if the columns came back, every step in between would have the constant 0. Among such steps the last name that moves moves only once (`Flat.moved`), which is step M187's argument with the ratio rule in place of the broken equation, and then the columns aren't the same.

A corner is given by any numbers `w / d` that satisfy the table and are 0 for the columns (`Here`). So corners of two tables can be compared, and a corner is the same one after a step with the constant 0.
-/

namespace Cleap.Bridge.M204Bound

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound hiding find rounds Limits Work
open Cleap.Bridge.M57Bits (numbers)
open Cleap.Bridge.M87Exact
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M162Clash
open Cleap.Bridge.M187Enough

variable {n k : Nat} {gs : List Con} {names : List Src} {t u : Tab} {p : Eqn} {q : Nat} {s J : Src} {w v : Src → Int} {d : Int}

/-! ## Corners -/

/-- The part of an equation that the columns give. -/
abbrev across (v : Src → Int) (d : Int) (cols : List Src) (z : List Int) : Int := view (fun c => level v d cols (c + 1)) z 0

theorem view_one (q : Nat) : ∀ (xs : List Int) (C : Nat → Vec), (∀ c, c ≠ q → C c 0 = 0) → view C xs 0 = xs.getD q 0 * C q 0
  | [], _, _ => by show 0 = 0 * _; rw [Int.zero_mul]
  | x :: xs, C, h => by
    show x * C 0 0 + view (fun c => C (c + 1)) xs 0 = _
    cases q with
    | zero =>
      rw [view_one xs.length xs (fun c => C (c + 1)) fun c _ => h (c + 1) (Nat.succ_ne_zero c), h _ (Nat.succ_ne_zero _), Int.mul_zero, Int.add_zero]; rfl
    | succ q =>
      rw [view_one q xs (fun c => C (c + 1)) fun c hc => h (c + 1) fun e => hc (Nat.succ.inj e), h 0 (Nat.succ_ne_zero q).symm, Int.mul_zero, Int.zero_add]; rfl

theorem view_none : ∀ (m : Nat) (C : Nat → Vec), view C (List.replicate m 0) 0 = 0
  | 0, _ => rfl
  | m + 1, C => by
    show 0 * C 0 0 + view (fun c => C (c + 1)) (List.replicate m 0) 0 = 0
    rw [view_none m, Int.zero_mul]; rfl

theorem level_at {cols : List Src} {c : Nat} {x : Src} (h : cols[c]? = some x) : level v d cols (c + 1) 0 = v x := by
  show (cols.map v).getD c 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

theorem level_out {cols : List Src} {c : Nat} (h : cols[c]? = none) : level v d cols (c + 1) 0 = 0 := by
  show (cols.map v).getD c 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

/-- Where only the column `q` has a number, an equation has only this one. -/
theorem across_one {cols : List Src} (z : List Int) (h : cols[q]? = some s) (zero : ∀ c x, cols[c]? = some x → c ≠ q → v x = 0) : across v d cols z = z.getD q 0 * v s := by
  unfold across
  rw [view_one q z _ fun c hc => ?_, level_at h]
  cases e : cols[c]? with
  | none => exact level_out e
  | some x => rw [level_at e]; exact zero c x e hc

theorem across_zero {cols : List Src} (z : List Int) (zero : ∀ x ∈ cols, v x = 0) : across v d cols z = 0 := by
  unfold across
  rw [view_one 0 z _ fun c _ => ?_]
  all_goals
    try cases e : cols[0]? with
    | none => rw [level_out e, Int.mul_zero]
    | some x => rw [level_at e, zero x (List.mem_of_getElem? e), Int.mul_zero]
  cases e : cols[c]? with
  | none => exact level_out e
  | some x => rw [level_at e]; exact zero x (List.mem_of_getElem? e)

/-- **The numbers `w / d` are the corner of the table.** -/
structure Here (w : Src → Int) (d : Int) (t : Tab) : Prop where
  pos : 0 < d
  at_ : At w d t
  zero : ∀ x ∈ t.columns, w x = 0

theorem corner (f : Fine names t) : Here (value t) t.den t := ⟨f.good.pos, corner_at f.clean f.same, fun _ h => value_column f.clean h⟩

theorem At.row (a : At v d t) {r : Eqn} (hr : r ∈ t.eqns) : t.den * v r.owner + (r.const * d + across v d t.columns r.entries) = 0 := a r hr

theorem Here.owner (h : Here w d t) {r : Eqn} (hr : r ∈ t.eqns) : t.den * w r.owner + r.const * d = 0 := by
  have := At.row h.at_ hr
  rw [across_zero _ h.zero] at this; omega

/-! ## Steps -/

/-- `M187Enough.Fine.pivot`, for any pivot. -/
theorem fine_pivot (f : Fine names t) (hp : p ∈ t.eqns) (ha : p.entries.getD q 0 ≠ 0) : Fine names (t.pivot p q) := by
  have hq := column_lt f.good hp ha
  refine ⟨f.good.pivot hp ha, f.clean.pivot f.good hp ha, f.same.pivot f.good f.clean hp ha, fun x hx => ?_, fun r hr => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact f.columns x hx
    · exact f.owners p hp
  · obtain ⟨_, _, _, hr⟩ := pivot_row hr
    rcases hr with ⟨_, _, _, ho, _⟩ | ⟨w, hw, _, ho, _⟩
    · rw [ho, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; exact f.columns _ (List.getElem_mem hq)
    · rw [ho]; exact f.owners w hw

/-- No constant is negative, but for the equation of `J`, which a step never takes. A sum of unknowns has such an equation (step M41). -/
def LowBut (J : Src) (t : Tab) : Prop := ∀ r ∈ t.eqns, r.owner ≠ J → 0 ≤ r.const

/-- **An equation for the name that is to grow**, also if it is a column and has no equation in the table. -/
structure Goal (J : Src) (t : Tab) (z : List Int) (c : Int) : Prop where
  says : ∀ v d, At v d t → t.den * v J + (c * d + across v d t.columns z) = 0

/-- **A step as `Tab.bound` takes it.** The column `q` lets `J` grow, and the equation `p` stops it first. Both names come first among those that would do. -/
structure Climb (J : Src) (t : Tab) (p : Eqn) (q : Nat) (s : Src) (z : List Int) (c : Int) : Prop where
  goal : Goal J t z c
  mem : p ∈ t.eqns
  at_ : t.columns[q]? = some s
  neg : z.getD q 0 < 0
  first : ∀ i x, t.columns[i]? = some x → z.getD i 0 < 0 → Upto s x
  pos : 0 < p.entries.getD q 0
  least : ∀ r ∈ t.eqns, 0 < r.entries.getD q 0 → p.const * r.entries.getD q 0 ≤ r.const * p.entries.getD q 0
  tie : ∀ r ∈ t.eqns, 0 < r.entries.getD q 0 → p.const * r.entries.getD q 0 = r.const * p.entries.getD q 0 → Upto p.owner r.owner

variable {z : List Int} {c : Int}

theorem Climb.nz (h : Climb J t p q s z c) : p.entries.getD q 0 ≠ 0 := Int.ne_of_gt h.pos

theorem Climb.column (h : Climb J t p q s z c) : t.columns.getD q p.owner = s := by rw [List.getD_eq_getElem?_getD, h.at_]; rfl

theorem Climb.enters (h : Climb J t p q s z c) (f : Fine names t) : s ∈ names := f.columns s (List.mem_of_getElem? h.at_)

theorem Climb.fine (h : Climb J t p q s z c) (f : Fine names t) : Fine names (t.pivot p q) := fine_pivot f h.mem h.nz

/-- The name that leaves is no column yet. -/
theorem Climb.apart (h : Climb J t p q s z c) (f : Fine names t) : p.owner ∉ t.columns := fun hm => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  have e : p.entries.getD q 0 = if q + 1 = i + 1 then -t.den else 0 := f.clean.own p h.mem i hi (q + 1)
  have h1 := h.pos
  have h2 := f.good.pos
  split at e <;> omega

/-- The columns after a step. -/
theorem Climb.mem_columns (h : Climb J t p q s z c) (f : Fine names t) {x : Src} : x ∈ (t.pivot p q).columns ↔ x = p.owner ∨ (x ∈ t.columns ∧ x ≠ s) := by
  have hq := (List.getElem?_eq_some_iff.mp h.at_).1
  show x ∈ t.columns.set q p.owner ↔ _
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    rw [List.getElem?_set] at hi
    split at hi
    · next e => subst e; exact .inl (Option.some.inj hi).symm
    · next e => exact .inr ⟨List.mem_of_getElem? hi, fun e' => e (columns_eq f.clean.nodup h.at_ (e' ▸ hi))⟩
  · rintro (rfl | ⟨hx, ne⟩)
    · exact List.mem_of_getElem? (i := q) (List.getElem?_set_self hq)
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      refine List.mem_of_getElem? (i := i) ?_
      rw [List.getElem?_set_ne fun e => ?_]
      · exact hi
      · subst e; rw [h.at_] at hi; exact ne (Option.some.inj hi).symm

/-- The direction in which the column `q` alone grows. -/
def along (t : Tab) (q : Nat) (x : Src) : Int := match t.eqns.find? (·.owner == x) with
  | some r => r.entries.getD q 0
  | none => if t.columns[q]? = some x then -t.den else 0

theorem along_owner (f : Fine names t) {r : Eqn} (hr : r ∈ t.eqns) : along t q r.owner = r.entries.getD q 0 := by
  unfold along
  cases e : t.eqns.find? (·.owner == r.owner) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp e r hr)
  | some u =>
    have ho : u.owner = r.owner := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == r.owner) e)
    exact congrArg (fun z : List Int => z.getD (q + 1) 0) (f.same u (List.mem_of_find?_eq_some e) r hr ho)

theorem along_column (f : Fine names t) {i : Nat} {x : Src} (hi : t.columns[i]? = some x) : along t q x = if i = q then -t.den else 0 := by
  unfold along
  cases e : t.eqns.find? (·.owner == x) with
  | none =>
    by_cases c : i = q
    · subst c; exact (ite_eq_left hi).trans (ite_eq_left rfl).symm
    · exact (ite_eq_right fun h => c (columns_eq f.clean.nodup hi h)).trans (ite_eq_right c).symm
  | some u =>
    have ho : u.owner = x := beq_iff_eq.mp (List.find?_some (p := fun y : Eqn => y.owner == x) e)
    have := f.clean.own u (List.mem_of_find?_eq_some e) i (by rw [ho]; exact hi) (q + 1)
    refine Eq.trans (show u.entries.getD q 0 = _ from this) ?_
    by_cases c : i = q
    · subst c; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right c, ite_eq_right fun h => c (Nat.succ.inj h).symm]

theorem along_at (f : Fine names t) (h : t.columns[q]? = some s) : At (along t q) 0 t := fun r hr => by
  show t.den * along t q r.owner + (r.const * 0 + across (along t q) 0 t.columns r.entries) = 0
  rw [across_one r.entries h fun i x hi ne => (along_column f hi).trans (ite_eq_right ne), along_owner f hr, along_column f h, ite_eq_left rfl, Int.mul_zero, Int.mul_neg, Int.mul_comm t.den]
  omega

/-- In this direction `J` grows. -/
theorem Climb.along_goal (h : Climb J t p q s z c) (f : Fine names t) : along t q J < 0 := by
  have h1 := h.goal.says _ 0 (along_at f h.at_)
  rw [across_one z h.at_ fun i x hi ne => (along_column f hi).trans (ite_eq_right ne), along_column f h.at_, ite_eq_left rfl, Int.mul_zero, Int.mul_neg] at h1
  refine Int.not_le.mp fun g => ?_
  have h2 := Int.mul_nonneg (Int.le_of_lt f.good.pos) g
  have h3 := Int.mul_pos (Int.neg_pos_of_neg h.neg) f.good.pos
  rw [Int.neg_mul] at h3
  omega

/-- So the equation of `J` never leaves. -/
theorem Climb.other (h : Climb J t p q s z c) (f : Fine names t) : p.owner ≠ J := fun e => by
  have h1 := h.along_goal f
  rw [← e, along_owner f h.mem] at h1
  have := h.pos; omega

/-- **The smallest ratio keeps the constants at 0 or more.** `M162Corner.Low.pivot`, beside the equation of `J`. -/
theorem Climb.low (h : Climb J t p q s z c) (f : Fine names t) (l : LowBut J t) : LowBut J (t.pivot p q) := by
  intro r hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  have sign : (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = 1 := ite_eq_right (Int.not_lt.mpr (Int.le_of_lt h.pos))
  have h1 := l p h.mem (h.other f)
  by_cases c : u.owner = p.owner
  · dsimp only; rw [ite_eq_left c, sign, Int.one_mul]; exact fun _ => h1
  · dsimp only; rw [ite_eq_right c, sign, Int.one_mul]
    refine fun ne => Int.ediv_nonneg ?_ (Int.le_of_lt f.good.pos)
    have h2 := l u hu ne
    rcases Int.lt_or_le 0 (u.entries.getD q 0) with b | b
    · have := h.least u hu b
      rw [Int.mul_comm (u.entries.getD q 0)]; omega
    · have h3 := Int.mul_nonneg h2 (Int.le_of_lt h.pos)
      have h4 := Int.mul_nonneg (Int.neg_nonneg_of_nonpos b) h1
      rw [Int.neg_mul] at h4; omega

/-! ## The unknown grows -/

/-- **A step never makes `J` smaller, and it makes it larger unless its constant is 0.** The number of a name stands with the other sign, so `w J` falls. -/
theorem Climb.up (h : Climb J t p q s z c) (f : Fine names t) (l : LowBut J t) {w' : Src → Int} {d' : Int} (a : Here w d t) (b : Here w' d' (t.pivot p q)) :
    w' J * d ≤ w J * d' ∧ (w' J * d = w J * d' → p.const = 0) := by
  have back := b.at_.back f.good f.same h.mem h.nz
  have only : ∀ i x, t.columns[i]? = some x → i ≠ q → w' x = 0 := fun i x hi ne =>
    b.zero x ((h.mem_columns f).mpr (.inr ⟨List.mem_of_getElem? hi, fun e => ne (columns_eq f.clean.nodup (e ▸ hi) h.at_)⟩))
  have h1 := h.goal.says w' d' back
  have h2 := At.row back h.mem
  have h3 := h.goal.says w d a.at_
  rw [across_one z h.at_ only] at h1
  rw [across_one p.entries h.at_ only, b.zero p.owner ((h.mem_columns f).mpr (.inl rfl)), Int.mul_zero, Int.zero_add] at h2
  rw [across_zero z a.zero] at h3
  have hp := l p h.mem (h.other f)
  have h4 : 0 ≤ p.const * d' := Int.mul_nonneg hp (Int.le_of_lt b.pos)
  have h5 : w' s ≤ 0 := Int.not_lt.mp fun g => by have := Int.mul_pos h.pos g; omega
  -- What `J` gains, times the denominators.
  have gain : t.den * (w J * d' - w' J * d) = z.getD q 0 * w' s * d := by
    have e1 : t.den * w' J = -(c * d') - z.getD q 0 * w' s := by omega
    have e3 : t.den * w J = -(c * d) := by omega
    rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, e1, e3, Int.sub_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc c d d', Int.mul_assoc c d' d, Int.mul_comm d d']
    omega
  have h6 : 0 ≤ z.getD q 0 * w' s * d := Int.mul_nonneg (Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt h.neg) h5) (Int.le_of_lt a.pos)
  refine ⟨Int.not_lt.mp fun g => ?_, fun e => ?_⟩
  · have := Int.mul_pos_of_neg_of_neg (Int.neg_neg_of_pos f.good.pos) (show w J * d' - w' J * d < 0 by omega)
    rw [Int.neg_mul] at this; omega
  · rw [e, Int.sub_self, Int.mul_zero] at gain
    have := (Int.mul_eq_zero.mp gain.symm).resolve_right (Int.ne_of_gt a.pos)
    have := (Int.mul_eq_zero.mp this).resolve_left (Int.ne_of_lt h.neg)
    rw [this, Int.mul_zero, Int.add_zero] at h2
    exact (Int.mul_eq_zero.mp h2).resolve_right (Int.ne_of_gt b.pos)

/-- **`len` steps from `t` to `u`.** -/
inductive Walk (J : Src) : Nat → Tab → Tab → Prop where
  | nil (t : Tab) : Walk J 0 t t
  | cons {t u : Tab} {p : Eqn} {q : Nat} {s : Src} {z : List Int} {c : Int} {len : Nat} (step : Climb J t p q s z c) (rest : Walk J len (t.pivot p q) u) : Walk J (len + 1) t u

/-- Steps with the constant 0, and all names that move are among the first `k`. -/
inductive Flat (J : Src) (names : List Src) (k : Nat) : Nat → Tab → Tab → Prop where
  | nil (t : Tab) : Flat J names k 0 t t
  | cons {t u : Tab} {p : Eqn} {q : Nat} {s : Src} {z : List Int} {c : Int} {len : Nat} (step : Climb J t p q s z c) (zero : p.const = 0) (leaves : rank names p.owner < k)
      (enters : rank names s < k) (rest : Flat J names k len (t.pivot p q) u) : Flat J names k (len + 1) t u

theorem Walk.fine : ∀ {len : Nat} {t u : Tab}, Walk J len t u → Fine names t → LowBut J t → Fine names u ∧ LowBut J u
  | _, _, _, .nil _, f, l => ⟨f, l⟩
  | _, _, _, .cons h r, f, l => r.fine (h.fine f) (h.low f l)

/-- The same numbers satisfy all tables on the way. -/
theorem Walk.at_ : ∀ {len : Nat} {t u : Tab}, Walk J len t u → Fine names t → At v d t → At v d u
  | _, _, _, .nil _, _, a => a
  | _, _, _, .cons h r, f, a => r.at_ (h.fine f) (a.forth f.good h.mem h.nz)

private theorem chain {a b c x y z : Int} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h1 : b * x ≤ a * y) (h2 : c * y ≤ b * z) : c * x ≤ a * z ∧ (c * x = a * z → b * x = a * y ∧ c * y = b * z) := by
  have e1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have e2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have r1 : c * y * x = c * x * y := Int.mul_right_comm c y x
  have r2 : b * z * x = b * x * z := Int.mul_right_comm b z x
  have r3 : a * y * z = a * z * y := Int.mul_right_comm a y z
  refine ⟨Int.le_of_mul_le_mul_right (a := y) (by omega) hy, fun e => ?_⟩
  rw [← e] at r3
  exact ⟨Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hz) (by omega), Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hx) (by omega)⟩

/-- **Over many steps `J` doesn't get smaller, and if it is the same at the end, every constant was 0.** -/
theorem Walk.up : ∀ {len : Nat} {t u : Tab}, Walk J (len + 1) t u → Fine names t → LowBut J t → ∀ {w w' : Src → Int} {d d' : Int}, Here w d t → Here w' d' u →
    w' J * d ≤ w J * d' ∧ (w' J * d = w J * d' → Flat J names names.length (len + 1) t u)
  | 0, _, _, .cons (p := p) h (.nil _), f, l, _, _, _, _, a, b =>
    have up := h.up f l a b
    ⟨up.1, fun e => .cons h (up.2 e) (rank_small (f.owners p h.mem)) (rank_small (h.enters f)) (.nil _)⟩
  | _ + 1, _, _, .cons (p := p) h r, f, l, _, _, _, _, a, b =>
    have m := corner (h.fine f)
    have h1 := h.up f l a m
    have h2 := r.up (h.fine f) (h.low f l) m b
    have h3 := chain a.pos m.pos b.pos h1.1 h2.1
    ⟨h3.1, fun e => .cons h (h1.2 (h3.2 e).1) (rank_small (f.owners p h.mem)) (rank_small (h.enters f)) (h2.2 (h3.2 e).2)⟩

/-- **If the columns are the same at the end, no step changed a number.** -/
theorem Walk.flat {len : Nat} (r : Walk J len t u) (f : Fine names t) (l : LowBut J t) (same : ∀ x, x ∈ u.columns → x ∈ t.columns) : Flat J names names.length len t u :=
  match len, r with
  | 0, .nil _ => .nil _
  | _ + 1, r =>
    have a := corner f
    (r.up f l a ⟨a.pos, r.at_ f a.at_, fun x hx => a.zero x (same x hx)⟩).2 rfl

/-! ## Without a gain one name can't leave and enter -/

/-- **A direction `v` of the table that lets `J` grow, doesn't let the first `k` names fall below 0, and leaves the columns after the name of rank `k` alone, doesn't lower this name.** `w` is the corner: a name that isn't 0 there may fall. The signs are turned round, as in `Tab`'s equations. -/
def Bars (J : Src) (names : List Src) (w : Src → Int) (k : Nat) (t : Tab) : Prop := ∀ (v : Src → Int) (x : Src), At v 0 t → v J < 0 → (∀ y ∈ names, rank names y < k → w y = 0 → v y ≤ 0) →
  (∀ y ∈ t.columns, k < rank names y → v y = 0) → x ∈ names → rank names x = k → v x ≤ 0

/-- **Where the name enters**, it is barred. -/
theorem Climb.bars (h : Climb J t p q s z c) (f : Fine names t) (a : Here w d t) (hk : rank names s = k) : Bars J names w k t := by
  intro v x hv grows low high hx hr
  obtain rfl : x = s := rank_inj hx (h.enters f) (hr.trans hk.symm)
  refine Int.not_lt.mp fun pos => ?_
  have h1 := h.goal.says v 0 hv
  have h2 : across v 0 t.columns z ≤ 0 := by
    have := view_neg 0 z (fun i => level v 0 t.columns (i + 1)) (fun i _ => -(level v 0 t.columns (i + 1) 0)) fun _ _ => rfl
    have hz := (view_pos z (fun i _ => -(level v 0 t.columns (i + 1) 0)) fun i => ?_).1
    · show view (fun i => level v 0 t.columns (i + 1)) z 0 ≤ 0; omega
    · show 0 ≤ z.getD i 0 * -(level v 0 t.columns (i + 1) 0)
      cases e : t.columns[i]? with
      | none => rw [level_out e, Int.neg_zero, Int.mul_zero]; exact Int.le_refl 0
      | some y =>
        rw [level_at e]
        have hy := List.mem_of_getElem? e
        rcases Nat.lt_trichotomy (rank names y) k with c1 | c1 | c1
        · refine Int.mul_nonneg (Int.not_lt.mp fun hn => ?_) (Int.neg_nonneg_of_nonpos (low y (f.columns y hy) c1 (a.zero y hy)))
          have := rank_upto (h.enters f) (h.first i y e hn); omega
        · obtain rfl : y = x := rank_inj (f.columns y hy) hx (c1.trans hk.symm)
          obtain rfl := columns_eq f.clean.nodup e h.at_
          rw [Int.mul_neg, ← Int.neg_mul]; exact Int.mul_nonneg (by have := h.neg; omega) (Int.le_of_lt pos)
        · rw [high y hy c1, Int.neg_zero, Int.mul_zero]; exact Int.le_refl 0
  have h3 := Int.mul_pos f.good.pos (Int.neg_pos_of_neg grows)
  rw [Int.mul_neg] at h3
  rw [Int.mul_zero] at h1
  omega

/-- **Where the name leaves without a gain**, it isn't barred: the direction of this very step lowers it. -/
theorem Climb.free (h : Climb J t p q s z c) (f : Fine names t) (a : Here w d t) (zero : p.const = 0) (hk : rank names p.owner = k) (hs : rank names s ≤ k) : ¬ Bars J names w k t := fun b => by
  have low := b (along t q) p.owner (along_at f h.at_) ?_ (fun y hy hr hw => ?_) (fun y hy hr => ?_) (f.owners p h.mem) hk
  · rw [along_owner f h.mem] at low; have := h.pos; omega
  · exact h.along_goal f
  · unfold along
    split
    · next r e =>
      have hr' := List.mem_of_find?_eq_some e
      have ho : r.owner = y := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == y) e)
      refine Int.not_lt.mp fun hn => ?_
      have hc := a.owner hr'
      rw [ho, hw, Int.mul_zero, Int.zero_add] at hc
      have hc := (Int.mul_eq_zero.mp hc).resolve_right (Int.ne_of_gt a.pos)
      have := rank_upto (f.owners p h.mem) (h.tie r hr' hn (by rw [zero, hc, Int.zero_mul, Int.zero_mul]))
      rw [ho] at this; omega
    · have := f.good.pos
      split <;> omega
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    refine (along_column f hi).trans (ite_eq_right fun e => ?_)
    subst e; rw [h.at_] at hi; cases hi; omega

/-- **A step of the names up to this one changes nothing about that.** -/
theorem Climb.bars_iff (h : Climb J t p q s z c) (f : Fine names t) (h1 : rank names p.owner ≤ k) (h2 : rank names s ≤ k) : Bars J names w k (t.pivot p q) ↔ Bars J names w k t := by
  constructor
  · refine fun b v x a grows low high => b v x (a.forth f.good h.mem h.nz) grows low fun y hy hr => ?_
    rcases (h.mem_columns f).mp hy with rfl | ⟨hy, _⟩
    · omega
    · exact high y hy hr
  · exact fun b v x a grows low high => b v x (a.back f.good f.same h.mem h.nz) grows low fun y hy hr => high y ((h.mem_columns f).mpr (.inr ⟨hy, fun e => by subst e; omega⟩)) hr

/-- After a step with the constant 0 the corner is the same. -/
theorem Climb.here (h : Climb J t p q s z c) (f : Fine names t) (a : Here w d t) (zero : p.const = 0) : Here w d (t.pivot p q) := by
  refine ⟨a.pos, a.at_.forth f.good h.mem h.nz, fun x hx => ?_⟩
  rcases (h.mem_columns f).mp hx with rfl | ⟨hx, _⟩
  · have := a.owner h.mem
    rw [zero, Int.zero_mul, Int.add_zero] at this
    exact (Int.mul_eq_zero.mp this).resolve_left (Int.ne_of_gt f.good.pos)
  · exact a.zero x hx

/-- A step of other names leaves this one where it is. -/
theorem Climb.keeps (h : Climb J t p q s z c) (f : Fine names t) {x : Src} (hp : x ≠ p.owner) (hs : x ≠ s) : x ∈ (t.pivot p q).columns ↔ x ∈ t.columns :=
  (h.mem_columns f).trans ⟨fun h => h.elim (fun e => absurd e hp) And.left, fun h => .inr ⟨h, hs⟩⟩

/-- **After it has moved, this name moves no more.** It has left and is a column, or it has entered and isn't one. -/
theorem Flat.rest {x : Src} (hx : x ∈ names) (hk : rank names x = k) : ∀ {len : Nat} {t u : Tab}, Fine names t → Here w d t → Flat J names (k + 1) len t u →
    (¬ Bars J names w k t ∧ x ∈ t.columns) ∨ (Bars J names w k t ∧ x ∉ t.columns) → (x ∈ u.columns ↔ x ∈ t.columns)
  | _, _, _, _, _, .nil t, _ => Iff.rfl
  | _, t, _, f, a, .cons (p := p) (s := s) h zero h1 h2 r, m => by
    have hp : x ≠ p.owner := fun e => m.elim (fun m => h.apart f (e ▸ m.2)) fun m => h.free f a zero (e ▸ hk) (Nat.le_of_lt_succ h2) m.1
    have hs : x ≠ s := fun e => m.elim (fun m => m.1 (h.bars f a (e ▸ hk))) fun m => m.2 (e ▸ List.mem_of_getElem? h.at_)
    have hb := h.bars_iff (w := w) f (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
    have hc := h.keeps f hp hs
    exact (r.rest hx hk (h.fine f) (h.here f a zero) (m.imp (fun m => ⟨fun b => m.1 (hb.mp b), hc.mpr m.2⟩) fun m => ⟨hb.mpr m.1, fun i => m.2 (hc.mp i)⟩)).trans hc

/-- **Steps with the constant 0 change the columns**, if there are any: the last name that moves does so once. -/
theorem Flat.moved : ∀ {k len : Nat} {t u : Tab}, Fine names t → Here w d t → Flat J names k (len + 1) t u → ∃ x ∈ names, ¬ (x ∈ u.columns ↔ x ∈ t.columns)
  | 0, _, _, _, _, _, .cons _ _ h _ _ => absurd h (Nat.not_lt_zero _)
  | k + 1, len, t, u, f, a, r => by
    have parted : ∀ {len : Nat} {t u : Tab}, Fine names t → Here w d t → Flat J names (k + 1) len t u → Flat J names k len t u ∨ ∃ x ∈ names, rank names x = k ∧ ¬ (x ∈ u.columns ↔ x ∈ t.columns) := by
      intro len t u f a r
      induction r with
      | nil t => exact .inl (.nil t)
      | @cons t u p q s z c len h zero h1 h2 r ih =>
        have f' := h.fine f
        have a' := h.here f a zero
        have hb := h.bars_iff (w := w) f (Nat.le_of_lt_succ h1) (Nat.le_of_lt_succ h2)
        have ne : p.owner ≠ s := fun e => h.apart f (e ▸ List.mem_of_getElem? h.at_)
        by_cases e : rank names p.owner = k
        · -- It leaves, and stays a column.
          have m := (h.mem_columns f).mpr (.inl rfl)
          refine .inr ⟨_, f.owners p h.mem, e, fun i => h.apart f (i.mp ((r.rest (f.owners p h.mem) e f' a' (.inl ⟨fun b => h.free f a zero e (Nat.le_of_lt_succ h2) (hb.mp b), m⟩)).mpr m))⟩
        by_cases e' : rank names s = k
        · -- It enters, and doesn't become a column again.
          have m : s ∉ (t.pivot p q).columns := fun i => ((h.mem_columns f).mp i).elim (fun e => ne e.symm) fun i => i.2 rfl
          exact .inr ⟨_, h.enters f, e', fun i => m ((r.rest (h.enters f) e' f' a' (.inr ⟨hb.mpr (h.bars f a e'), m⟩)).mp (i.mpr (List.mem_of_getElem? h.at_)))⟩
        have c1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) e
        have c2 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) e'
        exact (ih f' a').imp (.cons h zero c1 c2 ·) fun ⟨x, hx, hk, m⟩ => ⟨x, hx, hk, fun i => m (i.trans (h.keeps f (fun e => Nat.ne_of_lt c1 (e ▸ hk)) fun e => Nat.ne_of_lt c2 (e ▸ hk)).symm)⟩
    exact (parted f a r).elim (fun r => r.moved f a) fun ⟨x, hx, _, m⟩ => ⟨x, hx, m⟩

/-- **The columns never come back.** -/
theorem Walk.new {len : Nat} (r : Walk J (len + 1) t u) (f : Fine names t) (l : LowBut J t) : ¬ ∀ x, x ∈ u.columns ↔ x ∈ t.columns := fun same =>
  have ⟨x, _, h⟩ := (r.flat f l fun x => (same x).mp).moved f (corner f)
  h (same x)

/-! ## How many choices of columns there are -/

/-- The ways to take `m` of a list, in its order. -/
def picks {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, m + 1 => (picks xs m).map (x :: ·) ++ picks xs (m + 1)

/-- Their number, by Pascal's triangle. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 => choose n m + choose n (m + 1)

theorem picks_length {α : Type} : ∀ (xs : List α) (m : Nat), (picks xs m).length = choose xs.length m
  | [], 0 | _ :: _, 0 => rfl
  | [], _ + 1 => rfl
  | x :: xs, m + 1 => by
    show ((picks xs m).map (x :: ·) ++ picks xs (m + 1)).length = choose xs.length m + choose xs.length (m + 1)
    rw [List.length_append, List.length_map, picks_length xs m, picks_length xs (m + 1)]

/-- The bound by step M187's number. This one is smaller, for example 120 and not 1,024 for 3 unknowns and 7 facts. -/
theorem choose_le : ∀ (n m : Nat), choose n m ≤ 2 ^ n
  | 0, 0 => Nat.le_refl 1
  | n + 1, 0 => Nat.one_le_two_pow
  | 0, _ + 1 => Nat.zero_le _
  | n + 1, m + 1 => by
    have h1 := choose_le n m; have h2 := choose_le n (m + 1)
    show choose n m + choose n (m + 1) ≤ 2 ^ (n + 1)
    rw [Nat.pow_succ]; omega

theorem filter_picks {α : Type} (P : α → Bool) : ∀ xs : List α, xs.filter P ∈ picks xs (xs.filter P).length
  | [] => .head _
  | x :: xs => by
    have ih := filter_picks P xs
    cases e : P x with
    | true =>
      rw [List.filter_cons_of_pos e]
      exact List.mem_append_left _ (List.mem_map_of_mem ih)
    | false =>
      rw [List.filter_cons_of_neg (by rw [e]; exact Bool.false_ne_true)]
      generalize xs.filter P = ys at ih
      cases h : ys.length with
      | zero => rw [List.eq_nil_of_length_eq_zero h]; exact .head _
      | succ m => rw [h] at ih; exact List.mem_append_right _ ih

/-- A list without repetitions isn't longer than one that has all its members. -/
theorem nodup_le {α : Type} : ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, h, sub => by
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem (sub x (.head _))
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp h
    have h1 := nodup_le (ys := as ++ bs) hn fun y hy => by
      rcases List.mem_append.mp (sub y (.tail _ hy)) with m | m
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ ((List.mem_cons.mp m).resolve_left fun e => hx (e ▸ hy))
    rw [List.length_append] at h1 ⊢
    exact Nat.succ_le_succ h1

/-- The columns in the order of the names. -/
def key (names : List Src) (t : Tab) : List Src := names.filter (t.columns.contains ·)

theorem key_mem (f : Fine names t) {x : Src} : x ∈ key names t ↔ x ∈ t.columns :=
  List.mem_filter.trans ⟨fun h => List.contains_iff_mem.mp h.2, fun h => ⟨f.columns x h, List.contains_iff_mem.mpr h⟩⟩

theorem key_length (hn : names.Nodup) (f : Fine names t) : (key names t).length = t.columns.length :=
  Nat.le_antisymm (nodup_le (hn.filter _) fun _ h => (key_mem f).mp h) (nodup_le f.clean.nodup fun _ h => (key_mem f).mpr h)

theorem Walk.columns : ∀ {len : Nat} {t u : Tab}, Walk J len t u → u.columns.length = t.columns.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ r => r.columns.trans List.length_set

/-- The tables of a walk have different columns. -/
theorem Walk.keys : ∀ {len : Nat} {t u : Tab}, Walk J len t u → Fine names t → LowBut J t →
    ∃ ks : List (List Src), ks.length = len + 1 ∧ ks.Nodup ∧ ∀ k ∈ ks, ∃ m v, Walk J m t v ∧ k = key names v
  | _, t, _, .nil _, _, _ => ⟨[key names t], rfl, List.nodup_cons.mpr ⟨nofun, .nil⟩, fun _ h => ⟨0, t, .nil t, List.mem_singleton.mp h⟩⟩
  | _, t, _, .cons h r, f, l => by
    obtain ⟨ks, e, nd, all⟩ := r.keys (h.fine f) (h.low f l)
    refine ⟨key names t :: ks, congrArg (· + 1) e, List.nodup_cons.mpr ⟨fun hm => ?_, nd⟩, fun k hk => ?_⟩
    · obtain ⟨m, v, w, ek⟩ := all _ hm
      have fv := (w.fine (h.fine f) (h.low f l)).1
      exact (Walk.cons h w).new f l fun x => by rw [← key_mem fv, ← ek, key_mem f]
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨0, t, .nil t, rfl⟩
      · obtain ⟨m, v, w, ek⟩ := all k hk
        exact ⟨m + 1, v, .cons h w, ek⟩

/-- **Fewer steps than there are choices of columns among the names.** -/
theorem Walk.short {len : Nat} (hn : names.Nodup) (r : Walk J len t u) (f : Fine names t) (l : LowBut J t) : len < choose names.length t.columns.length := by
  obtain ⟨ks, e, nd, all⟩ := r.keys f l
  have := nodup_le (ys := picks names t.columns.length) nd fun k hk => by
    obtain ⟨m, v, w, rfl⟩ := all k hk
    have hl := (key_length hn (w.fine f l).1).trans w.columns
    have := filter_picks (v.columns.contains ·) names
    rwa [show (names.filter (v.columns.contains ·)).length = t.columns.length from hl] at this
  rw [picks_length] at this; omega

/-! ## The search takes such steps -/

/-- What a fold finds that keeps the better of two by an order `R`. -/
theorem fold_best {α : Type} {ok : α → Prop} {R : α → α → Prop} {f : Option α → α → Option α} (dec : ∀ a, Decidable (ok a)) (refl : ∀ a, R a a)
    (trans : ∀ a b c, ok a → ok b → ok c → R a b → R b c → R a c) (skip : ∀ b r, ¬ ok r → f b r = b) (one : ∀ r, ok r → f none r = some r)
    (two : ∀ b r, ok r → (f (some b) r = some r ∧ R r b) ∨ (f (some b) r = some b ∧ R b r)) : ∀ {rs : List α} {b : Option α} {a : α}, (∀ x, b = some x → ok x) → rs.foldl f b = some a →
    ok a ∧ (b = some a ∨ a ∈ rs) ∧ (∀ x, b = some x → R a x) ∧ ∀ r ∈ rs, ok r → R a r
  | [], b, a, hb, h => ⟨hb a h, .inl h, fun x hx => by obtain rfl : a = x := Option.some.inj (h.symm.trans hx); exact refl a, nofun⟩
  | r :: rs, b, a, hb, h => by
    match dec r with
    | isFalse c =>
      have h : rs.foldl f (f b r) = some a := h
      rw [skip b r c] at h
      obtain ⟨h1, h2, h3, h4⟩ := fold_best dec refl trans skip one two hb h
      exact ⟨h1, h2.imp_right (.tail _), h3, fun x hx ho => (List.mem_cons.mp hx).elim (fun e => absurd (e ▸ ho) c) (h4 x · ho)⟩
    | isTrue c =>
      have h : rs.foldl f (f b r) = some a := h
      cases b with
      | none =>
        rw [one r c] at h
        obtain ⟨h1, h2, h3, h4⟩ := fold_best dec refl trans skip one two (fun x e => Option.some.inj e ▸ c) h
        exact ⟨h1, .inr (h2.elim (fun e => Option.some.inj e ▸ .head _) (.tail _)), nofun, fun x hx ho => (List.mem_cons.mp hx).elim (fun e => e ▸ h3 r rfl) (h4 x · ho)⟩
      | some b =>
        have ob := hb b rfl
        rcases two b r c with ⟨e, better⟩ | ⟨e, better⟩ <;> rw [e] at h
        · obtain ⟨h1, h2, h3, h4⟩ := fold_best dec refl trans skip one two (fun x e => Option.some.inj e ▸ c) h
          exact ⟨h1, .inr (h2.elim (fun e => Option.some.inj e ▸ .head _) (.tail _)), fun x hx => Option.some.inj hx ▸ trans _ _ _ h1 c ob (h3 r rfl) better,
            fun x hx ho => (List.mem_cons.mp hx).elim (fun e => e ▸ h3 r rfl) (h4 x · ho)⟩
        · obtain ⟨h1, h2, h3, h4⟩ := fold_best dec refl trans skip one two (fun x e => Option.some.inj e ▸ ob) h
          exact ⟨h1, h2.imp_right (.tail _), h3, fun x hx ho => (List.mem_cons.mp hx).elim (fun e => e ▸ trans _ _ _ h1 ob c (h3 b rfl) better) (h4 x · ho)⟩

/-- The equation that stops the column `q` first: the smallest ratio, and of equal ratios the first name. -/
def stops (t : Tab) (q : Nat) : Option Eqn := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
  let x := r.entries.getD q 0
  if x ≤ 0 then best else match best with
  | none => some r
  | some b =>
    let y := b.entries.getD q 0
    if r.const * y < b.const * x || (r.const * y == b.const * x && Src.before r.owner b.owner) then some r else best

/-- `a` stops the column before `b` does, or they are the same. -/
def Sooner (q : Nat) (a b : Eqn) : Prop :=
  a.const * b.entries.getD q 0 < b.const * a.entries.getD q 0 ∨ (a.const * b.entries.getD q 0 = b.const * a.entries.getD q 0 ∧ Upto a.owner b.owner)

theorem Sooner.trans {a b c : Eqn} (ha : 0 < a.entries.getD q 0) (hb : 0 < b.entries.getD q 0) (hc : 0 < c.entries.getD q 0) (h1 : Sooner q a b) (h2 : Sooner q b c) : Sooner q a c := by
  have le : ∀ {a b : Eqn}, Sooner q a b → a.const * b.entries.getD q 0 ≤ b.const * a.entries.getD q 0 := fun h => h.elim Int.le_of_lt fun h => Int.le_of_eq h.1
  have h := chain hc hb ha (le h2) (le h1)
  rcases Int.lt_or_eq_of_le h.1 with g | g
  · exact .inl g
  · obtain ⟨e2, e1⟩ := h.2 g
    refine .inr ⟨g, ?_⟩
    rcases h1 with h1 | h1
    · exact absurd e1 (Int.ne_of_lt h1)
    rcases h2 with h2 | h2
    · exact absurd e2 (Int.ne_of_lt h2)
    exact h1.2.trans h2.2

theorem stops_first (h : stops t q = some p) : p ∈ t.eqns ∧ 0 < p.entries.getD q 0 ∧ ∀ r ∈ t.eqns, 0 < r.entries.getD q 0 → Sooner q p r := by
  obtain ⟨h1, h2, _, h4⟩ := fold_best (ok := fun r : Eqn => 0 < r.entries.getD q 0) (R := Sooner q) (fun _ => inferInstance) (fun a => .inr ⟨rfl, .inl rfl⟩)
    (fun _ _ _ ha hb hc => Sooner.trans ha hb hc) (fun b r c => ite_eq_left (Int.not_lt.mp c)) (fun r c => ite_eq_right (Int.not_le.mpr c)) (fun b r c => by
      dsimp only
      rw [ite_eq_right (Int.not_le.mpr c)]
      by_cases l : r.const * b.entries.getD q 0 < b.const * r.entries.getD q 0
      · exact .inl ⟨ite_eq_left (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true l))), .inl l⟩
      by_cases e : r.const * b.entries.getD q 0 = b.const * r.entries.getD q 0
      · by_cases o : Src.before r.owner b.owner = true
        · exact .inl ⟨ite_eq_left (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr e, o⟩))), .inr ⟨e, .inr o⟩⟩
        · exact .inr ⟨ite_eq_right fun g => (Bool.or_eq_true_iff.mp g).elim (fun g => l (of_decide_eq_true g)) fun g => o (Bool.and_eq_true_iff.mp g).2, .inr ⟨e.symm, upto_of_not o⟩⟩
      · exact .inr ⟨ite_eq_right fun g => (Bool.or_eq_true_iff.mp g).elim (fun g => l (of_decide_eq_true g)) fun g => e (beq_iff_eq.mp (Bool.and_eq_true_iff.mp g).1), .inl (Int.lt_iff_le_and_ne.mpr ⟨Int.not_lt.mp l, fun g => e g.symm⟩)⟩)
    (fun x e => by cases e) (show t.eqns.foldl _ none = some p from h)
  exact ⟨h2.resolve_left (fun e => by cases e), h1, h4⟩

/-- The column that `Tab.bound` lets grow next. -/
def grows (j : Nat) (t : Tab) : Option Nat := match t.eqns.find? (·.owner == .unknown j) with
  | some r => t.enters r (· < 0)
  | none => t.columns.findIdx? (· == Src.unknown j)

theorem findIdx_at {x : Src} : ∀ {l : List Src} {i : Nat}, l.findIdx? (· == x) = some i → l[i]? = some x
  | [], _, h => by cases h
  | y :: l, i, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · next e => cases h; exact congrArg some (beq_iff_eq.mp e)
    · obtain ⟨k, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact findIdx_at (l := l) h1

/-- **Each step of `Tab.bound` is a `Climb`.** -/
theorem climb {j : Nat} (f : Fine names t) (h1 : grows j t = some q) (h2 : stops t q = some p) : ∃ s z c, Climb (.unknown j) t p q s z c := by
  obtain ⟨mem, pos, best⟩ := stops_first h2
  have least : ∀ r ∈ t.eqns, 0 < r.entries.getD q 0 → p.const * r.entries.getD q 0 ≤ r.const * p.entries.getD q 0 := fun r hr c => (best r hr c).elim Int.le_of_lt fun h => Int.le_of_eq h.1
  have tie : ∀ r ∈ t.eqns, 0 < r.entries.getD q 0 → p.const * r.entries.getD q 0 = r.const * p.entries.getD q 0 → Upto p.owner r.owner := fun r hr c e =>
    (best r hr c).elim (fun h => absurd e (Int.ne_of_lt h)) And.right
  unfold grows at h1
  split at h1
  · next r e =>
    have hr := List.mem_of_find?_eq_some e
    have ho : r.owner = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) e)
    obtain ⟨s, h3, h4, h5⟩ := enters_first (f.good.wide r hr) h1
    exact ⟨s, r.entries, r.const, ⟨fun v d a => ho ▸ At.row a hr⟩, mem, h3, h4, h5, pos, least, tie⟩
  · have e := findIdx_at h1
    have hq := (List.getElem?_eq_some_iff.mp e).1
    -- The equation that says nothing: `J` is itself.
    have val : ∀ i, ((List.replicate t.columns.length (0 : Int)).set q (-t.den)).getD i 0 = if i = q then -t.den else 0 := fun i => by
      rw [getD_set _ _ _ _ (by rw [List.length_replicate]; exact hq)]
      split
      · rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    refine ⟨_, (List.replicate t.columns.length (0 : Int)).set q (-t.den), 0, ⟨fun v d a => ?_⟩, mem, e, ?_, fun i x hi hn => ?_, pos, least, tie⟩
    · unfold across
      rw [view_set _ _ _ _ _ (by rw [List.length_replicate]; exact hq), view_none, level_at e, show (List.replicate t.columns.length (0 : Int)).getD q 0 = 0 from ?_, Int.zero_mul, Int.sub_zero, Int.neg_mul]
      · omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    · rw [val, ite_eq_left rfl]; have := f.good.pos; omega
    · rw [val] at hn
      split at hn
      · next c => subst c; exact .inl (Option.some.inj (e.symm.trans hi))
      · exact absurd hn (Int.lt_irrefl 0)

/-- `Tab.bound`, one step written out. -/
theorem bound_eq (j fuel : Nat) (t : Tab) : t.bound j fuel = match grows j t, t.eqns.find? (·.owner == .unknown j) with
    | none, some r => (.bounded t r, fuel)
    | none, none => (.unbounded t, fuel)
    | some q, _ => match stops t q, fuel with
      | none, _ => (.unbounded t, fuel)
      | some _, 0 => (.spent, 0)
      | some p, fuel + 1 => (t.pivot p q).bound j fuel := by
  conv => lhs; unfold Tab.bound
  rfl

/-- **The step counter.** A search that ends has taken a walk of as many steps as it has used, and one that its limit stops has used them all and would take one more. -/
theorem bound_walk (j : Nat) : ∀ (fuel : Nat) {t : Tab} {b : Best} {left : Nat}, Fine names t → t.bound j fuel = (b, left) →
    match b with
    | .bounded u _ | .unbounded u => ∃ len, fuel = left + len ∧ Walk (.unknown j) len t u
    | .spent => ∃ u, Walk (.unknown j) (fuel + 1) t u := by
  intro fuel
  induction fuel with
  | zero =>
    intro t b left f e
    rw [bound_eq] at e
    split at e
    · cases e; exact ⟨0, rfl, .nil t⟩
    · cases e; exact ⟨0, rfl, .nil t⟩
    · next q h1 =>
      split at e
      · cases e; exact ⟨0, rfl, .nil t⟩
      · next p h2 _ => cases e; obtain ⟨s, z, c, h⟩ := climb f h1 h2; exact ⟨_, .cons h (.nil _)⟩
      · next h => cases h
  | succ fuel ih =>
    intro t b left f e
    rw [bound_eq] at e
    split at e
    · cases e; exact ⟨0, rfl, .nil t⟩
    · cases e; exact ⟨0, rfl, .nil t⟩
    · next q h1 =>
      split at e
      · cases e; exact ⟨0, rfl, .nil t⟩
      · next h => cases h
      · next p _ h2 h3 =>
        cases h3
        obtain ⟨s, z, c, h⟩ := climb f h1 h2
        have := ih (h.fine f) e
        revert this
        cases b with
        | bounded u r | unbounded u => exact fun ⟨len, e, w⟩ => ⟨len + 1, congrArg (· + 1) e, .cons h w⟩
        | spent => exact fun ⟨u, w⟩ => ⟨u, .cons h w⟩

/-! ## Names that may come twice -/

/-- Each name once. -/
def once : List Src → List Src
  | [] => []
  | x :: xs => if x ∈ once xs then once xs else x :: once xs

theorem mem_once : ∀ {xs : List Src} {x : Src}, x ∈ once xs ↔ x ∈ xs
  | [], _ => Iff.rfl
  | y :: ys, x => by
    unfold once
    split
    · next h => exact mem_once.trans ⟨.tail _, fun m => (List.mem_cons.mp m).elim (fun e => e ▸ mem_once.mp h) id⟩
    · exact List.mem_cons.trans ((or_congr_right mem_once).trans List.mem_cons.symm)

theorem once_nodup : ∀ xs : List Src, (once xs).Nodup
  | [] => .nil
  | x :: xs => by
    unfold once
    split
    · exact once_nodup xs
    · next h => exact List.nodup_cons.mpr ⟨h, once_nodup xs⟩

theorem once_length : ∀ xs : List Src, (once xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have := once_length xs
    unfold once
    split
    · exact Nat.le_succ_of_le this
    · exact Nat.succ_le_succ this

theorem choose_step : ∀ (n m : Nat), choose n m ≤ choose (n + 1) m
  | n, 0 => by cases n <;> exact Nat.le_refl 1
  | n, m + 1 => Nat.le_add_left _ _

theorem choose_mono (m : Nat) {a b : Nat} (h : a ≤ b) : choose a m ≤ choose b m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (choose_step _ m)

theorem Walk.within {len : Nat} (r : Walk J len t u) (f : Fine names t) (l : LowBut J t) : len < choose names.length t.columns.length :=
  Nat.lt_of_lt_of_le (r.short (once_nodup names) { f with columns := fun s h => mem_once.mpr (f.columns s h), owners := fun r h => mem_once.mpr (f.owners r h) } l) (choose_mono _ (once_length names))

/-! ## The search ends -/

/-- **The search for a bound ends**, from any corner where no constant is negative. With this many steps, less one, its limit never stops it. -/
theorem bound_ends {j : Nat} (f : Fine names t) (l : LowBut (.unknown j) t) {fuel : Nat} (h : choose names.length t.columns.length ≤ fuel + 1) (left : Nat) : t.bound j fuel ≠ (.spent, left) := fun e => by
  obtain ⟨u, w⟩ := bound_walk j fuel f e
  have := w.within f l
  omega

/-- **And it uses fewer steps than that**, with any limit. -/
theorem bound_uses {j : Nat} (f : Fine names t) (l : LowBut (.unknown j) t) (fuel : Nat) : fuel - (t.bound j fuel).2 < choose names.length t.columns.length := by
  have w := bound_walk j fuel f (Prod.eta (t.bound j fuel)).symm
  revert w
  generalize t.bound j fuel = r
  obtain ⟨b, left⟩ := r
  cases b with
  | bounded u r | unbounded u => exact fun ⟨len, e, w⟩ => by rw [e, Nat.add_sub_cancel_left]; exact w.within f l
  | spent => exact fun ⟨u, w⟩ => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_succ_lt (w.within f l))

/-- **The same with a limit on the size of numbers**, as the command has it: such a search says "limit of steps" only where `Tab.bound` does. -/
theorem gauge_ends {σ : Type} {g : M57Bits.Gauge σ} {j : Nat} (f : Fine names t) (l : LowBut (.unknown j) t) {fuel : Nat} (h : choose names.length t.columns.length ≤ fuel + 1) (left : Nat) (a a' : σ) :
    g.bound j fuel t a ≠ .ok ((.spent, left), a') := fun e => bound_ends f l h left (M92Joint.bound_ok e)

/-! ## The corners of a round -/

/-- **A corner of a round**, as `Tab.settle` leaves it: all of step M162's invariant, no constant below 0, and only the names of the round. -/
structure Stand (n : Nat) (gs : List Con) (st : State) (t : Tab) : Prop where
  fit : Fit n gs st t
  low : Low t
  fine : Fine (all n st) t
  width : t.columns.length = n

theorem Stand.settle {st : State} (told : Told n gs st) {fuel left : Nat} (e : (M30Bound.start n st.facts).settle fuel = (.reached u, left)) : Stand n gs st u := by
  have h := M97Rounds.settle_keeps (P := fun t => Fine (all n st) t ∧ t.columns.length = n) (fun t p q h hp ha => ⟨fine_pivot h.1 hp ha, List.length_set.trans h.2⟩) fuel
    ⟨start_fine told, by show ((List.range n).map Src.unknown).length = n; rw [List.length_map, List.length_range]⟩ e
  exact ⟨(Fit.settle told e).1, (Fit.settle told e).2, h.1, h.2⟩

/-- **From such a corner the search for an unknown's bound ends**, within the choices of `n` columns among the unknowns and facts. -/
theorem Stand.bound_ends {st : State} (h : Stand n gs st t) {j fuel : Nat} (enough : choose (n + st.facts.length) n ≤ fuel + 1) (left : Nat) : t.bound j fuel ≠ (.spent, left) :=
  M204Bound.bound_ends h.fine (fun r hr _ => h.low r hr) (by rw [all_length, h.width]; exact enough) left

/-- **And it leaves such a corner** for the next one. -/
theorem Stand.bound {st : State} (h : Stand n gs st t) (j fuel : Nat) : M97Rounds.Ends j (Stand n gs st) (t.bound j fuel).1 :=
  bound_keeps (fun t _ _ (h : Stand n gs st t) hp pos _ least => ⟨h.fit.pivot hp (Int.ne_of_gt pos), h.low.pivot h.fit.real.good hp pos least, fine_pivot h.fine hp (Int.ne_of_gt pos), List.length_set.trans h.width⟩) fuel h

/-- The table with the equation of a sum of unknowns. -/
abbrev withSum (n : Nat) (t : Tab) (dir : M41Pair.Direction) : Tab := { t with eqns := t.eqns ++ [M41Pair.objective n t dir] }

theorem Stand.sum_fine {st : State} (h : Stand n gs st t) (dir : M41Pair.Direction) (hd : ∀ cj ∈ dir, cj.2 < n) : Fine (.unknown n :: all n st) (withSum n t dir) := by
  obtain ⟨w, _, _, hr⟩ := h.fit.real.objective h.fit.plain dir hd
  have ho := M97Rounds.objective_owner n t dir
  refine ⟨hr.good, hr.clean, fun r m r' m' e => ?_, fun s m => .tail _ (h.fine.columns s m), fun r m => ?_⟩
  · by_cases c : r.owner = .unknown n
    · exact hr.lone r m r' m' c (e ▸ c)
    · have old : ∀ {x : Eqn}, x ∈ (withSum n t dir).eqns → x.owner ≠ .unknown n → x ∈ t.eqns := fun m c =>
        (List.mem_append.mp m).elim id fun m => absurd (List.mem_singleton.mp m ▸ ho) c
      exact h.fit.same r (old m c) r' (old m' (e ▸ c)) e
  · rcases List.mem_append.mp m with m | m
    · exact .tail _ (h.fine.owners r m)
    · rw [List.mem_singleton.mp m, ho]; exact .head _

/-- **The same for the bound of a sum**, whose own equation may have a constant below 0. -/
theorem Stand.sum_ends {st : State} (h : Stand n gs st t) (dir : M41Pair.Direction) (hd : ∀ cj ∈ dir, cj.2 < n) {fuel : Nat} (enough : choose (n + st.facts.length + 1) n ≤ fuel + 1) (left : Nat) :
    (withSum n t dir).bound n fuel ≠ (.spent, left) := by
  refine M204Bound.bound_ends (h.sum_fine dir hd) (fun r m ne => ?_) (by rw [List.length_cons, all_length, show (withSum n t dir).columns.length = n from h.width]; exact enough) left
  exact (List.mem_append.mp m).elim (h.low r) fun m => absurd (List.mem_singleton.mp m ▸ M97Rounds.objective_owner n t dir) ne

end Cleap.Bridge.M204Bound
