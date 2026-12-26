import Cleap.Bridge.M95Bound

/-!
# Cleap.Bridge.M95Reach: the bound for every table that pivots lead to (step M95)

doc/TASK-LEAN-AFTER-867.md M95; doc/reports/REPORT-M95.md. `M95Bound.Near` is an invariant. Here it gets a beginning, and the finder's own steps.

* `Near.objective`: step M41's sum as one more equation keeps the invariant.
* `First`, `First.near`: a first table, with any positive denominator, has it.
* `Reach t k u`: `u` comes from `t` by `k` pivots at any rows and any entries other than 0, with equations left out and sums added on the way.
* `Reach.bound`: **with `j` solved names among the columns, `D ^ j · |z| ≤ most (j + 1)` for each number `z`.** `j ≤ k`, and `j` is at most the number of columns.
* `start_dense`, `start_sparse`, `start_bits`: the same from a list of facts, as each round of the finder starts.
* `settle_reach`, `bound_reach`: the simplex method of steps M30 and M41 stays among these tables.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M95Reach

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits (numbers Wide enters_ok leaves_pos)
open Cleap.Bridge.M87Exact
open Cleap.Bridge.M95Minors
open Cleap.Bridge.M95Bound

variable {n D : Nat} {Z : Size n D} {N : Names n D}

/-! ## Sums of unknowns -/

theorem norm_more (c : Int) : ∀ (n : Nat) (v u : Vec), norm n (fun i => v i + c * u i) ≤ norm n v + c.natAbs * norm n u
  | 0, _, _ => Nat.zero_le _
  | n + 1, v, u => by
    have h1 := norm_more c n (fun i => v (i + 1)) fun i => u (i + 1)
    have h2 : (v 0 + c * u 0).natAbs ≤ (v 0).natAbs + c.natAbs * (u 0).natAbs := by rw [← Int.natAbs_mul]; exact Int.natAbs_add_le ..
    show (v 0 + c * u 0).natAbs + norm n (fun i => v (i + 1) + c * u (i + 1)) ≤ (v 0).natAbs + norm n _ + c.natAbs * ((u 0).natAbs + norm n _)
    rw [Nat.mul_add]; omega

theorem norm_null : ∀ n : Nat, norm n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by show 0 + norm n (fun _ => 0) = 0; rw [norm_null n]

/-- If the product of the columns is not 0, then a name stands there once at most. -/
theorem marked (c : Int) (s : Src) (U : Vec) (i : Nat) : ∀ (xs : List (Option Src × Vec)) (cols : List Src), xs.map (·.1) = cols.map some →
    (∀ x ∈ xs, x.1 = some s → x.2 = U) → ¬ (∀ m, wedges n (xs.map (·.2)) m = 0) →
    view (at_ (xs.map (·.2))) (cols.map fun t => if t == s then -c else 0) i = if s ∈ cols then -c * U i else 0
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], h, _, _ => nomatch h
  | x :: xs, t :: ts, h, hU, hz => by
    have h1 : x.1 = some t := (List.cons.inj h).1
    have h2 : xs.map (·.1) = ts.map some := (List.cons.inj h).2
    have ih := marked c s U i xs ts h2 (fun x hx => hU x (.tail _ hx)) fun h => hz fun m => by
      show wedge n x.2 (wedges n (xs.map (·.2))) m = 0
      rw [show wedges n (xs.map (·.2)) = fun _ => 0 from funext h]; exact wedge_zero ..
    show (if t == s then -c else 0) * x.2 i + view (at_ (xs.map (·.2))) (ts.map fun t => if t == s then -c else 0) i = _
    rw [ih]
    by_cases e : t = s
    · have hs : s ∉ ts := fun hs => hz fun m => by
        have : some s ∈ xs.map (·.1) := by rw [h2]; exact List.mem_map_of_mem hs
        obtain ⟨y, hy, e1⟩ := List.mem_map.mp this
        have h3 := repeated (n := n) (f := (·.2)) hy m
        rw [hU y (.tail _ hy) e1] at h3
        show wedge n x.2 (wedges n (xs.map (·.2))) m = 0
        rw [hU x (.head _) (h1.trans (congrArg some e))]; exact h3
      rw [ite_eq_left (beq_iff_eq.mpr e), ite_eq_right hs, ite_eq_left (e ▸ .head _), hU x (.head _) (h1.trans (congrArg some e)), Int.add_zero]
    · rw [ite_eq_right fun h => e (beq_iff_eq.mp h), Int.zero_mul, Int.zero_add]
      by_cases hs : s ∈ ts
      · rw [ite_eq_left hs, ite_eq_left (.tail _ hs)]
      · rw [ite_eq_right hs, ite_eq_right fun h => by
          cases h with
          | head => exact e rfl
          | tail _ h => exact hs h]

/-- The sum of the absolute coefficients. -/
def weight (dir : M41Pair.Direction) : Nat := (dir.map fun (c, _) => c.natAbs).sum

/-- **Step M41's sum keeps the invariant**, if its unknowns are unsolved names and its own name is not. -/
theorem Near.objective {K : Nat} {t : Tab} (h : Near Z N K t) (g : Good t) (hK : 0 < K) (place : Nat) (dir : M41Pair.Direction)
    (hs : ∀ cj ∈ dir, N.solved (some (.unknown cj.2)) = false) (hp : N.solved (some (.unknown place)) = true) (hw : weight dir * D ≤ Z.cap) :
    Near Z N K { t with eqns := t.eqns ++ [M41Pair.objective place t dir] } := by
  obtain ⟨xs, h1, h2, h3, h4⟩ := h
  have hd : t.den ≠ 0 := Int.ne_of_gt g.pos
  have hz : ¬ ∀ m, wedges n (xs.map (·.2)) m = 0 := fun h => by
    rw [h (full n)] at h3
    exact Nat.ne_of_gt (Nat.mul_pos (Int.natAbs_pos.mpr hd) hK) h3.symm
  have key : ∀ (dir : M41Pair.Direction) (z : Eqn) (w : Vec) (W : Nat), (∀ cj ∈ dir, N.solved (some (.unknown cj.2)) = false) → z.entries.length = t.columns.length →
      norm n w ≤ W → (∀ i, t.den * w i + view (at_ (xs.map (·.2))) (numbers z) i = 0) →
      let u := dir.foldl (init := z) fun z (c, j) => match t.eqns.find? (·.owner == .unknown j) with
        | some r => (⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩ : Eqn)
        | none => ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩
      u.owner = z.owner ∧ ∃ w, norm n w ≤ W + weight dir * D ∧ ∀ i, t.den * w i + view (at_ (xs.map (·.2))) (numbers u) i = 0 := by
    intro dir
    induction dir with
    | nil => intro z w W _ _ h5 h6; exact ⟨rfl, w, Nat.le_trans h5 (Nat.le_add_right ..), h6⟩
    | cons cj dir ih =>
      obtain ⟨c, j⟩ := cj
      intro z w W hs hl h5 h6
      have hj : N.solved (some (.unknown j)) = false := hs _ (.head _)
      have total : W + weight ((c, j) :: dir) * D = W + c.natAbs * D + weight dir * D := by
        show W + (c.natAbs + weight dir) * D = _
        rw [Nat.add_mul, Nat.add_assoc]
      -- A vector of norm `D` at most, times `c`, is added.
      have grow : ∀ u : Vec, norm n u ≤ D → norm n (fun i => w i + c * u i) ≤ W + c.natAbs * D := fun u hu =>
        Nat.le_trans (norm_more c n w u) (Nat.add_le_add h5 (Nat.mul_le_mul_left _ hu))
      dsimp only
      rw [List.foldl_cons, total]
      dsimp only
      cases e : t.eqns.find? (·.owner == .unknown j) with
      | some r =>
        have hr := List.mem_of_find?_eq_some e
        have ho : r.owner = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) e)
        obtain ⟨v, hv, h7⟩ := h4 r hr
        have hl' : z.entries.length = r.entries.length := hl.trans (g.wide r hr).symm
        have hv' : norm n v ≤ D := by
          have : N.solved (some r.owner) = false := by rw [ho]; exact hj
          have e2 : v = N.base (some r.owner) := hv.2 this
          rw [e2]; exact N.light _ this
        refine ih ⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩ (fun i => w i + c * v i) _
          (fun cj h => hs cj (.tail _ h)) (by show (z.entries.zipWith _ r.entries).length = _; rw [List.length_zipWith, ← hl', Nat.min_self, hl]) (grow v hv') fun i => ?_
        have h8 := view_zip 1 1 c (fun x y => x + c * y) i (at_ (xs.map (·.2))) (numbers z) (numbers r) (congrArg (· + 1) hl') fun xy _ => by
          rw [Int.one_mul, Int.one_mul]
        rw [Int.one_mul, Int.one_mul] at h8
        show t.den * (w i + c * v i) + view _ ((numbers z).zipWith (fun x y => x + c * y) (numbers r)) i = 0
        rw [h8, Int.mul_add, Int.mul_left_comm t.den c, show view (at_ (xs.map (·.2))) (numbers z) i = -(t.den * w i) by have := h6 i; omega,
          show view (at_ (xs.map (·.2))) (numbers r) i = -(t.den * v i) by have := h7 i; omega, Int.mul_neg]
        omega
      | none =>
        cases xs with
        | nil => cases h1
        | cons x xs =>
          have h1' : xs.map (·.1) = t.columns.map some := (List.cons.inj h1).2
          have mk := fun i => marked (n := n) c (.unknown j) (N.base (some (.unknown j))) i xs t.columns h1'
            (fun x hx e => by have := (h2 x (.tail _ hx)).2; rw [e] at this; exact this hj) fun h => hz fun m => by
              show wedge n x.2 (wedges n (xs.map (·.2))) m = 0
              rw [show wedges n (xs.map (·.2)) = fun _ => 0 from funext h]; exact wedge_zero ..
          refine ih ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩
            (fun i => w i + c * (if Src.unknown j ∈ t.columns then N.base (some (.unknown j)) else zero) i) _
            (fun cj h => hs cj (.tail _ h)) (by show (z.entries.zipWith _ t.columns).length = _; rw [List.length_zipWith, hl, Nat.min_self]) (grow _ ?_) fun i => ?_
          · split
            · exact N.light _ hj
            · exact Nat.le_trans (Nat.le_of_eq (norm_null n)) (Nat.zero_le _)
          · have h8 := view_mark t.den c i (.unknown j) z.entries t.columns (at_ (xs.map (·.2))) hl
            have h9 : t.den * w i + (z.const * x.2 i + view (at_ (xs.map (·.2))) z.entries i) = 0 := h6 i
            show t.den * (w i + c * _) + (z.const * x.2 i + view (at_ (xs.map (·.2))) (z.entries.zipWith _ t.columns) i) = 0
            rw [h8, mk i, Int.mul_add]
            have e : c * (if Src.unknown j ∈ t.columns then N.base (some (.unknown j)) else zero) i =
                -(if Src.unknown j ∈ t.columns then -c * N.base (some (.unknown j)) i else 0) := by
              split
              · rw [Int.neg_mul, Int.neg_neg]
              · exact Int.mul_zero c
            rw [e, Int.mul_neg]; omega
  refine ⟨xs, h1, h2, h3, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact h4 r hr
  · rw [List.mem_singleton.mp hr]
    obtain ⟨ho, w, h5, h6⟩ := key dir ⟨.unknown place, t.columns.map fun _ => 0, 0⟩ zero 0 hs (List.length_map _) (Nat.le_of_eq (norm_null n)) fun i => by
      show t.den * 0 + (0 * _ + view _ (t.columns.map fun _ => 0) i) = 0
      rw [view_zeros i _ _ fun x hx => by obtain ⟨_, _, e⟩ := List.mem_map.mp hx; exact e.symm]; omega
    rw [Nat.zero_add] at h5
    refine ⟨w, ⟨Z.light w (Nat.le_trans h5 hw), fun e => ?_⟩, h6⟩
    have ho : (M41Pair.objective place t dir).owner = .unknown place := ho
    dsimp only at e
    rw [ho, hp] at e; cases e

/-! ## The first table -/

/-- The names of `t`'s columns are unsolved, and the vector of the `i`-th is `D` at the place `i`. -/
def names (D : Nat) (t : Tab) : Names (t.columns.length + 1) D where
  solved s := !(heads t).contains s
  base s := unit D ((heads t).idxOf s)
  light _ _ := unit_norm D _ _
  constant := by show (!(none :: t.columns.map some).contains none) = false; rw [List.contains_cons]; rfl

/-- The vector of an equation's owner in a first table. -/
def vector (r : Eqn) : Vec := fun i => -(numbers r).getD i 0

/-- **What a first table has to be.** An equation may belong to a column only if it says nothing new, as `0 ≤ y` does. -/
structure First (D : Nat) (t : Tab) : Prop where
  good : Good t
  den : t.den = D
  nodup : t.columns.Nodup
  own : ∀ r ∈ t.eqns, r.owner ∈ t.columns → vector r = unit D ((heads t).idxOf (some r.owner))

theorem view_congr (i : Nat) : ∀ (z : List Int) (C E : Nat → Vec), (∀ c, c < z.length → C c i = E c i) → view C z i = view E z i
  | [], _, _, _ => rfl
  | x :: xs, C, E, h => by
    show x * C 0 i + _ = x * E 0 i + _
    rw [h 0 (Nat.succ_pos _), view_congr i xs (fun c => C (c + 1)) (fun c => E (c + 1)) fun c hc => h (c + 1) (Nat.succ_lt_succ hc)]

theorem view_units (D : Int) (i : Nat) : ∀ (z : List Int) (s : Nat), view (fun c => unit D (c + s)) z i = D * if s ≤ i then z.getD (i - s) 0 else 0
  | [], s => by show 0 = _; split <;> exact (Int.mul_zero D).symm
  | x :: xs, s => by
    have e : (fun c => unit D (c + 1 + s)) = fun c => unit D (c + (s + 1)) := funext fun c => by rw [Nat.add_right_comm, Nat.add_assoc]
    show x * unit D (0 + s) i + view (fun c => unit D (c + 1 + s)) xs i = _
    rw [e, view_units D i xs (s + 1), Nat.zero_add]
    unfold unit
    rcases Nat.lt_trichotomy s i with h | h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [ite_eq_right (Nat.ne_of_gt h), ite_eq_left (Nat.succ_le_of_lt h), ite_eq_left (Nat.le_of_lt h), show i - s = k + 1 by omega, show i - (s + 1) = k by omega,
        List.getD_cons_succ, Int.mul_zero, Int.zero_add]
    · rw [ite_eq_left h.symm, ite_eq_right (by omega), ite_eq_left (Nat.le_of_eq h), show i - s = 0 by omega, List.getD_cons_zero, Int.mul_zero, Int.add_zero, Int.mul_comm]
    · rw [ite_eq_right (Nat.ne_of_lt h), ite_eq_right (by omega), ite_eq_right (by omega), Int.mul_zero, Int.mul_zero]; rfl

theorem heads_nodup {t : Tab} (h : t.columns.Nodup) : (heads t).Nodup := by
  refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
  · obtain ⟨_, _, e⟩ := List.mem_map.mp h; cases e
  · exact List.pairwise_map.mpr (h.imp fun h e => h (Option.some.inj e))

/-- **A first table has the invariant.** -/
theorem First.near {t : Tab} (h : First D t) (Z : Size (t.columns.length + 1) D) (hD : D ≤ Z.cap) (hs : ∀ r ∈ t.eqns, Z.small (vector r)) :
    Near Z (names D t) (D ^ t.columns.length) t := by
  have hl : (heads t).length = t.columns.length + 1 := congrArg (· + 1) (List.length_map _)
  let xs := (List.range (t.columns.length + 1)).map fun i => ((heads t).getD i none, unit D i)
  have e2 : xs.map (·.2) = (List.range (t.columns.length + 1)).map (unit D) := by rw [List.map_map]; rfl
  refine ⟨xs, ?_, fun x hx => ?_, ?_, fun r hr => ⟨vector r, ⟨hs r hr, fun e => ?_⟩, fun i => ?_⟩⟩
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hi : i < t.columns.length + 1
    · rw [List.getElem?_range hi, List.getElem?_eq_getElem (hl ▸ hi)]
      show some ((heads t).getD i none) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hi)]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]; rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi : i < (heads t).length := hl ▸ List.mem_range.mp hi
    refine ⟨Z.light _ (Nat.le_trans (unit_norm D _ i) hD), fun _ => ?_⟩
    show unit D i = unit D ((heads t).idxOf ((heads t).getD i none))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    show _ = unit D ((heads t).idxOf (heads t)[i])
    rw [(heads_nodup h.nodup).idxOf_getElem]
  · rw [e2, units_det, h.den, Int.natAbs_pow, Int.natAbs_natCast, Nat.pow_succ, Nat.mul_comm]
  · refine h.own r hr ?_
    have e : (heads t).contains (some r.owner) = true := by
      have e : (!(heads t).contains (some r.owner)) = false := e
      cases c : (heads t).contains (some r.owner) with
      | true => rfl
      | false => rw [c] at e; cases e
    cases List.contains_iff_mem.mp e with
    | tail _ h => obtain ⟨_, h, e⟩ := List.mem_map.mp h; cases e; exact h
  · have hw : (numbers r).length = t.columns.length + 1 := congrArg (· + 1) (h.good.wide r hr)
    rw [e2, view_congr i (numbers r) _ (fun c => unit D (c + 0)) fun c hc => by
      unfold at_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hw ▸ hc)]; rfl]
    rw [view_units, ite_eq_left (Nat.zero_le i), h.den]
    show (D : Int) * -_ + _ = 0
    rw [Int.mul_neg, Nat.sub_zero]; omega

/-! ## Every table that pivots lead to -/

/-- **`u` comes from `t` by `k` pivots**, at any equation and any entry other than 0. On the way, equations may be left out, and sums of the first
columns' unknowns may be added, with absolute coefficients of at most `w` together. The sums have the name of the unknown `place`. -/
inductive Reach (place w : Nat) (t : Tab) : Nat → Tab → Prop
  | refl : Reach place w t 0 t
  | pivot {k : Nat} {u : Tab} (h : Reach place w t k u) {p : Eqn} (hp : p ∈ u.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : Reach place w t (k + 1) (u.pivot p q)
  | sub {k : Nat} {u v : Tab} (h : Reach place w t k u) (hd : v.den = u.den) (hc : v.columns = u.columns) (hs : ∀ r ∈ v.eqns, r ∈ u.eqns) : Reach place w t k v
  | objective {k : Nat} {u : Tab} (h : Reach place w t k u) (dir : M41Pair.Direction) (hd : ∀ cj ∈ dir, Src.unknown cj.2 ∈ t.columns) (hw : weight dir ≤ w) :
      Reach place w t k { u with eqns := u.eqns ++ [M41Pair.objective place u dir] }

variable {place w k : Nat} {t u : Tab}

/-- Half of `List.countP_eq_zero`, without the axiom of choice. -/
theorem count_none {α : Type} {f : α → Bool} : ∀ {xs : List α}, (∀ x ∈ xs, ¬ f x = true) → xs.countP f = 0
  | [], _ => rfl
  | x :: xs, h => by rw [List.countP_cons_of_neg (h x (.head _))]; exact count_none fun y hy => h y (.tail _ hy)

theorem Reach.good (h : Reach place w t k u) (g : Good t) : Good u ∧ u.columns.length = t.columns.length := by
  induction h with
  | refl => exact ⟨g, rfl⟩
  | pivot _ hp ha ih => exact ⟨ih.1.pivot hp ha, List.length_set.trans ih.2⟩
  | sub _ hd hc hs ih => exact ⟨ih.1.sub hd hc hs, hc ▸ ih.2⟩
  | objective _ dir _ _ ih => exact ⟨ih.1.objective place dir, ih.2⟩

theorem Reach.near (h : Reach place w t k u) (hf : First D t) (hD : 0 < D) (Z : Size (t.columns.length + 1) D) (hc : max w 1 * D ≤ Z.cap)
    (hs : ∀ r ∈ t.eqns, Z.small (vector r)) (hp : Src.unknown place ∉ t.columns) :
    Near Z (names D t) (D ^ t.columns.length) u ∧ (names D t).count u ≤ k := by
  have known : ∀ s, s ∈ t.columns → (names D t).solved (some s) = false := fun s h => by
    show (!(heads t).contains (some s)) = false
    have e : (heads t).contains (some s) = true := List.contains_iff_mem.mpr (.tail _ (List.mem_map_of_mem h))
    rw [e]; rfl
  induction h with
  | refl =>
    refine ⟨hf.near Z (Nat.le_trans (Nat.le_mul_of_pos_left D (Nat.le_max_right w 1)) hc) hs, Nat.le_of_eq ?_⟩
    refine count_none fun s h => ?_
    show ¬ (!(heads t).contains s) = true
    rw [List.contains_iff_mem.mpr h]; exact Bool.false_ne_true
  | pivot h hp ha ih =>
    exact ⟨ih.1.pivot (h.good hf.good).1 hp ha, Nat.le_trans (Names.count_pivot ..) (Nat.succ_le_succ ih.2)⟩
  | sub _ hd hc hs ih =>
    refine ⟨ih.1.sub hd hc hs, ?_⟩
    unfold Names.count heads at ih ⊢; rw [hc]; exact ih.2
  | objective h dir hd hw ih =>
    refine ⟨Near.objective ih.1 (h.good hf.good).1 (Nat.pow_pos hD) place dir (fun cj h => known _ (hd cj h)) ?_ ?_, ih.2⟩
    · show (!(heads t).contains (some (Src.unknown place))) = true
      cases c : (heads t).contains (some (Src.unknown place)) with
      | false => rfl
      | true =>
        cases List.contains_iff_mem.mp c with
        | tail _ h => obtain ⟨_, h, e⟩ := List.mem_map.mp h; cases e; exact absurd h hp
    · exact Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_trans hw (Nat.le_max_left w 1))) hc

/-- The number of `u`'s columns that are not columns of `t`: what is solved for now. -/
def solved (t u : Tab) : Nat := (heads u).countP fun s => !(heads t).contains s

/-- **The bound.** `D` is the first table's denominator, `most` one of `Size.dense` and `Size.sparse`. -/
theorem Reach.bound (h : Reach place w t k u) (hf : First D t) (hD : 0 < D) (Z : Size (t.columns.length + 1) D) (hc : max w 1 * D ≤ Z.cap)
    (hs : ∀ r ∈ t.eqns, Z.small (vector r)) (hp : Src.unknown place ∉ t.columns) :
    solved t u ≤ min k t.columns.length ∧ D ^ solved t u * u.den.natAbs ≤ D * Z.most (solved t u) ∧
      ∀ r ∈ u.eqns, ∀ z ∈ numbers r, D ^ solved t u * z.natAbs ≤ Z.most (solved t u + 1) := by
  obtain ⟨h1, h2⟩ := h.near hf hD Z hc hs hp
  obtain ⟨g, hl⟩ := h.good hf.good
  exact ⟨Nat.le_min.mpr ⟨h2, hl ▸ (names D t).count_le u⟩, Near.bound (N := names D t) hD (by rw [hl]; exact h1) g⟩

/-! ## From facts -/

/-- A fact with the name of an unknown is that the unknown is at least 0. So step M23 reads such names. -/
def Honest (n : Nat) (facts : List (Src × Row)) : Prop := ∀ f ∈ facts, f.2.1.length = n ∧ ∀ j, j < n → f.1 = .unknown j → f.2 = (AbsCases.unit n j (-1), 0)

theorem unknown_mem {n j : Nat} : Src.unknown j ∈ (List.range n).map Src.unknown ↔ j < n :=
  ⟨fun h => by obtain ⟨i, h, e⟩ := List.mem_map.mp h; cases e; exact List.mem_range.mp h, fun h => List.mem_map_of_mem (List.mem_range.mpr h)⟩

theorem unit_getD : ∀ (n j : Nat) (c : Int) (i : Nat), j < n → (AbsCases.unit n j c).getD i 0 = if i = j then c else 0
  | 0, _, _, _, h => nomatch h
  | n + 1, 0, c, 0, _ => rfl
  | n + 1, 0, c, i + 1, _ => by
    show (List.replicate n (0 : Int)).getD i 0 = _
    rw [ite_eq_right (Nat.succ_ne_zero i), List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | n + 1, j + 1, c, 0, _ => (ite_eq_right (Nat.succ_ne_zero j).symm).symm
  | n + 1, j + 1, c, i + 1, h => by
    show (AbsCases.unit n j c).getD i 0 = _
    rw [unit_getD n j c i (Nat.lt_of_succ_lt_succ h)]; simp only [Nat.succ_inj]

/-- `List.nodup_range` without the axiom of choice. -/
theorem range_nodup : ∀ n : Nat, (List.range n).Nodup
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ_eq_map]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.pairwise_map.mpr ((range_nodup n).imp fun h e => h (Nat.succ.inj e))⟩
    obtain ⟨_, _, e⟩ := List.mem_map.mp h; cases e

/-- **Each round of the finder begins with such a table.** -/
theorem start_first {n : Nat} {facts : List (Src × Row)} (h : Honest n facts) : First 1 (start n facts) := by
  have nd : (start n facts).columns.Nodup := List.pairwise_map.mpr ((range_nodup n).imp fun h e => h (by cases e; rfl))
  refine ⟨start_good fun f hf => (h f hf).1, rfl, nd, fun r hr ho => ?_⟩
  obtain ⟨⟨s, r⟩, hf, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, hj, e⟩ := List.mem_map.mp ho
  have hj := List.mem_range.mp hj
  cases (show s = .unknown j from e.symm)
  cases ((h _ hf).2 j hj rfl : r = _)
  have e : (heads (start n facts)).idxOf (some (.unknown j)) = j + 1 := by
    have hl : j + 1 < (heads (start n facts)).length := by
      show _ < (((List.range n).map Src.unknown).map some).length + 1
      rw [List.length_map, List.length_map, List.length_range]; exact Nat.succ_lt_succ hj
    have h1 := (heads_nodup nd).idxOf_getElem (j + 1) hl
    have h2 : (heads (start n facts))[j + 1]? = some (some (.unknown j)) := by
      show (((List.range n).map Src.unknown).map some)[j]? = _
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj]; rfl
    rw [List.getElem?_eq_getElem hl] at h2
    rw [Option.some.inj h2] at h1; exact h1
  show vector _ = unit 1 ((heads (start n facts)).idxOf (some (.unknown j)))
  rw [e]
  funext i
  cases i with
  | zero => show -(-0 : Int) = if 0 = j + 1 then 1 else 0; rw [ite_eq_right (Nat.succ_ne_zero j).symm]; rfl
  | succ i =>
    show -(AbsCases.unit n j (-1)).getD i 0 = if i + 1 = j + 1 then 1 else 0
    rw [unit_getD n j _ i hj]; simp only [Nat.succ_inj]; split <;> rfl

/-- The sum of a row's absolute numbers, with its constant. -/
def total (r : Row) : Nat := r.2.natAbs + (r.1.map Int.natAbs).sum

theorem norm_list : ∀ (n : Nat) (xs : List Int), norm n (fun i => -xs.getD i 0) ≤ (xs.map Int.natAbs).sum
  | 0, _ => Nat.zero_le _
  | n + 1, [] => Nat.le_of_eq (norm_null (n + 1))
  | n + 1, x :: xs => by
    show (-x).natAbs + norm n (fun i => -xs.getD i 0) ≤ x.natAbs + (xs.map Int.natAbs).sum
    rw [Int.natAbs_neg]; exact Nat.add_le_add_left (norm_list n xs) _

theorem pow_mono {b i j : Nat} (h : i ≤ j) (hb : 1 ≤ b) : b ^ i ≤ b ^ j := Nat.pow_le_pow_right hb h

theorem factorial_mono {i j : Nat} (h : i ≤ j) : factorial i ≤ factorial j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- One statement for both bounds. -/
theorem start_bound {n place w k : Nat} {facts : List (Src × Row)} {u : Tab} (h : Reach place w (start n facts) k u) (hf : Honest n facts) (hp : n ≤ place)
    (Z : Size ((start n facts).columns.length + 1) 1) (hc : max w 1 ≤ Z.cap) (hs : ∀ r ∈ (start n facts).eqns, Z.small (vector r)) :
    solved (start n facts) u ≤ min k n ∧ ∀ z ∈ M57Bits.Tab.all u, z.natAbs ≤ Z.most (solved (start n facts) u + 1) := by
  have hl : (start n facts).columns.length = n := (List.length_map _).trans List.length_range
  obtain ⟨h1, h2, h3⟩ := h.bound (start_first hf) Nat.one_pos Z (by rw [Nat.mul_one]; exact hc) hs fun h => absurd (unknown_mem.mp h) (Nat.not_lt.mpr hp)
  rw [hl] at h1
  simp only [Nat.one_pow, Nat.one_mul] at h2 h3
  refine ⟨h1, fun z hz => ?_⟩
  cases hz with
  | head => refine Nat.le_trans h2 ?_; have := Z.more (solved (start n facts) u); rw [Nat.one_mul] at this; exact this
  | tail _ hz => obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz; exact h3 r hr z hz

/-- **The brief's bound, with the solved unknowns in place of the pivots.** The facts' numbers, 1 and the weight `w` of a sum are at most `B`. Then each number of
each table is at most `(j + 1)! · B ^ (j + 1)`, where `j` unknowns are solved for now. That is at most the number of pivots, and at most the number of unknowns. -/
theorem start_dense {n place w k B : Nat} {facts : List (Src × Row)} {u : Tab} (h : Reach place w (start n facts) k u) (hf : Honest n facts) (hp : n ≤ place)
    (hw : max w 1 ≤ B) (hB : ∀ f ∈ facts, f.2.2.natAbs ≤ B ∧ ∀ c ∈ f.2.1, c.natAbs ≤ B) :
    solved (start n facts) u ≤ min k n ∧
      ∀ z ∈ M57Bits.Tab.all u, z.natAbs ≤ factorial (solved (start n facts) u + 1) * B ^ (solved (start n facts) u + 1) := by
  refine start_bound h hf hp (Size.dense _ 1 B (Nat.le_trans (Nat.le_max_right ..) hw)) hw fun r hr i _ => ?_
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hr
  show (-(((-f.2.2) :: f.2.1).getD i 0)).natAbs ≤ B
  rw [Int.natAbs_neg]
  cases i with
  | zero => show (-f.2.2).natAbs ≤ B; rw [Int.natAbs_neg]; exact (hB f hm).1
  | succ i =>
    show (f.2.1.getD i 0).natAbs ≤ B
    rw [List.getD_eq_getElem?_getD]
    cases e : f.2.1[i]? with
    | none => exact Nat.zero_le _
    | some c => exact (hB f hm).2 c (List.mem_of_getElem? e)

/-- **The same with the sums `L` of the facts' rows, without a factorial.** -/
theorem start_sparse {n place w k L : Nat} {facts : List (Src × Row)} {u : Tab} (h : Reach place w (start n facts) k u) (hf : Honest n facts) (hp : n ≤ place)
    (hw : max w 1 ≤ L) (hL : ∀ f ∈ facts, total f.2 ≤ L) :
    solved (start n facts) u ≤ min k n ∧ ∀ z ∈ M57Bits.Tab.all u, z.natAbs ≤ L ^ (solved (start n facts) u + 1) := by
  refine start_bound h hf hp (Size.sparse _ 1 L (Nat.le_trans (Nat.le_max_right ..) hw)) hw fun r hr => ?_
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hr
  refine Nat.le_trans (norm_list _ ((-f.2.2) :: f.2.1)) ?_
  show (-f.2.2).natAbs + _ ≤ L
  rw [Int.natAbs_neg]; exact hL f hm

/-- **A limit that is known before the first pivot**: `n + 1` times the length of `L`, in bits, whatever the pivots are. -/
theorem start_bits {n place w k b : Nat} {facts : List (Src × Row)} {u : Tab} (h : Reach place w (start n facts) k u) (hf : Honest n facts) (hp : n ≤ place)
    (hw : max w 1 < 2 ^ b) (hL : ∀ f ∈ facts, total f.2 < 2 ^ b) : ∀ z ∈ M57Bits.Tab.all u, z.natAbs < 2 ^ (b * (min k n + 1)) := by
  intro z hz
  have pos : 0 < 2 ^ b := Nat.pow_pos Nat.two_pos
  obtain ⟨h1, h2⟩ := start_sparse (L := 2 ^ b - 1) h hf hp (Nat.le_sub_one_of_lt hw) fun f hm => Nat.le_sub_one_of_lt (hL f hm)
  have hb : 1 ≤ 2 ^ b - 1 := Nat.le_trans (Nat.le_max_right w 1) (Nat.le_sub_one_of_lt hw)
  refine Nat.lt_of_le_of_lt (Nat.le_trans (h2 z hz) (pow_mono (Nat.succ_le_succ h1) hb)) ?_
  rw [Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.sub_lt pos Nat.one_pos) (Nat.succ_ne_zero _)

/-! ## The simplex method -/

/-- The table of a corner. -/
def cornerTab : Corner → Option Tab
  | .clash t _ | .reached t => some t
  | .spent => none

def bestTab : Best → Option Tab
  | .bounded t _ | .unbounded t => some t
  | .spent => none

/-- **To a corner, one pivot for each unit of `fuel` used.** -/
theorem settle_reach {first : Tab} : ∀ (fuel : Nat) {k : Nat} {t : Tab}, Reach place w first k t → ∀ u, cornerTab (t.settle fuel).1 = some u →
    ∃ i, i + (t.settle fuel).2 = fuel ∧ Reach place w first (k + i) u := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t h u e
    unfold Tab.settle at e ⊢
    dsimp only at e ⊢
    revert e
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e; exact ⟨0, rfl, h⟩
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => intro e; cases e; exact ⟨0, rfl, h⟩
      | some q => intro e; cases e
  | succ fuel ih =>
    intro k t h u e
    unfold Tab.settle at e ⊢
    dsimp only at e ⊢
    revert e
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e; exact ⟨0, Nat.zero_add _, h⟩
    | some r =>
      have hr : r ∈ t.eqns := by
        refine M87Run.picked (fun b r a h => ?_) e1
        split at h
        · exact .inl h
        · split at h
          · split at h
            · cases h; exact .inr rfl
            · exact .inl h
          · cases h; exact .inr rfl
      dsimp only
      cases e2 : t.enters r (· < 0) with
      | none => intro e; cases e; exact ⟨0, Nat.zero_add _, h⟩
      | some q =>
        have nz : r.entries.getD q 0 ≠ 0 := by have := of_decide_eq_true (enters_ok e2); omega
        intro e
        obtain ⟨i, h1, h2⟩ := ih (h.pivot hr nz) u e
        exact ⟨i + 1, by dsimp only; omega, by rw [Nat.add_comm i 1, ← Nat.add_assoc]; exact h2⟩

/-- **To the largest value of an unknown, or of a sum.** -/
theorem bound_reach {first : Tab} (j : Nat) : ∀ (fuel : Nat) {k : Nat} {t : Tab}, Reach place w first k t → ∀ u, bestTab (t.bound j fuel).1 = some u →
    ∃ i, i + (t.bound j fuel).2 = fuel ∧ Reach place w first (k + i) u := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t h u e
    unfold Tab.bound at e ⊢
    dsimp only at e ⊢
    revert e
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => intro e; cases e; exact ⟨0, rfl, h⟩
      | some q =>
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => intro e; cases e; exact ⟨0, rfl, h⟩
        | some p => intro e; cases e
  | succ fuel ih =>
    intro k t h u e
    unfold Tab.bound at e ⊢
    dsimp only at e ⊢
    revert e
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => intro e; cases e; exact ⟨0, Nat.zero_add _, h⟩
      | some q =>
        dsimp only
        generalize e1 : t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => intro e; cases e; exact ⟨0, Nat.zero_add _, h⟩
        | some p =>
          have nz := leaves_pos (q := q) (fun b r => by cases b <;> rfl) e1
          have hp : p ∈ t.eqns := by
            refine M87Run.picked (fun b r a h => ?_) e1
            split at h
            · exact .inl h
            · split at h
              · cases h; exact .inr rfl
              · split at h
                · cases h; exact .inr rfl
                · exact .inl h
          intro e
          obtain ⟨i, h1, h2⟩ := ih (h.pivot hp nz) u e
          exact ⟨i + 1, by dsimp only; omega, by rw [Nat.add_comm i 1, ← Nat.add_assoc]; exact h2⟩

end Cleap.Bridge.M95Reach
