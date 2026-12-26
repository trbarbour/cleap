import Cleap.Bridge.M95Minors
import Cleap.Bridge.M87Run

/-!
# Cleap.Bridge.M95Bound: how large the numbers of a simplex table can get (step M95)

doc/TASK-LEAN-AFTER-867.md M95; doc/reports/REPORT-M95.md. The idea is to read a table as a statement about vectors. Each name (an unknown, a slack, the
constant) has a vector that never changes, and an equation says that `den · owner + Σ numbers · columns = 0`. By Cramer's rule each number of the table is then
the determinant of the columns with one of them replaced by the owner.

* `swap_in`: Cramer's rule, up to the sign and with the denominator on the left.
* `Near`: the invariant. The columns' determinant is the denominator, times a constant. `Near.pivot`, `Near.sub`, `Near.objective`: pivots, equations that are
  left out, and step M41's sums keep it.
* `Near.bound`: each number `z` of a table with `j` solved names among its columns has `D ^ j · |z| ≤ most (j + 1)`, whatever led to the table.
* `Reach`, `Reach.near`: any choice of pivots from a first table.
* `start_dense`, `start_sparse`: from facts, `|z| ≤ (j + 1)! · B ^ (j + 1)` and `|z| ≤ L ^ (j + 1)`. **`j` is at most the number of unknowns**, however long the
  run is, and at most the number of pivots.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M95Bound

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits (numbers Wide)
open Cleap.Bridge.M87Exact
open Cleap.Bridge.M95Minors

/-! ## Cramer's rule -/

def zero : Vec := fun _ => 0

/-- The vectors of a list by their place, and 0 after its end. -/
def at_ (vs : List Vec) (c : Nat) : Vec := vs.getD c zero

theorem wedge_null (n : Nat) (X : Form) (m : List Bool) : wedge n (fun _ => 0) X m = 0 := by
  have h := wedge_vec n zero zero 0 0 X m
  simp only [Int.zero_mul, Int.add_zero] at h
  exact h

/-- A sum of vectors, of which only one counts. -/
theorem wedge_view (n : Nat) (X : Form) (m : List Bool) : ∀ (z : List Int) (C : Nat → Vec) (q : Nat), (∀ c, c ≠ q → wedge n (C c) X m = 0) →
    wedge n (view C z) X m = z.getD q 0 * wedge n (C q) X m
  | [], C, q, _ => by
    show wedge n (fun _ => 0) X m = 0 * _
    rw [wedge_null, Int.zero_mul]
  | x :: xs, C, q, h => by
    have e : view C (x :: xs) = fun i => x * C 0 i + 1 * view (fun c => C (c + 1)) xs i := funext fun i => by rw [Int.one_mul]; rfl
    rw [e, wedge_vec, Int.one_mul]
    cases q with
    | zero =>
      rw [wedge_view n X m xs (fun c => C (c + 1)) 0 fun c _ => h (c + 1) (Nat.succ_ne_zero c), h (0 + 1) (Nat.succ_ne_zero 0), Int.mul_zero, Int.add_zero]; rfl
    | succ q =>
      rw [wedge_view n X m xs (fun c => C (c + 1)) q fun c hc => h (c + 1) fun e => hc (Nat.succ.inj e), h 0 (Nat.succ_ne_zero q).symm, Int.mul_zero, Int.zero_add]; rfl

/-- One vector goes to the front, and so does what replaces it. -/
theorem pull : ∀ (vs : List Vec) (q : Nat), q < vs.length →
    ∃ rest, vs.Perm (at_ vs q :: rest) ∧ (∀ w, (vs.set q w).Perm (w :: rest)) ∧ ∀ c, c ≠ q → at_ vs c ∈ rest ∨ at_ vs c = zero
  | [], _, h => nomatch h
  | v :: vs, 0, _ => by
    refine ⟨vs, .refl _, fun _ => .refl _, fun c hc => ?_⟩
    cases c with
    | zero => exact absurd rfl hc
    | succ c =>
      show vs.getD c zero ∈ vs ∨ vs.getD c zero = zero
      rw [List.getD_eq_getElem?_getD]
      cases e : vs[c]? with
      | none => exact .inr rfl
      | some w => exact .inl (List.mem_of_getElem? e)
  | v :: vs, q + 1, h => by
    obtain ⟨rest, h1, h2, h3⟩ := pull vs q (Nat.lt_of_succ_lt_succ h)
    refine ⟨v :: rest, (h1.cons v).trans (.swap ..), fun w => ((h2 w).cons v).trans (.swap ..), fun c hc => ?_⟩
    cases c with
    | zero => exact .inl (.head _)
    | succ c => exact (h3 c fun e => hc (congrArg (· + 1) e)).imp (.tail _) id

/-- **Cramer's rule.** If `d · w + Σ z · vs = 0`, then `w` in the place `q` changes the determinant by the factor `z q / d`. -/
theorem swap_in {n : Nat} {d : Int} {vs : List Vec} {z : List Int} {w : Vec} (h : ∀ i, d * w i + view (at_ vs) z i = 0) {q : Nat} (hq : q < vs.length) (m : List Bool) :
    d.natAbs * (wedges n (vs.set q w) m).natAbs = (z.getD q 0).natAbs * (wedges n vs m).natAbs := by
  obtain ⟨rest, h1, h2, h3⟩ := pull vs q hq
  rw [perm_abs (h2 w), perm_abs h1, ← Int.natAbs_mul, ← Int.natAbs_mul]
  have e : (fun i => 0 * w i + (-1) * view (at_ vs) z i) = fun i => d * w i + 0 * w i := funext fun i => by have := h i; omega
  have h4 := wedge_vec n w (view (at_ vs) z) 0 (-1) (wedges n rest) m
  rw [e, wedge_vec, wedge_view n _ m z (at_ vs) q fun c hc => ?_] at h4
  · have h5 : d * wedge n w (wedges n rest) m = -(z.getD q 0 * wedge n (at_ vs q) (wedges n rest) m) := by omega
    show (d * wedge n w (wedges n rest) m).natAbs = (z.getD q 0 * wedge n (at_ vs q) (wedges n rest) m).natAbs
    rw [h5, Int.natAbs_neg]
  · rcases h3 c hc with h3 | h3
    · have := repeated (n := n) (f := id) h3 m
      rw [List.map_id] at this; exact this
    · rw [h3]; exact wedge_null ..

/-! ## A pivot -/

theorem at_set {vs : List Vec} {q : Nat} (hq : q < vs.length) (w : Vec) (c : Nat) : at_ (vs.set q w) c = if c = q then w else at_ vs c := by
  unfold at_
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : q = c
  · rw [ite_eq_left e, ite_eq_left e.symm, ite_eq_left (e ▸ hq)]; rfl
  · rw [ite_eq_right e, ite_eq_right fun h => e h.symm, List.getD_eq_getElem?_getD]

theorem view_change (w : Vec) (i : Nat) : ∀ (z : List Int) (C D : Nat → Vec) (q : Nat), (∀ c, D c = if c = q then w else C c) →
    view D z i = view C z i + z.getD q 0 * (w i - C q i)
  | [], _, _, _, _ => by show 0 = 0 + 0 * _; omega
  | x :: xs, C, D, q, h => by
    show x * D 0 i + view (fun c => D (c + 1)) xs i = x * C 0 i + view (fun c => C (c + 1)) xs i + _
    cases q with
    | zero =>
      have e : (fun c => D (c + 1)) = fun c => C (c + 1) := funext fun c => (h (c + 1)).trans (ite_eq_right (Nat.succ_ne_zero c))
      rw [e, h 0, ite_eq_left rfl]
      show _ = _ + x * _
      rw [Int.mul_sub]; omega
    | succ q =>
      rw [view_change w i xs (fun c => C (c + 1)) (fun c => D (c + 1)) q fun c => by rw [h (c + 1)]; simp only [Nat.succ_inj],
        h 0, ite_eq_right (Nat.succ_ne_zero q).symm]
      show _ = _ + xs.getD q 0 * _
      omega

/-- The pivot's own row: the vector that leaves is now its owner. -/
theorem own_row {d : Int} {vs : List Vec} {p : List Int} {w : Vec} (h : ∀ i, d * w i + view (at_ vs) p i = 0) {q : Nat} (hq : q < vs.length) (hp : q < p.length) (i : Nat) :
    p.getD q 0 * at_ vs q i + view (at_ (vs.set q w)) (p.set q d) i = 0 := by
  rw [view_set _ _ _ _ _ hp, view_change w i p (at_ vs) _ q (at_set hq w), at_set hq, ite_eq_left rfl, Int.mul_sub, Int.sub_mul]
  have := h i; omega

/-- The other rows keep their owners. -/
theorem other_row {d : Int} (hd : d ≠ 0) {rows : List (List Int)} (hw : Whole d rows) {p u : List Int} (hp : p ∈ rows) (hu : u ∈ rows) (hl : u.length = p.length)
    {vs : List Vec} {v w : Vec} (h1 : ∀ i, d * w i + view (at_ vs) p i = 0) (h2 : ∀ i, d * v i + view (at_ vs) u i = 0) {q : Nat} (hq : q < vs.length) (hq' : q < p.length)
    (i : Nat) : p.getD q 0 * v i + view (at_ (vs.set q w)) (elim d p q u) i = 0 := by
  have h3 := view_elim hw hp hu hl hq' (at_ (vs.set q w)) i
  rw [view_change w i p (at_ vs) _ q (at_set hq w), view_change w i u (at_ vs) _ q (at_set hq w), at_set hq, ite_eq_left rfl,
    show view (at_ vs) p i = -(d * w i) by have := h1 i; omega, show view (at_ vs) u i = -(d * v i) by have := h2 i; omega] at h3
  refine (Int.mul_eq_zero.mp ?_).resolve_left hd
  rw [Int.mul_add, h3]
  generalize p.getD q 0 = a, u.getD q 0 = b
  simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_left_comm a b, Int.mul_left_comm a d, Int.mul_left_comm b d]
  omega

/-! ## Names and their vectors -/

/-- Which names stand for solved equations, and the vectors of the others. `none` is the constant. -/
structure Names (n D : Nat) where
  solved : Option Src → Bool
  base : Option Src → Vec
  light : ∀ s, solved s = false → norm n (base s) ≤ D
  constant : solved none = false

variable {n D : Nat} {Z : Size n D} {N : Names n D}

/-- What is known of the vector of a name. -/
def Fits (Z : Size n D) (N : Names n D) (x : Option Src × Vec) : Prop := Z.small x.2 ∧ (N.solved x.1 = false → x.2 = N.base x.1)

/-- The names of a table's columns, and the constant's in front. -/
def heads (t : Tab) : List (Option Src) := none :: t.columns.map some

/-- The number of solved names among the columns. -/
def Names.count (N : Names n D) (t : Tab) : Nat := (heads t).countP N.solved

/-- **The invariant.** -/
def Near (Z : Size n D) (N : Names n D) (K : Nat) (t : Tab) : Prop :=
  ∃ xs : List (Option Src × Vec), xs.map (·.1) = heads t ∧ (∀ x ∈ xs, Fits Z N x) ∧
    (wedges n (xs.map (·.2)) (full n)).natAbs = t.den.natAbs * K ∧
    ∀ r ∈ t.eqns, ∃ w, Fits Z N (some r.owner, w) ∧ ∀ i, t.den * w i + view (at_ (xs.map (·.2))) (numbers r) i = 0

theorem Near.sub {K : Nat} {t u : Tab} (h : Near Z N K t) (hd : u.den = t.den) (hc : u.columns = t.columns) (hs : ∀ r ∈ u.eqns, r ∈ t.eqns) : Near Z N K u := by
  obtain ⟨xs, h1, h2, h3, h4⟩ := h
  refine ⟨xs, by unfold heads; rw [hc]; exact h1, h2, hd ▸ h3, fun r hr => hd ▸ h4 r (hs r hr)⟩

theorem heads_length {t : Tab} {xs : List (Option Src × Vec)} (h : xs.map (·.1) = heads t) : xs.length = t.columns.length + 1 := by
  rw [← List.length_map (·.1), h]; show (t.columns.map some).length + 1 = _; rw [List.length_map]

/-- **A pivot keeps it.** -/
theorem Near.pivot {K : Nat} {t : Tab} (h : Near Z N K t) (g : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : Near Z N K (t.pivot p q) := by
  obtain ⟨xs, h1, h2, h3, h4⟩ := h
  obtain ⟨w, hw, h5⟩ := h4 p hp
  have hd : t.den ≠ 0 := Int.ne_of_gt g.pos
  have hq : q < p.entries.length := Nat.not_le.mp fun hq => ha (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hq]; rfl)
  have hx : q + 1 < xs.length := by rw [heads_length h1, ← g.wide p hp]; exact Nat.succ_lt_succ hq
  have hv : q + 1 < (xs.map (·.2)).length := by rw [List.length_map]; exact hx
  have hsign : ∀ s : Int, s = (if p.entries.getD q 0 < 0 then -1 else 1) → s.natAbs = 1 := by
    intro s e
    by_cases c : p.entries.getD q 0 < 0
    · rw [ite_eq_left c] at e; rw [e]; rfl
    · rw [ite_eq_right c] at e; rw [e]; rfl
  have hset : (xs.set (q + 1) (some p.owner, w)).map (·.2) = (xs.map (·.2)).set (q + 1) w := List.map_set
  refine ⟨xs.set (q + 1) (some p.owner, w), ?_, fun x hx => ?_, ?_, fun r hr => ?_⟩
  · rw [List.map_set, h1]
    show none :: (t.columns.map some).set q (some p.owner) = none :: (t.columns.set q p.owner).map some
    rw [List.map_set]
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h2 x hx
    · exact hw
  · rw [hset]
    have h6 := swap_in (n := n) h5 hv (full n)
    rw [h3] at h6
    show _ = Int.natAbs (_ * _) * K
    rw [Int.natAbs_mul, hsign _ rfl, Nat.one_mul]
    refine Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hd) (h6.trans ?_)
    rw [Nat.mul_left_comm]; rfl
  · rw [hset]
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have scaled : ∀ (s : Int) (v : Vec) (z : List Int), (∀ i, p.entries.getD q 0 * v i + view (at_ ((xs.map (·.2)).set (q + 1) w)) z i = 0) →
        ∀ i, s * p.entries.getD q 0 * v i + view (at_ ((xs.map (·.2)).set (q + 1) w)) (z.map (s * ·)) i = 0 := by
      intro s v z h i
      rw [view_scale, Int.mul_assoc, ← Int.mul_add, h i, Int.mul_zero]
    by_cases c : u.owner = p.owner
    · dsimp only
      rw [ite_eq_left c]
      refine ⟨at_ (xs.map (·.2)) (q + 1), ?_, scaled _ _ ((numbers p).set (q + 1) t.den) fun i => own_row (p := numbers p) h5 hv (Nat.succ_lt_succ hq) i⟩
      have hm : (some (t.columns.getD q p.owner), at_ (xs.map (·.2)) (q + 1)) ∈ xs := by
        have e : xs[q + 1]? = some xs[q + 1] := List.getElem?_eq_getElem hx
        have e1 : (heads t)[q + 1]? = some (xs[q + 1]).1 := by rw [← h1, List.getElem?_map, e]; rfl
        have e2 : at_ (xs.map (·.2)) (q + 1) = (xs[q + 1]).2 := by unfold at_; rw [List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl
        have e3 : some (t.columns.getD q p.owner) = (xs[q + 1]).1 := by
          have e1 : (t.columns.map some)[q]? = some (xs[q + 1]).1 := e1
          rw [List.getElem?_map] at e1
          rw [List.getD_eq_getElem?_getD]
          cases e4 : t.columns[q]? with
          | none => rw [e4] at e1; cases e1
          | some s => rw [e4] at e1; exact Option.some.inj e1
        rw [e2, e3]; exact List.getElem_mem hx
      exact h2 _ hm
    · dsimp only
      rw [ite_eq_right c]
      obtain ⟨v, hv1, h6⟩ := h4 u hu
      refine ⟨v, hv1, scaled _ _ (elim t.den (numbers p) (q + 1) (numbers u)) fun i => ?_⟩
      exact other_row (p := numbers p) hd g.whole (List.mem_map_of_mem hp) (List.mem_map_of_mem hu)
        (congrArg (· + 1) ((g.wide u hu).trans (g.wide p hp).symm)) h5 h6 hv (Nat.succ_lt_succ hq) i

/-! ## The bound -/

theorem countP_set {α : Type} (f : α → Bool) (y : α) : ∀ (xs : List α) (q : Nat), (xs.set q y).countP f ≤ xs.countP f + 1
  | [], _ => Nat.zero_le _
  | x :: xs, 0 => by
    show (y :: xs).countP f ≤ _
    rw [List.countP_cons, List.countP_cons]; split <;> split <;> omega
  | x :: xs, q + 1 => by
    show (x :: xs.set q y).countP f ≤ _
    have := countP_set f y xs q
    rw [List.countP_cons, List.countP_cons]; omega

theorem Names.count_le (N : Names n D) (t : Tab) : N.count t ≤ t.columns.length := by
  unfold Names.count heads
  rw [List.countP_cons_of_neg (by rw [N.constant]; exact Bool.false_ne_true)]
  exact Nat.le_trans List.countP_le_length (Nat.le_of_eq (List.length_map _))

/-- One pivot solves for at most one name more. -/
theorem Names.count_pivot (N : Names n D) (t : Tab) (p : Eqn) (q : Nat) : N.count (t.pivot p q) ≤ N.count t + 1 := by
  have e : heads (t.pivot p q) = (heads t).set (q + 1) (some p.owner) := by
    show none :: (t.columns.set q p.owner).map some = none :: (t.columns.map some).set q (some p.owner)
    rw [List.map_set]
  unfold Names.count
  rw [e]; exact countP_set ..

/-- **The numbers of a table**, by the number of solved names among its columns. -/
theorem Near.bound {t : Tab} (hD : 0 < D) (h : Near Z N (D ^ t.columns.length) t) (g : Good t) :
    D ^ N.count t * t.den.natAbs ≤ D * Z.most (N.count t) ∧ ∀ r ∈ t.eqns, ∀ z ∈ numbers r, D ^ N.count t * z.natAbs ≤ Z.most (N.count t + 1) := by
  obtain ⟨xs, h1, h2, h3, h4⟩ := h
  have hlen := heads_length h1
  have hc : xs.countP (fun x => N.solved x.1) = N.count t := by
    unfold Names.count; rw [← h1, List.countP_map]; rfl
  have hj := N.count_le t
  have hp : ∀ i, 0 < D ^ i := fun i => Nat.pow_pos hD
  -- `D ^ (columns)` is `D ^ (columns - j) · D ^ j`.
  have cut : ∀ {a b : Nat}, a * D ^ t.columns.length ≤ D ^ (t.columns.length - N.count t) * b → D ^ N.count t * a ≤ b := by
    intro a b h
    refine Nat.le_of_mul_le_mul_left ?_ (hp (t.columns.length - N.count t))
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hj, Nat.mul_comm]
  have mixed : ∀ ys : List (Option Src × Vec), ys.length = t.columns.length + 1 → (∀ y ∈ ys, Fits Z N y) →
      (wedges n (ys.map (·.2)) (full n)).natAbs ≤ D ^ (t.columns.length + 1 - ys.countP fun y => N.solved y.1) * Z.most (ys.countP fun y => N.solved y.1) := by
    intro ys hl hy
    have := Z.mixed (·.2) (fun y => N.solved y.1) ys (fun y hm _ => (hy y hm).1) (fun y hm e => by rw [(hy y hm).2 e]; exact N.light _ e) (full n)
    rw [hl] at this; exact this
  constructor
  · refine cut ?_
    have := mixed xs hlen h2
    rw [h3, hc, Nat.succ_sub hj, Nat.pow_succ, Nat.mul_assoc] at this
    exact this
  · intro r hr z hz
    obtain ⟨w, hw, h5⟩ := h4 r hr
    obtain ⟨c, hcz⟩ := List.getElem?_of_mem hz
    have hcl : c < (numbers r).length := (List.getElem?_eq_some_iff.mp hcz).1
    have hcx : c < xs.length := by rw [hlen, ← g.wide r hr]; exact hcl
    have h6 := swap_in (n := n) h5 (q := c) (by rw [List.length_map]; exact hcx) (full n)
    rw [h3, show (numbers r).getD c 0 = z by rw [List.getD_eq_getElem?_getD, hcz]; rfl, Nat.mul_left_comm] at h6
    have h7 := Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr (Int.ne_of_gt g.pos)) h6
    refine cut (h7 ▸ ?_)
    have h8 := mixed (xs.set c (some r.owner, w)) (by rw [List.length_set]; exact hlen) fun y hy => by
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact h2 y hy
      · exact hw
    rw [List.map_set] at h8
    have h9 := countP_set (fun x : Option Src × Vec => N.solved x.1) (some r.owner, w) xs c
    rw [hc] at h9
    refine Nat.le_trans h8 (Z.trade h9 ?_)
    omega

end Cleap.Bridge.M95Bound
