import Cleap.Bridge.M87Exact

/-!
# Cleap.Bridge.M95Minors: how large the minors of a few rows can get (step M95)

doc/TASK-LEAN-AFTER-867.md M95; doc/reports/REPORT-M95.md. `M87Exact.wedges` is a product of vectors, and its coordinates are their minors. Here are two bounds for them.

* `norm`: the sum of a vector's absolute entries. `wedges_norm`: a minor is at most the product of the norms (`L ^ k` for `k` vectors of norm `L`).
* `factorial`: `wedges_dense`: a minor of `k` vectors with entries of at most `B` is at most `k! · B ^ k`. This is the determinant's expansion.
* `Size`: what the two have in common. `Size.mixed`: **vectors with one entry `D` cost a factor `D` only**, wherever they stand in the list.
* `units_det`: the product of all of them is `D ^ n`.
-/

namespace Cleap.Bridge.M95Minors

open Cleap.Bridge.M87Exact

/-! ## The sum of the absolute entries -/

def norm : Nat → Vec → Nat
  | 0, _ => 0
  | n + 1, v => (v 0).natAbs + norm n fun i => v (i + 1)

theorem entry_norm : ∀ (n : Nat) (v : Vec) (i : Nat), i < n → (v i).natAbs ≤ norm n v
  | _ + 1, _, 0, _ => Nat.le_add_right ..
  | n + 1, v, i + 1, h => Nat.le_trans (entry_norm n (fun i => v (i + 1)) i (Nat.lt_of_succ_lt_succ h)) (Nat.le_add_left ..)

theorem abs_step {a b : Int} {u w x : Nat} (ha : a.natAbs ≤ u * x) (hb : b.natAbs ≤ w * x) : (a - b).natAbs ≤ (u + w) * x := by
  rw [Nat.add_mul]
  have : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le ..
  exact Nat.le_trans this (Nat.add_le_add ha hb)

/-- One more factor multiplies a bound by at most its norm. -/
theorem wedge_norm {x : Nat} : ∀ (n : Nat) (v : Vec) (X : Form), (∀ m, (X m).natAbs ≤ x) → ∀ m, (wedge n v X m).natAbs ≤ norm n v * x
  | 0, _, _, _, _ | _ + 1, _, _, _, [] => Nat.zero_le _
  | n + 1, v, X, h, false :: m =>
    Nat.le_trans (wedge_norm n _ _ (fun m => h (false :: m)) m) (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  | n + 1, v, X, h, true :: m => by
    refine abs_step (x := x) ?_ (wedge_norm n _ _ (fun m => h (true :: m)) m)
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (h _)

theorem one_abs (m : List Bool) : (one m).natAbs ≤ 1 := by
  unfold one; split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- **A minor is at most the product of the rows' norms.** -/
theorem wedges_norm {n L : Nat} : ∀ (vs : List Vec), (∀ v ∈ vs, norm n v ≤ L) → ∀ m, (wedges n vs m).natAbs ≤ L ^ vs.length
  | [], _, m => one_abs m
  | v :: vs, h, m => by
    refine Nat.le_trans (wedge_norm n v _ (wedges_norm vs fun w hw => h w (.tail _ hw)) m) ?_
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (h v (.head _))

/-! ## The determinant's expansion -/

def factorial : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factorial k

/-- How many coordinates a set has. -/
def count : List Bool → Nat
  | [] => 0
  | true :: m => count m + 1
  | false :: m => count m

theorem wedge_off {k : Nat} : ∀ (n : Nat) (v : Vec) (X : Form), (∀ m, count m ≠ k → X m = 0) → ∀ m, count m ≠ k + 1 → wedge n v X m = 0
  | 0, _, _, _, _, _ | _ + 1, _, _, _, [], _ => rfl
  | n + 1, v, X, h, false :: m, hm => wedge_off n _ _ (fun m hm => h (false :: m) hm) m hm
  | n + 1, v, X, h, true :: m, hm => by
    have h0 : count m ≠ k := fun e => hm (congrArg (· + 1) e)
    have h1 : wedge n (fun i => v (i + 1)) (fun m => X (true :: m)) m = 0 := by
      cases k with
      | zero =>
        have : (fun m => X (true :: m)) = fun _ => 0 := funext fun m => h (true :: m) (Nat.succ_ne_zero _)
        rw [this, wedge_zero]
      | succ k => exact wedge_off n _ _ (fun m hm => h (true :: m) fun e => hm (Nat.succ.inj e)) m h0
    show v 0 * X (false :: m) - wedge n _ (fun m => X (true :: m)) m = 0
    rw [h1, h (false :: m) h0, Int.mul_zero]; rfl

theorem one_off : ∀ m, count m ≠ 0 → one m = 0
  | [], h => absurd rfl h
  | true :: _, _ => rfl
  | false :: m, h => one_off m h

/-- `k` vectors have minors of order `k` only. -/
theorem wedges_off (n : Nat) : ∀ (vs : List Vec) (m : List Bool), count m ≠ vs.length → wedges n vs m = 0
  | [], m, h => one_off m h
  | v :: vs, m, h => wedge_off n v _ (wedges_off n vs) m h

theorem wedge_count {B x : Nat} : ∀ (n : Nat) (v : Vec) (X : Form), (∀ i, i < n → (v i).natAbs ≤ B) → (∀ m, (X m).natAbs ≤ x) →
    ∀ m, (wedge n v X m).natAbs ≤ count m * (B * x)
  | 0, _, _, _, _, _ | _ + 1, _, _, _, _, [] => Nat.zero_le _
  | n + 1, v, X, hv, h, false :: m => wedge_count n _ _ (fun i hi => hv (i + 1) (Nat.succ_lt_succ hi)) (fun m => h (false :: m)) m
  | n + 1, v, X, hv, h, true :: m => by
    have h1 := wedge_count n _ _ (fun i hi => hv (i + 1) (Nat.succ_lt_succ hi)) (fun m => h (true :: m)) m
    have h2 : (v 0 * X (false :: m)).natAbs ≤ 1 * (B * x) := by
      rw [Int.natAbs_mul, Nat.one_mul]; exact Nat.mul_le_mul (hv 0 (Nat.succ_pos n)) (h _)
    have h3 := abs_step h2 h1
    rw [Nat.add_comm] at h3; exact h3

/-- **A minor of `k` rows with entries of at most `B` is at most `k! · B ^ k`.** -/
theorem wedges_dense {n B : Nat} : ∀ (vs : List Vec), (∀ v ∈ vs, ∀ i, i < n → (v i).natAbs ≤ B) → ∀ m, (wedges n vs m).natAbs ≤ factorial vs.length * B ^ vs.length
  | [], _, m => one_abs m
  | v :: vs, h, m => by
    by_cases e : count m = vs.length + 1
    · have h1 := wedge_count n v _ (h v (.head _)) (wedges_dense vs fun w hw => h w (.tail _ hw)) m
      rw [e] at h1
      refine Nat.le_trans h1 (Nat.le_of_eq ?_)
      show (vs.length + 1) * (B * (factorial vs.length * B ^ vs.length)) = (vs.length + 1) * factorial vs.length * B ^ (vs.length + 1)
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm B, Nat.mul_comm B]
    · rw [wedges_off n (v :: vs) m e]; exact Nat.zero_le _

/-! ## Mixed lists -/

/-- `D` at the place `c`, and 0 elsewhere. -/
def unit (D : Int) (c : Nat) : Vec := fun i => if i = c then D else 0

theorem unit_norm (D : Int) : ∀ (n c : Nat), norm n (unit D c) ≤ D.natAbs
  | 0, _ => Nat.zero_le _
  | n + 1, 0 => by
    have zero : ∀ (n : Nat) (v : Vec), (∀ i, v i = 0) → norm n v = 0 := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih => intro v h; show (v 0).natAbs + _ = 0; rw [h 0, ih _ fun i => h (i + 1)]; rfl
    show (unit D 0 0).natAbs + norm n (fun i => unit D 0 (i + 1)) ≤ _
    rw [zero n (fun i => unit D 0 (i + 1)) fun i => ite_eq_right (Nat.succ_ne_zero i)]; exact Nat.le_refl _
  | n + 1, c + 1 => by
    show (unit D (c + 1) 0).natAbs + norm n (fun i => unit D (c + 1) (i + 1)) ≤ _
    rw [show (fun i => unit D (c + 1) (i + 1)) = unit D c from funext fun i => by unfold unit; simp only [Nat.succ_inj],
      show unit D (c + 1) 0 = 0 from ite_eq_right (Nat.succ_ne_zero c).symm]
    show 0 + _ ≤ _
    rw [Nat.zero_add]; exact unit_norm D n c

/-- **A bound for minors by their order.** `small` says which vectors it is for, and holds up to the norm `cap`. One order more costs at least `D`. -/
structure Size (n : Nat) (D : Nat) where
  small : Vec → Prop
  cap : Nat
  light : ∀ v, norm n v ≤ cap → small v
  most : Nat → Nat
  bound : ∀ vs : List Vec, (∀ v ∈ vs, small v) → ∀ m, (wedges n vs m).natAbs ≤ most vs.length
  more : ∀ k, D * most k ≤ most (k + 1)

/-- By the largest entry. -/
def Size.dense (n D B : Nat) (h : D ≤ B) : Size n D where
  small v := ∀ i, i < n → (v i).natAbs ≤ B
  cap := B
  light v h i hi := Nat.le_trans (entry_norm n v i hi) h
  most k := factorial k * B ^ k
  bound := wedges_dense
  more k := by
    show _ ≤ (k + 1) * factorial k * B ^ (k + 1)
    rw [Nat.pow_succ, Nat.mul_left_comm, ← Nat.mul_assoc, Nat.mul_comm (B ^ k) B, ← Nat.mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    have h1 : factorial k ≤ (k + 1) * factorial k := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    exact Nat.mul_le_mul h1 h

/-- By the largest norm. -/
def Size.sparse (n D L : Nat) (h : D ≤ L) : Size n D where
  small v := norm n v ≤ L
  cap := L
  light _ h := h
  most k := L ^ k
  bound := wedges_norm
  more k := by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ h

theorem perm_abs {n : Nat} {vs ws : List Vec} (h : vs.Perm ws) (m : List Bool) : (wedges n vs m).natAbs = (wedges n ws m).natAbs := by
  rcases wedges_perm (n := n) h with e | e <;> rw [e]
  exact Int.natAbs_neg _

/-- The marked elements go to the end. -/
theorem parted {α : Type} (p : α → Bool) : ∀ xs : List α, ∃ us ws : List α, xs.Perm (us ++ ws) ∧ (∀ u ∈ us, u ∈ xs ∧ p u = false) ∧ (∀ w ∈ ws, w ∈ xs ∧ p w = true) ∧
    ws.length = xs.countP p
  | [] => ⟨[], [], .nil, nofun, nofun, rfl⟩
  | x :: xs => by
    obtain ⟨us, ws, h1, h2, h3, h4⟩ := parted p xs
    cases e : p x with
    | false =>
      refine ⟨x :: us, ws, h1.cons x, fun u hu => ?_, fun w hw => ⟨.tail _ (h3 w hw).1, (h3 w hw).2⟩, ?_⟩
      · cases hu with
        | head => exact ⟨.head _, e⟩
        | tail _ hu => exact ⟨.tail _ (h2 u hu).1, (h2 u hu).2⟩
      · rw [List.countP_cons_of_neg (by rw [e]; exact Bool.false_ne_true)]; exact h4
    | true =>
      refine ⟨us, x :: ws, (h1.cons x).trans List.perm_middle.symm, fun u hu => ⟨.tail _ (h2 u hu).1, (h2 u hu).2⟩, fun w hw => ?_, ?_⟩
      · cases hw with
        | head => exact ⟨.head _, e⟩
        | tail _ hw => exact ⟨.tail _ (h3 w hw).1, (h3 w hw).2⟩
      · rw [List.countP_cons_of_pos e, List.length_cons, h4]

theorem Size.trade {n D : Nat} (Z : Size n D) : ∀ {k k' u u' : Nat}, k ≤ k' → k + u = k' + u' → D ^ u * Z.most k ≤ D ^ u' * Z.most k' := by
  intro k k' u u' hk e
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hu : u = u' + i := by omega
  subst hu
  clear hk e
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm]
    refine Nat.le_trans (Nat.mul_le_mul_left D ih) ?_
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (Z.more _)

/-- **`k` small vectors, and the others with the norm `D`.** -/
theorem Size.mixed {n D : Nat} (Z : Size n D) {α : Type} (f : α → Vec) (p : α → Bool) (xs : List α) (hs : ∀ x ∈ xs, p x = true → Z.small (f x))
    (hu : ∀ x ∈ xs, p x = false → norm n (f x) ≤ D) (m : List Bool) :
    (wedges n (xs.map f) m).natAbs ≤ D ^ (xs.length - xs.countP p) * Z.most (xs.countP p) := by
  obtain ⟨us, ws, h1, h2, h3, h4⟩ := parted p xs
  rw [perm_abs (h1.map f), List.map_append]
  have hl : us.length = xs.length - xs.countP p := by rw [h1.length_eq, List.length_append, h4, Nat.add_sub_cancel]
  rw [← hl, ← h4]
  have low := Z.bound (ws.map f) fun v hv => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact hs w (h3 w hw).1 (h3 w hw).2
  rw [List.length_map] at low
  have h5 : ∀ us : List α, (∀ u ∈ us, norm n (f u) ≤ D) → ∀ m, (wedges n (us.map f ++ ws.map f) m).natAbs ≤ D ^ us.length * Z.most ws.length := by
    intro us
    induction us with
    | nil => intro _ m; rw [List.length_nil, Nat.pow_zero, Nat.one_mul]; exact low m
    | cons u us ih =>
      intro h m
      refine Nat.le_trans (wedge_norm n (f u) _ (ih fun x hx => h x (.tail _ hx)) m) ?_
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (D ^ us.length) D, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (h u (.head _))
  exact h5 us (fun u hu' => hu u (h2 u hu').1 (h2 u hu').2) m

/-- All coordinates. -/
def full (n : Nat) : List Bool := List.replicate n true

/-- **The product of all units is `D ^ n`.** -/
theorem units_det (D : Int) : ∀ n : Nat, wedges n ((List.range n).map (unit D)) (full n) = D ^ n
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by
    have e : ((List.range n).map Nat.succ).map (unit D) = ((List.range n).map (unit D)).map shift := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun c _ => funext fun i => ?_
      cases i with
      | zero => show (if 0 = c + 1 then D else 0) = 0; exact ite_eq_right (Nat.succ_ne_zero c).symm
      | succ i => show (if i + 1 = c + 1 then D else 0) = if i = c then D else 0; simp only [Nat.succ_inj]
    rw [List.range_succ_eq_map, List.map_cons, e]
    show unit D 0 0 * wedges (n + 1) _ (false :: full n) - wedge n (fun i => unit D 0 (i + 1)) (fun m => wedges (n + 1) (((List.range n).map (unit D)).map shift) (true :: m)) (full n) = _
    rw [show (fun m => wedges (n + 1) (((List.range n).map (unit D)).map shift) (true :: m)) = fun _ => 0 from funext fun m => (wedges_shift n _ m).2, wedge_zero,
      (wedges_shift n _ _).1, units_det D n, Int.pow_succ, Int.mul_comm, Int.sub_zero]
    rfl

end Cleap.Bridge.M95Minors
