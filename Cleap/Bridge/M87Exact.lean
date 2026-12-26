import Cleap.Bridge.M57Bits
import Cleap.Bridge.M41Pair

/-!
# Cleap.Bridge.M87Exact: the divisions of the simplex method leave no remainder (step M87)

doc/TASK-LEAN-AFTER-811.md M87; doc/reports/REPORT-M87.md. `Tab.pivot` of step M30 divides each new number by the old denominator and rounds down. If
a remainder were lost there, the next table would say something else than the facts do. **No remainder is ever lost in a table that a run reaches.**

* `Whole d rows`: **the invariant**. Of any `k` rows, each minor of order `k` is divisible by `d ^ (k - 1)`. For `k = 2` this is what the next division
  needs (`Whole.exact`). It isn't enough to keep it for `k = 2` alone (`M87Tests`): the step for `k` uses `k + 1`.
* `Whole.pivot`: a pivot keeps it, with the pivot's entry as the new denominator. `whole_one`: any whole numbers have it with the denominator 1.
* `Good`: the invariant for step M30's `Tab`, with the constants as one more column. `start_good`, `Good.pivot`, `Good.sub` and `Good.objective` are the four ways in
  which steps M30, M41, M51 and M63 make tables: a start, a pivot, equations left out, and the sum of step M41 added.

**There are no determinants here.** A minor of order `k` is a coordinate of a product of `k` vectors (`wedge`) that changes its sign when two factors change
places. The proof needs three facts: the product is linear in each factor, it is 0 if a factor is there twice, and so multiples of one factor can be
added to the others for free (`under`). That is one step of Gauss's elimination, for all minors at once. **Nothing here is trusted**, and no rule, table or command reads
this module.
-/

namespace Cleap.Bridge.M87Exact

open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M30Bound (Eqn Tab Corner Best start)
open Cleap.Bridge.M57Bits (numbers Wide)

/-! ## Products of vectors that change their sign when two factors change places -/

/-- A vector, by its coordinates. How many of them count is said beside it. -/
abbrev Vec := Nat → Int

/-- A number for each set of coordinates. A set is a list of marks. -/
abbrev Form := List Bool → Int

/-- **A vector times a form.** On a set of `k` coordinates, a product of `k` vectors is the minor of their coordinates there. -/
def wedge : Nat → Vec → Form → Form
  | 0, _, _, _ => 0
  | _ + 1, _, _, [] => 0
  | n + 1, v, X, false :: m => wedge n (fun i => v (i + 1)) (fun m => X (false :: m)) m
  | n + 1, v, X, true :: m => v 0 * X (false :: m) - wedge n (fun i => v (i + 1)) (fun m => X (true :: m)) m

/-- The product of no vectors: 1 on the empty set. -/
def one : Form := fun m => if m.any id then 0 else 1

def wedges (n : Nat) (vs : List Vec) : Form := vs.foldr (wedge n) one

theorem wedge_form : ∀ (n : Nat) (v : Vec) (c e : Int) (X Y : Form) (m : List Bool),
    wedge n v (fun m => c * X m + e * Y m) m = c * wedge n v X m + e * wedge n v Y m
  | 0, _, c, e, _, _, _ | _ + 1, _, c, e, _, _, [] => by show 0 = c * 0 + e * 0; omega
  | n + 1, v, c, e, X, Y, false :: m => wedge_form n _ c e (fun m => X (false :: m)) (fun m => Y (false :: m)) m
  | n + 1, v, c, e, X, Y, true :: m => by
    show v 0 * (c * X (false :: m) + e * Y (false :: m)) - wedge n _ (fun m => c * X (true :: m) + e * Y (true :: m)) m =
      c * (v 0 * X (false :: m) - wedge n _ (fun m => X (true :: m)) m) + e * (v 0 * Y (false :: m) - wedge n _ (fun m => Y (true :: m)) m)
    rw [wedge_form n _ c e (fun m => X (true :: m)) (fun m => Y (true :: m)) m, Int.mul_add, Int.mul_left_comm (v 0) c, Int.mul_left_comm (v 0) e,
      Int.mul_sub, Int.mul_sub]
    omega

theorem wedge_vec : ∀ (n : Nat) (v w : Vec) (c e : Int) (X : Form) (m : List Bool),
    wedge n (fun i => c * v i + e * w i) X m = c * wedge n v X m + e * wedge n w X m
  | 0, _, _, c, e, _, _ | _ + 1, _, _, c, e, _, [] => by show 0 = c * 0 + e * 0; omega
  | n + 1, v, w, c, e, X, false :: m => wedge_vec n (fun i => v (i + 1)) (fun i => w (i + 1)) c e (fun m => X (false :: m)) m
  | n + 1, v, w, c, e, X, true :: m => by
    show (c * v 0 + e * w 0) * X (false :: m) - wedge n (fun i => c * v (i + 1) + e * w (i + 1)) (fun m => X (true :: m)) m =
      c * (v 0 * X (false :: m) - wedge n _ (fun m => X (true :: m)) m) + e * (w 0 * X (false :: m) - wedge n _ (fun m => X (true :: m)) m)
    rw [wedge_vec n (fun i => v (i + 1)) (fun i => w (i + 1)) c e (fun m => X (true :: m)) m, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_sub, Int.mul_sub]
    omega

theorem wedge_zero (n : Nat) (v : Vec) (m : List Bool) : wedge n v (fun _ => 0) m = 0 := by
  have h := wedge_form n v 0 0 (fun _ => 0) (fun _ => 0) m
  simp only [Int.zero_mul, Int.add_zero] at h
  exact h

theorem wedge_scale (n : Nat) (v : Vec) (c : Int) (X : Form) (m : List Bool) : wedge n v (fun m => c * X m) m = c * wedge n v X m := by
  have h := wedge_form n v c 0 X (fun _ => 0) m
  simp only [Int.zero_mul, Int.add_zero] at h
  exact h

/-- **Two factors change places, and the sign changes.** -/
theorem swap : ∀ (n : Nat) (v w : Vec) (X : Form) (m : List Bool), wedge n v (wedge n w X) m = -wedge n w (wedge n v X) m
  | 0, _, _, _, _ | _ + 1, _, _, _, [] => rfl
  | n + 1, v, w, X, false :: m => swap n _ _ (fun m => X (false :: m)) m
  | n + 1, v, w, X, true :: m => by
    have key : ∀ (v w : Vec), wedge (n + 1) v (wedge (n + 1) w X) (true :: m) =
        v 0 * wedge n (fun i => w (i + 1)) (fun m => X (false :: m)) m - w 0 * wedge n (fun i => v (i + 1)) (fun m => X (false :: m)) m +
          wedge n (fun i => v (i + 1)) (wedge n (fun i => w (i + 1)) fun m => X (true :: m)) m := by
      intro v w
      have h := wedge_form n (fun i => v (i + 1)) (w 0) (-1) (fun m => X (false :: m)) (wedge n (fun i => w (i + 1)) fun m => X (true :: m)) m
      have e : (fun m => w 0 * X (false :: m) + -1 * wedge n (fun i => w (i + 1)) (fun m => X (true :: m)) m) =
          fun m => w 0 * X (false :: m) - wedge n (fun i => w (i + 1)) (fun m => X (true :: m)) m := funext fun m => by omega
      rw [e] at h
      show v 0 * wedge n _ (fun m => X (false :: m)) m - wedge n _ (fun m => w 0 * X (false :: m) - wedge n _ (fun m => X (true :: m)) m) m = _
      rw [h]; omega
    rw [key, key, swap n (fun i => v (i + 1)) (fun i => w (i + 1))]
    omega

theorem twice (n : Nat) (v : Vec) (X : Form) (m : List Bool) : wedge n v (wedge n v X) m = 0 := by
  have := swap n v v X m; omega

theorem wedge_dvd {n : Nat} {v : Vec} {X : Form} {c : Int} (h : ∀ m, c ∣ X m) (m : List Bool) : c ∣ wedge n v X m := by
  have e : X = fun m => c * (X m / c) := funext fun m => (Int.mul_ediv_cancel' (h m)).symm
  rw [e, wedge_scale]; exact Int.dvd_mul_right ..

/-- An order of the factors only matters for the sign. -/
theorem wedges_perm {n : Nat} {vs ws : List Vec} (h : vs.Perm ws) : wedges n vs = wedges n ws ∨ wedges n vs = fun m => -wedges n ws m := by
  have neg : ∀ (v : Vec) (X : Form), wedge n v (fun m => -X m) = fun m => -wedge n v X m := fun v X => funext fun m => by
    have h := wedge_scale n v (-1) X m
    have e : (fun m => -1 * X m) = fun m => -X m := funext fun m => by omega
    rw [e] at h; omega
  induction h with
  | nil => exact .inl rfl
  | cons v _ ih => exact ih.imp (congrArg (wedge n v)) fun ih => (congrArg (wedge n v) ih).trans (neg v _)
  | swap v w l => exact .inr (funext fun m => swap n w v (wedges n l) m)
  | trans _ _ h1 h2 =>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl (funext fun m => Int.neg_neg _)

theorem perm_dvd {n : Nat} {vs ws : List Vec} (h : vs.Perm ws) {c : Int} (hc : ∀ m, c ∣ wedges n ws m) (m : List Bool) : c ∣ wedges n vs m := by
  rcases wedges_perm (n := n) h with e | e <;> rw [e]
  · exact hc m
  · exact Int.dvd_neg.mpr (hc m)

/-- One element of a list, and the rest. -/
theorem take_out {α : Type} {v : α} : ∀ {vs : List α}, v ∈ vs → ∃ ws, vs.Perm (v :: ws) ∧ ∀ r ∈ ws, r ∈ vs
  | _ :: vs, .head _ => ⟨vs, .refl _, fun _ h => .tail _ h⟩
  | x :: _, .tail _ h => by
    obtain ⟨ws, h1, h2⟩ := take_out h
    refine ⟨x :: ws, (h1.cons x).trans (.swap ..), fun r hr => ?_⟩
    cases hr with
    | head => exact .head _
    | tail _ hr => exact .tail _ (h2 r hr)

theorem repeated {n : Nat} {α : Type} {f : α → Vec} {v : α} {vs : List α} (h : v ∈ vs) (m : List Bool) : wedges n (f v :: vs.map f) m = 0 := by
  obtain ⟨ws, h1, _⟩ := take_out h
  exact Int.zero_dvd.mp (perm_dvd (c := 0) (ws := f v :: f v :: ws.map f) ((h1.map f).cons _) (fun m => ⟨0, twice n (f v) (wedges n (ws.map f)) m⟩) m)

theorem wedges_scale (n : Nat) (c : Int) : ∀ (vs : List Vec) (m : List Bool), wedges n (vs.map fun v i => c * v i) m = c ^ vs.length * wedges n vs m
  | [], m => by show one m = c ^ 0 * one m; rw [Int.pow_zero, Int.one_mul]
  | v :: vs, m => by
    show wedge n (fun i => c * v i) (wedges n (vs.map _)) m = c ^ (vs.length + 1) * wedge n v (wedges n vs) m
    have h := wedge_vec n v v c 0 (wedges n (vs.map fun v i => c * v i)) m
    simp only [Int.zero_mul, Int.add_zero] at h
    rw [h, show wedges n (vs.map fun v i => c * v i) = fun m => c ^ vs.length * wedges n vs m from funext (wedges_scale n c vs), wedge_scale,
      Int.pow_succ, Int.mul_comm (c ^ vs.length) c, Int.mul_assoc]

/-! ## One elimination -/

/-- `v` with 0 in front. -/
def shift (v : Vec) : Vec
  | 0 => 0
  | i + 1 => v i

theorem wedges_shift (n : Nat) : ∀ (vs : List Vec) (m : List Bool),
    wedges (n + 1) (vs.map shift) (false :: m) = wedges n vs m ∧ wedges (n + 1) (vs.map shift) (true :: m) = 0
  | [], m => ⟨rfl, rfl⟩
  | v :: vs, m => by
    have h1 : (fun m => wedges (n + 1) (vs.map shift) (false :: m)) = wedges n vs := funext fun m => (wedges_shift n vs m).1
    have h2 : (fun m => wedges (n + 1) (vs.map shift) (true :: m)) = fun _ => 0 := funext fun m => (wedges_shift n vs m).2
    constructor
    · show wedge n v (fun m => wedges (n + 1) (vs.map shift) (false :: m)) m = _
      rw [h1]; rfl
    · show 0 * _ - wedge n v (fun m => wedges (n + 1) (vs.map shift) (true :: m)) m = 0
      rw [h2, wedge_zero]; omega

/-- Under the factor `p`, multiples of `p` in the others don't matter. -/
theorem under (n : Nat) (p : Vec) (a : Int) (f : Vec → Int) : ∀ (us : List Vec) (m : List Bool),
    wedge n p (wedges n (us.map fun u i => a * u i + -f u * p i)) m = a ^ us.length * wedge n p (wedges n us) m
  | [], m => by show _ = a ^ 0 * _; rw [Int.pow_zero, Int.one_mul]; rfl
  | u :: us, m => by
    show wedge n p (wedge n (fun i => a * u i + -f u * p i) (wedges n (us.map _))) m = a ^ (us.length + 1) * wedge n p (wedge n u (wedges n us)) m
    have ih : wedge n p (wedges n (us.map fun u i => a * u i + -f u * p i)) = fun m => a ^ us.length * wedge n p (wedges n us) m := funext (under n p a f us)
    rw [swap, wedge_vec, twice, ih, wedge_scale, swap n p u, Int.pow_succ, Int.mul_zero, Int.add_zero, Int.mul_neg, Int.mul_comm (a ^ us.length) a, Int.mul_assoc]

/-- **The step.** `p` has the entry `a` in front, and each `w` is what is left of a `u` without its front entry, `d` times too small. If `d ^ k` divides the product
of `p` and the `k` vectors `u`, then `a ^ k` divides the product of the rest of `p` and the `w`, and `a ^ (k - 1)` that of the `w`. -/
theorem step {n : Nat} {p : Vec} {d : Int} (hd : d ≠ 0) (ha : p 0 ≠ 0) (us : List (Vec × Vec))
    (h : ∀ u ∈ us, (fun i => p 0 * u.1 i + -u.1 0 * p i) = fun i => d * shift u.2 i)
    (hG : ∀ m, d ^ us.length ∣ wedge (n + 1) p (wedges (n + 1) (us.map (·.1))) m) (m : List Bool) :
    p 0 ^ us.length ∣ wedge n (fun i => p (i + 1)) (wedges n (us.map (·.2))) m ∧ p 0 ^ (us.length - 1) ∣ wedges n (us.map (·.2)) m := by
  have e1 : (us.map (·.1)).map (fun u i => p 0 * u i + -u 0 * p i) = ((us.map (·.2)).map shift).map fun v i => d * v i := by
    rw [List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left h
  have hs := fun m => wedges_shift n (us.map (·.2)) m
  have key : ∀ m, d ^ us.length * wedge (n + 1) p (wedges (n + 1) ((us.map (·.2)).map shift)) m =
      p 0 ^ us.length * wedge (n + 1) p (wedges (n + 1) (us.map (·.1))) m := by
    intro m
    have h1 := under (n + 1) p (p 0) (fun u => u 0) (us.map (·.1)) m
    rw [e1, show wedges (n + 1) (((us.map (·.2)).map shift).map fun v i => d * v i) = fun m => d ^ us.length * wedges (n + 1) ((us.map (·.2)).map shift) m from
      funext fun m => by rw [wedges_scale]; simp only [List.length_map], wedge_scale, List.length_map] at h1
    exact h1
  have hdk : d ^ us.length ≠ 0 := Int.pow_ne_zero hd
  have cancel : ∀ m, p 0 ^ us.length ∣ wedge (n + 1) p (wedges (n + 1) ((us.map (·.2)).map shift)) m := by
    intro m
    obtain ⟨z, hz⟩ := hG m
    refine ⟨z, Int.eq_of_mul_eq_mul_left hdk ((key m).trans ?_)⟩
    rw [hz, Int.mul_left_comm]
  constructor
  · have h1 := cancel (false :: m)
    have e : (fun m => wedges (n + 1) ((us.map (·.2)).map shift) (false :: m)) = wedges n (us.map (·.2)) := funext fun m => (hs m).1
    have h2 : wedge (n + 1) p (wedges (n + 1) ((us.map (·.2)).map shift)) (false :: m) = wedge n (fun i => p (i + 1)) (fun m => wedges (n + 1) ((us.map (·.2)).map shift) (false :: m)) m := rfl
    rw [h2, e] at h1; exact h1
  · cases us with
    | nil => show p 0 ^ 0 ∣ _; rw [Int.pow_zero]; exact Int.one_dvd _
    | cons u us =>
      have h1 := cancel (true :: m)
      have e : (fun m => wedges (n + 1) (((u :: us).map (·.2)).map shift) (true :: m)) = fun _ => 0 := funext fun m => (hs m).2
      have h2 : wedge (n + 1) p (wedges (n + 1) (((u :: us).map (·.2)).map shift)) (true :: m) =
          p 0 * wedges (n + 1) (((u :: us).map (·.2)).map shift) (false :: m) - wedge n (fun i => p (i + 1)) (fun m => wedges (n + 1) (((u :: us).map (·.2)).map shift) (true :: m)) m := rfl
      rw [h2, e, wedge_zero, (hs m).1, Int.sub_zero, List.length_cons, Int.pow_succ, Int.mul_comm] at h1
      exact Int.dvd_of_mul_dvd_mul_left ha h1

/-! ## Rows of a table -/

/-- A row as a vector: the sum of the vectors `C c` of its columns, each as often as the entry says. So one can look at a row in any whole-number coordinates. -/
def view : (Nat → Vec) → List Int → Vec
  | _, [], _ => 0
  | C, x :: xs, i => x * C 0 i + view (fun c => C (c + 1)) xs i

theorem view_set (v : Int) (i : Nat) : ∀ (C : Nat → Vec) (r : List Int) (q : Nat), q < r.length →
    view C (r.set q v) i = view C r i + (v - r.getD q 0) * C q i
  | _, [], _, h => nomatch h
  | C, x :: xs, 0, _ => by
    show v * C 0 i + view _ xs i = x * C 0 i + view _ xs i + (v - x) * C 0 i
    rw [Int.sub_mul]; omega
  | C, x :: xs, q + 1, h => by
    show x * C 0 i + view _ (xs.set q v) i = x * C 0 i + view _ xs i + (v - xs.getD q 0) * C (q + 1) i
    rw [view_set v i (fun c => C (c + 1)) xs q (Nat.lt_of_succ_lt_succ h)]; omega

theorem view_zip (d α β : Int) (g : Int → Int → Int) (i : Nat) : ∀ (C : Nat → Vec) (u p : List Int), u.length = p.length →
    (∀ xy ∈ u.zip p, d * g xy.1 xy.2 = α * xy.1 + β * xy.2) → d * view C (u.zipWith g p) i = α * view C u i + β * view C p i
  | _, [], [], _, _ => by show d * 0 = α * 0 + β * 0; omega
  | C, x :: xs, y :: ys, hl, h => by
    have ih := view_zip d α β g i (fun c => C (c + 1)) xs ys (Nat.succ.inj hl) fun xy hxy => h xy (.tail _ hxy)
    have h0 : d * g x y = α * x + β * y := h (x, y) (.head _)
    show d * (g x y * C 0 i + view _ (xs.zipWith g ys) i) = α * (x * C 0 i + view _ xs i) + β * (y * C 0 i + view _ ys i)
    rw [Int.mul_add, ih, ← Int.mul_assoc, h0, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_add, Int.mul_add]; omega

/-- Coordinates that pick entries. -/
theorem view_pick (J : Nat → Nat) (i : Nat) : ∀ (r : List Int) (s : Nat), view (fun c i => if c + s = J i then 1 else 0) r i = if s ≤ J i then r.getD (J i - s) 0 else 0
  | [], s => by show 0 = _; split <;> rfl
  | x :: xs, s => by
    have e : (fun c : Nat => (fun c i => if c + s = J i then (1 : Int) else 0) (c + 1)) = fun c i => if c + (s + 1) = J i then 1 else 0 :=
      funext fun c => funext fun i => by dsimp only; rw [Nat.add_right_comm, Nat.add_assoc]
    show x * (if 0 + s = J i then 1 else 0) + view (fun c : Nat => (fun c i => if c + s = J i then (1 : Int) else 0) (c + 1)) xs i = _
    rw [e, view_pick J i xs (s + 1), Nat.zero_add]
    rcases Nat.lt_trichotomy s (J i) with h | h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      have h1 : J i - s = k + 1 := by omega
      have h2 : J i - (s + 1) = k := by omega
      rw [ite_eq_right (Nat.ne_of_lt h), ite_eq_left (Nat.succ_le_of_lt h), ite_eq_left (Nat.le_of_lt h), h1, h2, List.getD_cons_succ]; omega
    · have h1 : J i - s = 0 := by omega
      rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (Nat.le_of_eq h), h1, List.getD_cons_zero]; omega
    · rw [ite_eq_right (Nat.ne_of_gt h), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- The column `q` as a coordinate of its own in front, and the others as `C` has them. -/
def split (q : Nat) (C : Nat → Vec) : Nat → Vec
  | c, 0 => if c = q then 1 else 0
  | c, i + 1 => if c = q then 0 else C c i

theorem view_front (C : Nat → Vec) (q : Nat) (r : List Int) : view (split q C) r 0 = r.getD q 0 := by
  have h : ∀ (r : List Int) (s : Nat) (C D : Nat → Vec), (∀ c, C c 0 = D c 0) → view C r 0 = view D r 0 := by
    intro r
    induction r with
    | nil => intro _ _ _ _; rfl
    | cons x xs ih => intro s C D e; show x * C 0 0 + _ = x * D 0 0 + _; rw [e 0, ih s _ (fun c => D (c + 1)) fun c => e (c + 1)]
  rw [h r 0 (split q C) (fun c i => if c + 0 = (fun _ => q) i then 1 else 0) fun c => rfl, view_pick (fun _ => q) 0 r 0, ite_eq_left (Nat.zero_le _)]; rfl

theorem view_rest (i : Nat) : ∀ (r : List Int) (C : Nat → Vec) (q : Nat), view (split q C) r (i + 1) = view C r i - r.getD q 0 * C q i
  | [], _, _ => by show 0 = 0 - 0 * _; omega
  | x :: xs, C, 0 => by
    have h : ∀ (r : List Int) (D E : Nat → Vec), (∀ c, D c (i + 1) = E c i) → view D r (i + 1) = view E r i := by
      intro r
      induction r with
      | nil => intro _ _ _; rfl
      | cons x xs ih => intro D E e; show x * D 0 (i + 1) + _ = x * E 0 i + _; rw [e 0, ih _ (fun c => E (c + 1)) fun c => e (c + 1)]
    show x * 0 + view (fun c => split 0 C (c + 1)) xs (i + 1) = x * C 0 i + view _ xs i - x * C 0 i
    rw [h xs (fun c => split 0 C (c + 1)) (fun c => C (c + 1)) fun c => ite_eq_right (Nat.succ_ne_zero c)]; omega
  | x :: xs, C, q + 1 => by
    have e : (fun c => split (q + 1) C (c + 1)) = split q fun c => C (c + 1) := funext fun c => funext fun i => by
      cases i with
      | zero => show (if c + 1 = q + 1 then _ else _) = if c = q then _ else _; simp only [Nat.succ_inj]
      | succ i => show (if c + 1 = q + 1 then _ else _) = if c = q then _ else _; simp only [Nat.succ_inj]
    show x * (if 0 = q + 1 then 0 else C 0 i) + view (fun c => split (q + 1) C (c + 1)) xs (i + 1) = x * C 0 i + view _ xs i - xs.getD q 0 * C (q + 1) i
    rw [e, view_rest i xs _ q, ite_eq_right (Nat.succ_ne_zero q).symm]; omega

/-! ## The invariant -/

/-- **What a table of a run has**: of any `k` rows, in any coordinates, each minor of order `k` is divisible by the denominator to the power `k - 1`. -/
def Whole (d : Int) (rows : List (List Int)) : Prop :=
  ∀ (n : Nat) (C : Nat → Vec) (S : List (List Int)), (∀ r ∈ S, r ∈ rows) → ∀ m, d ^ (S.length - 1) ∣ wedges n (S.map (view C)) m

/-- Whole numbers with the denominator 1 have it, whatever they are. -/
theorem whole_one (rows : List (List Int)) : Whole 1 rows := fun _ _ _ _ m => by rw [Int.one_pow]; exact Int.one_dvd _

/-- It stays where rows are left out, repeated or put in another order. -/
theorem Whole.mono {d : Int} {rows rows' : List (List Int)} (h : Whole d rows) (hs : ∀ r ∈ rows', r ∈ rows) : Whole d rows' :=
  fun n C S hS => h n C S fun r hr => hs r (hS r hr)

/-- **Two rows are enough for the next division.** -/
theorem Whole.exact {d : Int} {rows : List (List Int)} (h : Whole d rows) {p u : List Int} (hp : p ∈ rows) (hu : u ∈ rows) (q j : Nat) :
    d ∣ u.getD j 0 * p.getD q 0 - u.getD q 0 * p.getD j 0 := by
  let J : Nat → Nat := fun i => if i = 0 then q else j
  have h1 := h 2 (fun c i => if c + 0 = J i then 1 else 0) [p, u] (fun r hr => by
    cases hr with
    | head => exact hp
    | tail _ hr => cases hr with
      | head => exact hu
      | tail _ hr => cases hr) [true, true]
  have e : ∀ r i, view (fun c i => if c + 0 = J i then 1 else 0) r i = r.getD (J i) 0 := fun r i => by
    rw [view_pick J i r 0, ite_eq_left (Nat.zero_le _)]; rfl
  have w : ∀ v w : Vec, wedges 2 [v, w] [true, true] = v 0 * w 1 - v 1 * w 0 := fun v w => by
    show v 0 * (w 1 * 1 - 0) - (v 1 * (w 0 * 1 - 0) - 0) = _
    simp only [Int.mul_one, Int.sub_zero]
  rw [show d ^ ([p, u].length - 1) = d from Int.pow_one d] at h1
  simp only [List.map_cons, List.map_nil, w, e] at h1
  have e1 : u.getD j 0 * p.getD q 0 - u.getD q 0 * p.getD j 0 = p.getD (J 0) 0 * u.getD (J 1) 0 - p.getD (J 1) 0 * u.getD (J 0) 0 := by
    show _ = p.getD q 0 * u.getD j 0 - p.getD j 0 * u.getD q 0
    rw [Int.mul_comm (u.getD j 0), Int.mul_comm (u.getD q 0)]
  rw [e1]; exact h1

theorem view_scale (c : Int) (i : Nat) : ∀ (r : List Int) (C : Nat → Vec), view C (r.map (c * ·)) i = c * view C r i
  | [], _ => (Int.mul_zero c).symm
  | x :: xs, C => by
    show c * x * C 0 i + view _ (xs.map _) i = c * (x * C 0 i + view _ xs i)
    rw [view_scale c i xs, Int.mul_add, Int.mul_assoc]

theorem preimage {α β : Type} {f : α → β} {rows : List α} : ∀ {S : List β}, (∀ r ∈ S, ∃ u ∈ rows, r = f u) → ∃ us : List α, (∀ u ∈ us, u ∈ rows) ∧ S = us.map f
  | [], _ => ⟨[], nofun, rfl⟩
  | r :: S, h => by
    obtain ⟨us, h1, h2⟩ := preimage fun r hr => h r (.tail _ hr)
    obtain ⟨u, hu, e⟩ := h r (.head _)
    refine ⟨u :: us, fun x hx => ?_, by rw [e, h2]; rfl⟩
    cases hx with
    | head => exact hu
    | tail _ hx => exact h1 x hx

/-- **A sign, or any other factor,** may multiply all rows and the denominator. -/
theorem Whole.scale {d : Int} {rows new : List (List Int)} (h : Whole d rows) (c : Int) (hn : ∀ r ∈ new, ∃ u ∈ rows, r = u.map (c * ·)) : Whole (c * d) new := by
  intro n C S hS m
  obtain ⟨us, h1, rfl⟩ := preimage fun r hr => hn r (hS r hr)
  rw [List.map_map, List.length_map, show us.map (view C ∘ fun u => u.map (c * ·)) = (us.map (view C)).map fun v i => c * v i from by
    rw [List.map_map]; exact List.map_congr_left fun u _ => funext fun i => view_scale c i u C, wedges_scale, List.length_map]
  cases us with
  | nil => show (c * d) ^ 0 ∣ _; rw [Int.pow_zero]; exact Int.one_dvd _
  | cons u us =>
    show (c * d) ^ us.length ∣ c ^ (us.length + 1) * _
    rw [Int.mul_pow, Int.pow_succ, Int.mul_assoc]
    exact Int.mul_dvd_mul (Int.dvd_refl _) (Int.dvd_mul_of_dvd_right (h n C (u :: us) h1 m))

/-- What a further row needs: with `k` of the rows, its minors are divisible by `d ^ k`. -/
def Fits (d : Int) (rows : List (List Int)) (z : List Int) : Prop :=
  ∀ (n : Nat) (C : Nat → Vec) (us : List (List Int)), (∀ u ∈ us, u ∈ rows) → ∀ m, d ^ us.length ∣ wedge n (view C z) (wedges n (us.map (view C))) m

/-- `z` with a multiple of a row, or with `d` times anything, still fits. -/
theorem Fits.more {d : Int} {rows : List (List Int)} (h : Whole d rows) {z z' : List Int} (hz : Fits d rows z) {c : Int} {r : List Int}
    (hr : r ∈ rows ∨ d ∣ c) (e : ∀ C i, view C z' i = view C z i + c * view C r i) : Fits d rows z' := by
  intro n C us hus m
  rw [show view C z' = fun i => 1 * view C z i + c * view C r i from funext fun i => by rw [e, Int.one_mul], wedge_vec, Int.one_mul]
  refine Int.dvd_add (hz n C us hus m) ?_
  rcases hr with hr | hc
  · refine Int.dvd_mul_of_dvd_right (h n C (r :: us) (fun x hx => ?_) m)
    cases hx with
    | head => exact hr
    | tail _ hx => exact hus x hx
  · cases us with
    | nil => show d ^ 0 ∣ _; rw [Int.pow_zero]; exact Int.one_dvd _
    | cons u us =>
      rw [List.length_cons, Int.pow_succ, Int.mul_comm]
      exact Int.mul_dvd_mul hc (wedge_dvd (h n C (u :: us) hus) m)

theorem view_zeros (i : Nat) : ∀ (r : List Int) (C : Nat → Vec), (∀ x ∈ r, x = 0) → view C r i = 0
  | [], _, _ => rfl
  | x :: xs, C, h => by
    show x * C 0 i + view _ xs i = 0
    rw [h x (.head _), view_zeros i xs _ fun x hx => h x (.tail _ hx)]; omega

theorem fits_zeros {d : Int} {rows : List (List Int)} {z : List Int} (hz : ∀ x ∈ z, x = 0) : Fits d rows z := by
  intro n C us _ m
  have h := wedge_vec n (fun _ => 0) (fun _ => 0) 0 0 (wedges n (us.map (view C))) m
  simp only [Int.zero_mul, Int.add_zero] at h
  rw [show view C z = fun _ => 0 from funext fun i => view_zeros i z C hz, h]; exact Int.dvd_zero _

/-- One row `z` beside rows of the kind `P`. If `z` is there twice, the minors are 0. -/
theorem whole_join {d : Int} {new : List (List Int)} {z : List Int} {P : List Int → Prop} (hn : ∀ r ∈ new, r = z ∨ P r)
    (h1 : ∀ (n : Nat) (C : Nat → Vec) (S : List (List Int)), (∀ r ∈ S, P r) → ∀ m, d ^ (S.length - 1) ∣ wedges n (S.map (view C)) m)
    (h2 : ∀ (n : Nat) (C : Nat → Vec) (S : List (List Int)), (∀ r ∈ S, P r) → ∀ m, d ^ S.length ∣ wedge n (view C z) (wedges n (S.map (view C))) m) :
    Whole d new := by
  intro n C S hS m
  have other : ∀ S : List (List Int), (∀ r ∈ S, r ∈ new) → z ∉ S → ∀ r ∈ S, P r := fun S hS h0 r hr => (hn r (hS r hr)).elim (fun e => absurd (e ▸ hr) h0) id
  by_cases h0 : z ∈ S
  · obtain ⟨T, hp, hT⟩ := take_out h0
    rw [show S.length - 1 = T.length by rw [hp.length_eq]; rfl]
    refine perm_dvd (hp.map (view C)) (fun m => ?_) m
    show _ ∣ wedges n (view C z :: T.map (view C)) m
    by_cases h3 : z ∈ T
    · rw [repeated h3]; exact Int.dvd_zero _
    · exact h2 n C T (other T (fun r hr => hS r (hT r hr)) h3) m
  · exact h1 n C S (other S hS h0) m

/-- **A row that fits can join.** -/
theorem Whole.add {d : Int} {rows new : List (List Int)} (h : Whole d rows) {z : List Int} (hz : Fits d rows z) (hn : ∀ r ∈ new, r ∈ rows ∨ r = z) : Whole d new :=
  whole_join (P := (· ∈ rows)) (fun r hr => (hn r hr).symm) h hz

/-- A row after the pivot at the row `p` and the column `q`, as `Tab.pivot` makes it, before the sign. -/
def elim (d : Int) (p : List Int) (q : Nat) (u : List Int) : List Int :=
  (u.zipWith (fun x y => (x * p.getD q 0 - u.getD q 0 * y) / d) p).set q (-u.getD q 0)

theorem zip_getD : ∀ {u p : List Int} {xy : Int × Int}, xy ∈ u.zip p → ∃ j, xy = (u.getD j 0, p.getD j 0)
  | [], _, _, h => by rw [List.zip_nil_left] at h; cases h
  | _ :: _, [], _, h => by rw [List.zip_nil_right] at h; cases h
  | x :: xs, y :: ys, xy, h => by
    cases h with
    | head => exact ⟨0, rfl⟩
    | tail _ h => obtain ⟨j, e⟩ := zip_getD h; exact ⟨j + 1, e⟩

/-- `elim` in any coordinates. This is where the divisions have to be exact. -/
theorem view_elim {d : Int} {rows : List (List Int)} (h : Whole d rows) {p u : List Int} (hp : p ∈ rows) (hu : u ∈ rows)
    (hl : u.length = p.length) {q : Nat} (hq : q < p.length) (C : Nat → Vec) (i : Nat) :
    d * view C (elim d p q u) i = p.getD q 0 * view C u i - u.getD q 0 * view C p i - d * (u.getD q 0 * C q i) := by
  have e : ∀ xy ∈ u.zip p, d * ((xy.1 * p.getD q 0 - u.getD q 0 * xy.2) / d) = p.getD q 0 * xy.1 + -u.getD q 0 * xy.2 := by
    intro xy hxy
    obtain ⟨j, rfl⟩ := zip_getD hxy
    rw [Int.mul_ediv_cancel' (h.exact hp hu q j), Int.mul_comm (u.getD j 0), Int.neg_mul]; rfl
  have h1 := view_zip d (p.getD q 0) (-u.getD q 0) (fun x y => (x * p.getD q 0 - u.getD q 0 * y) / d) i C u p hl e
  have hz : (u.zipWith (fun x y => (x * p.getD q 0 - u.getD q 0 * y) / d) p).getD q 0 = 0 := by
    have : q < u.length := hl ▸ hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem this, List.getElem?_eq_getElem hq]
    show (u[q] * p.getD q 0 - u.getD q 0 * p[q]) / d = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    show (u[q] * p[q] - u[q] * p[q]) / d = 0
    rw [Int.sub_self, Int.zero_ediv]
  unfold elim
  rw [view_set _ _ _ _ _ (by rw [List.length_zipWith, hl, Nat.min_self]; exact hq), hz, Int.mul_add, h1, Int.sub_zero, Int.neg_mul, Int.neg_mul, Int.mul_neg]
  omega

/-- **A pivot keeps the invariant**, with the pivot's entry as the new denominator. The new rows are `p` with the old denominator at `q`, and rows that are eliminated.
Nothing is asked of their number, their order or their owners. -/
theorem Whole.pivot {d : Int} {rows new : List (List Int)} (hd : d ≠ 0) (h : Whole d rows) {p : List Int} (hp : p ∈ rows) {q : Nat} (ha : p.getD q 0 ≠ 0)
    (hw : ∀ r ∈ rows, r.length = p.length) (hn : ∀ r ∈ new, r = p.set q d ∨ ∃ u ∈ rows, r = elim d p q u) : Whole (p.getD q 0) new := by
  have hq : q < p.length := Nat.not_le.mp fun hq => ha (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hq]; rfl)
  have main : ∀ (n : Nat) (C : Nat → Vec) (us : List (List Int)), (∀ u ∈ us, u ∈ rows) → ∀ m,
      p.getD q 0 ^ us.length ∣ wedge n (view C (p.set q d)) (wedges n ((us.map (elim d p q)).map (view C))) m ∧
      p.getD q 0 ^ (us.length - 1) ∣ wedges n ((us.map (elim d p q)).map (view C)) m := by
    intro n C us hus m
    let P : Vec := fun i => 1 * view (split q C) p i + d * shift (C q) i
    have hP : P 0 = p.getD q 0 := by
      show 1 * view (split q C) p 0 + d * 0 = _
      rw [view_front]; omega
    have hT : (fun i => P (i + 1)) = view C (p.set q d) := funext fun i => by
      show 1 * view (split q C) p (i + 1) + d * C q i = _
      rw [view_rest, view_set _ _ _ _ _ hq, Int.sub_mul]; omega
    have hs := step (n := n) (p := P) (d := d) hd (hP ▸ ha) (us.map fun u => (view (split q C) u, view C (elim d p q u))) ?_ ?_ m
    · rw [hT, hP, List.length_map, List.map_map] at hs
      rw [List.map_map]; exact hs
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      funext i
      show P 0 * view (split q C) u i + -view (split q C) u 0 * P i = _
      rw [hP, view_front]
      cases i with
      | zero => rw [hP, view_front]; show _ = d * 0; rw [Int.neg_mul, Int.mul_comm]; omega
      | succ i =>
        show p.getD q 0 * view (split q C) u (i + 1) + -u.getD q 0 * (1 * view (split q C) p (i + 1) + d * C q i) = d * view C (elim d p q u) i
        rw [view_elim h hp (hus u hu) (hw u (hus u hu)) hq, view_rest, view_rest, Int.one_mul, Int.neg_mul, Int.mul_add, Int.mul_sub, Int.mul_sub,
          Int.mul_left_comm (u.getD q 0) (p.getD q 0), Int.mul_left_comm (u.getD q 0) d]
        omega
    · intro m
      rw [List.length_map, List.map_map]
      show _ ∣ wedge (n + 1) (fun i => 1 * view (split q C) p i + d * shift (C q) i) (wedges (n + 1) (us.map (view (split q C)))) m
      rw [wedge_vec, Int.one_mul]
      refine Int.dvd_add (h (n + 1) (split q C) (p :: us) (fun r hr => ?_) m) ?_
      · cases hr with
        | head => exact hp
        | tail _ hr => exact hus r hr
      · cases us with
        | nil => show d ^ 0 ∣ _; rw [Int.pow_zero]; exact Int.one_dvd _
        | cons u us =>
          rw [List.length_cons, Int.pow_succ, Int.mul_comm]
          exact Int.mul_dvd_mul (Int.dvd_refl d) (wedge_dvd (h (n + 1) (split q C) (u :: us) hus) m)
  refine whole_join (z := p.set q d) (P := fun r => ∃ u ∈ rows, r = elim d p q u) hn (fun n C S hS m => ?_) fun n C S hS m => ?_
  all_goals
    obtain ⟨us, h1, h2⟩ := preimage hS
    rw [h2, List.length_map]
  · exact (main n C us h1 m).2
  · exact (main n C us h1 m).1

/-! ## Tables of the simplex method -/

/-- **A table that whole numbers lead to.** A constant counts as one more column. -/
structure Good (t : Tab) : Prop where
  pos : 0 < t.den
  wide : Wide t
  whole : Whole t.den (t.eqns.map numbers)

/-- **The start of a round**, and so each restart. -/
theorem start_good {n : Nat} {facts : List (Src × Row)} (h : ∀ f ∈ facts, f.2.1.length = n) : Good (start n facts) := by
  refine ⟨Int.one_pos, fun r hr => ?_, whole_one _⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
  show f.2.1.length = ((List.range n).map Src.unknown).length
  rw [h f hf, List.length_map, List.length_range]

theorem Good.exact {t : Tab} (h : Good t) {p r : Eqn} (hp : p ∈ t.eqns) (hr : r ∈ t.eqns) (q : Nat) :
    ∀ xy ∈ (numbers r).zip (numbers p), t.den ∣ xy.1 * p.entries.getD q 0 - r.entries.getD q 0 * xy.2 := by
  intro xy hxy
  obtain ⟨j, rfl⟩ := zip_getD hxy
  exact h.whole.exact (List.mem_map_of_mem hp) (List.mem_map_of_mem hr) (q + 1) j

/-- **A pivot leads from such a table to such a table**, whichever entry other than 0 it uses. -/
theorem Good.pivot {t : Tab} (h : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : Good (t.pivot p q) := by
  have hs : ∀ s : Int, s = (if p.entries.getD q 0 < 0 then -1 else 1) → 0 < s * p.entries.getD q 0 := by
    intro s e
    by_cases c : p.entries.getD q 0 < 0
    · rw [ite_eq_left c] at e; rw [e]; omega
    · rw [ite_eq_right c] at e; rw [e]; omega
  refine ⟨hs _ rfl, fun r hr => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    show _ = (t.columns.set q p.owner).length
    rw [List.length_set]
    split
    · show ((p.entries.set q t.den).map _).length = _
      rw [List.length_map, List.length_set, h.wide p hp]
    · show (((u.entries.zipWith _ p.entries).set q _).map _).length = _
      rw [List.length_map, List.length_set, List.length_zipWith, h.wide p hp, h.wide u hu, Nat.min_self]
  · have hw : ∀ r ∈ t.eqns.map numbers, r.length = (numbers p).length := fun r hr => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      show u.entries.length + 1 = p.entries.length + 1
      rw [h.wide u hu, h.wide p hp]
    have h1 := h.whole.pivot (new := (numbers p).set (q + 1) t.den :: (t.eqns.map numbers).map (elim t.den (numbers p) (q + 1))) (Int.ne_of_gt h.pos)
      (List.mem_map_of_mem hp) (q := q + 1) ha hw fun r hr => by
        cases hr with
        | head => exact .inl rfl
        | tail _ hr => obtain ⟨u, hu, e⟩ := List.mem_map.mp hr; exact .inr ⟨u, hu, e.symm⟩
    refine h1.scale (if p.entries.getD q 0 < 0 then -1 else 1) fun r hr => ?_
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr'
    by_cases c : u.owner = p.owner
    · dsimp only; rw [ite_eq_left c]; exact ⟨_, .head _, rfl⟩
    · dsimp only; rw [ite_eq_right c]
      exact ⟨_, .tail _ (List.mem_map_of_mem (List.mem_map_of_mem hu)), rfl⟩

/-- Equations may be left out. -/
theorem Good.sub {t u : Tab} (h : Good t) (hd : u.den = t.den) (hc : u.columns = t.columns) (hs : ∀ r ∈ u.eqns, r ∈ t.eqns) : Good u :=
  ⟨hd ▸ h.pos, fun r hr => hc ▸ h.wide r (hs r hr), hd ▸ h.whole.mono fun r hr => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr; exact List.mem_map_of_mem (hs e he)⟩

theorem view_mark (d c : Int) (i : Nat) (s : Src) : ∀ (xs : List Int) (cols : List Src) (C : Nat → Vec), xs.length = cols.length →
    view C (xs.zipWith (fun x t => if t == s then x - c * d else x) cols) i = view C xs i + d * view C (cols.map fun t => if t == s then -c else 0) i
  | [], [], _, _ => by show 0 = 0 + d * 0; omega
  | x :: xs, t :: ts, C, h => by
    have ih := view_mark d c i s xs ts (fun c => C (c + 1)) (Nat.succ.inj h)
    show (if t == s then x - c * d else x) * C 0 i + view _ (xs.zipWith _ ts) i = x * C 0 i + view _ xs i + d * ((if t == s then -c else 0) * C 0 i + view _ (ts.map _) i)
    rw [ih]
    cases t == s with
    | true =>
      show (x - c * d) * _ + _ = _ + d * (-c * _ + _)
      rw [Int.sub_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_comm c d, Int.mul_assoc]; omega
    | false =>
      show x * _ + _ = _ + d * (0 * _ + _)
      rw [Int.zero_mul, Int.zero_add]; omega

/-- **Step M41's sum as one more equation.** It is a combination of rows, plus the denominator times whole numbers. -/
theorem Good.objective {t : Tab} (h : Good t) (n : Nat) (dir : M41Pair.Direction) : Good { t with eqns := t.eqns ++ [M41Pair.objective n t dir] } := by
  have key : (M41Pair.objective n t dir).entries.length = t.columns.length ∧ Fits t.den (t.eqns.map numbers) (numbers (M41Pair.objective n t dir)) := by
    suffices ∀ (dir : M41Pair.Direction) (z : Eqn), z.entries.length = t.columns.length ∧ Fits t.den (t.eqns.map numbers) (numbers z) →
        let u := dir.foldl (init := z) fun z (c, j) => match t.eqns.find? (·.owner == .unknown j) with
          | some r => (⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩ : Eqn)
          | none => ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩
        u.entries.length = t.columns.length ∧ Fits t.den (t.eqns.map numbers) (numbers u) from
      this dir ⟨.unknown n, t.columns.map fun _ => 0, 0⟩ ⟨List.length_map _, fits_zeros fun x hx => by
        cases hx with
        | head => rfl
        | tail _ hx => obtain ⟨_, _, e⟩ := List.mem_map.mp hx; exact e.symm⟩
    intro dir
    induction dir with
    | nil => exact fun _ h => h
    | cons cj dir ih =>
      obtain ⟨c, j⟩ := cj
      intro z ⟨h1, h2⟩
      dsimp only
      rw [List.foldl_cons]
      refine ih _ ?_
      dsimp only
      cases e : t.eqns.find? (·.owner == .unknown j) with
      | some r =>
        have hr := List.mem_of_find?_eq_some e
        have hl : z.entries.length = r.entries.length := h1.trans (h.wide r hr).symm
        refine ⟨by show (z.entries.zipWith _ r.entries).length = _; rw [List.length_zipWith, ← hl, Nat.min_self, h1], ?_⟩
        refine h2.more h.whole (c := c) (.inl (List.mem_map_of_mem hr)) fun C i => ?_
        have h3 := view_zip 1 1 c (fun x y => x + c * y) i C (numbers z) (numbers r) (congrArg (· + 1) hl) fun xy _ => by
          rw [Int.one_mul, Int.one_mul]
        rw [Int.one_mul, Int.one_mul] at h3; exact h3
      | none =>
        refine ⟨by show (z.entries.zipWith _ t.columns).length = _; rw [List.length_zipWith, h1, Nat.min_self], ?_⟩
        refine h2.more h.whole (c := t.den) (r := 0 :: t.columns.map fun s => if s == Src.unknown j then -c else 0) (.inr (Int.dvd_refl _)) fun C i => ?_
        show z.const * C 0 i + view _ (z.entries.zipWith _ t.columns) i = z.const * C 0 i + view _ z.entries i + t.den * (0 * C 0 i + view _ _ i)
        rw [view_mark t.den c i _ _ _ _ h1, Int.zero_mul, Int.zero_add]; omega
  refine ⟨h.pos, fun r hr => ?_, h.whole.add key.2 fun r hr => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact h.wide r hr
    · rw [List.mem_singleton.mp hr]; exact key.1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp he with he | he
    · exact .inl (List.mem_map_of_mem he)
    · rw [List.mem_singleton.mp he]; exact .inr rfl

end Cleap.Bridge.M87Exact
