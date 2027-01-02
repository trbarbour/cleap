import Cleap.Bridge.M218Joint

/-!
# Cleap.Bridge.M227Three: two guards together against the requested value (steps M227 and M227A)

doc/TASK-LEAN-AFTER-1702.md M227; doc/reports/REPORT-M227.md, doc/reports/REPORT-M227A.md. `k ≤ a + 2b` and `k ≤ 2a + b` each allow 1 as `a + b` for `k = 2`, but not together: their sum is `2k ≤ 3(a + b)`. Step M218 adds one guard to one side of the value. Here two guards that the evidence names are added to it.

* `cross`: what is tried. Every limit that the three multipliers have is a plane through 0: none is negative, and no unknown is left with a negative coefficient. Two of those planes meet in a line, and that line is one choice of multipliers.
* `corner`, `triples_complete`: **no other multipliers are needed.** If any three make the three rows contradict one another, one of these choices does.
* `pairTree`: the tree of evidence about a value, with one leaf. Only guards that the evidence names are tried (`M218Joint.cited`). `pair_found`: it finds one wherever two named rows and one side of the value are enough.

**Nothing here is trusted but step M201's check** (`M201Sum.explainPieces`), which adds the rows again. `#logic_neg_show (explaining)` asks `tree` for each result that is a sum (`M191Explain.Read.orSum`).
-/

namespace Cleap.Bridge.M227Three

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.ValRule (LineCert)
open Cleap.Bridge.M13Sum (combine sumOk)
open Cleap.Bridge.AbsCases (lin2)
open Cleap.Bridge.M177Tree

/-! ## Three multipliers and their limits -/

/-- Three numbers: the multipliers of three rows, or what the three rows have for one unknown. -/
structure Three where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Three.dot (u v : Three) : Int := u.x * v.x + u.y * v.y + u.z * v.z

/-- The line in which the planes of `u` and `v` meet. -/
def cross (u v : Three) : Three := ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- No multiplier is negative. -/
def axes : List Three := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

/-- **The smallest ratio.** Of some numbers that aren't negative, each with its change, one gets to 0 first. -/
private theorem least : ∀ {xs : List (Int × Int)}, (∀ x ∈ xs, 0 ≤ x.1) → (∃ x ∈ xs, x.2 < 0) → ∃ x ∈ xs, x.2 < 0 ∧ ∀ y ∈ xs, 0 ≤ y.1 * -x.2 + x.1 * y.2
  | [], _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | y :: xs, h0, h => by
    have hy := h0 y (.head _)
    have ht : ∀ x ∈ xs, 0 ≤ x.1 := fun x hx => h0 x (.tail _ hx)
    have self : 0 ≤ y.1 * -y.2 + y.1 * y.2 := by clear h; rw [Int.mul_neg]; omega
    have cases_ : (∃ x ∈ xs, x.2 < 0) ∨ ∀ x ∈ xs, 0 ≤ x.2 := by
      cases hb : xs.any fun x => decide (x.2 < 0) with
      | true => obtain ⟨x, hx, h⟩ := List.any_eq_true.mp hb; exact .inl ⟨x, hx, of_decide_eq_true h⟩
      | false => exact .inr fun x hx => Int.not_lt.mp (of_decide_eq_false (List.any_eq_false.mp hb x hx |> Bool.eq_false_iff.mpr))
    rcases cases_ with hn | hn
    · clear h
      obtain ⟨x, hx, h1, h2⟩ := least ht hn; clear hn
      rcases Int.lt_or_le (y.1 * -x.2 + x.1 * y.2) 0 with h3 | h3
      · have hx0 := ht x hx
        have hy2 : y.2 < 0 := by
          rcases Int.lt_or_le y.2 0 with h | h
          · exact h
          · have := Int.mul_nonneg hy (show 0 ≤ -x.2 by omega); have := Int.mul_nonneg hx0 h; omega
        refine ⟨y, .head _, hy2, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact self
        · have h4 := h2 z hz
          rcases Int.lt_or_le z.2 0 with h5 | h5
          · refine Int.nonneg_of_mul_nonneg_right (b := z.1 * -y.2 + y.1 * z.2) (a := -x.2) ?_ (by omega)
            have h6 := Int.mul_nonneg h4 (show 0 ≤ -y.2 by omega)
            have h7 := Int.mul_nonneg (show 0 ≤ -(y.1 * -x.2 + x.1 * y.2) by omega) (show 0 ≤ -z.2 by omega)
            simp only [Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm] at h6 h7 ⊢
            omega
          · have := Int.mul_nonneg (ht z hz) (show 0 ≤ -y.2 by omega); have := Int.mul_nonneg hy h5; omega
      · refine ⟨x, .tail _ hx, h1, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h3
        · exact h2 z hz
    · obtain ⟨x, hx, h1⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨x, .head _, h1, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact self
        · have h2 := hn z hz
          have := Int.mul_nonneg (ht z hz) (show 0 ≤ -x.2 by omega); have := Int.mul_nonneg hy h2; omega
      · have := hn x hx; omega

private def along (p : Int) (u : Three) (q : Int) (v : Three) : Three := ⟨p * u.x + q * v.x, p * u.y + q * v.y, p * u.z + q * v.z⟩

private theorem dot_along (w : Three) (p q : Int) (u v : Three) : w.dot (along p u q v) = p * w.dot u + q * w.dot v := by
  simp only [Three.dot, along, Int.mul_add, Int.mul_left_comm]; omega

/-- **Walking in a direction until a limit is met**: the multipliers stay right, and one more limit is reached. -/
private theorem walk {us : List Three} {c l d : Three} (h : ∀ u ∈ us, 0 ≤ u.dot l) (hc : 0 < c.dot l) (hd : 0 ≤ c.dot d) (hn : ∃ u ∈ us, u.dot d < 0) :
    ∃ u ∈ us, u.dot d < 0 ∧ ∃ l' : Three, (∀ w ∈ us, 0 ≤ w.dot l') ∧ 0 < c.dot l' ∧ u.dot l' = 0 ∧ ∀ w : Three, w.dot l = 0 → w.dot d = 0 → w.dot l' = 0 := by
  obtain ⟨x, hx, h1, h2⟩ := least (xs := us.map fun u => (u.dot l, u.dot d)) (fun x hx => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact h u hu)
    (by obtain ⟨u, hu, h⟩ := hn; exact ⟨_, List.mem_map.mpr ⟨u, hu, rfl⟩, h⟩)
  clear hn
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  dsimp only at h1 h2
  refine ⟨u, hu, h1, along (-u.dot d) l (u.dot l) d, fun w hw => ?_, ?_, ?_, fun w h3 h4 => ?_⟩
  · rw [dot_along, Int.mul_comm (-u.dot d)]; exact h2 _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  · rw [dot_along]
    have := Int.mul_pos (show 0 < -u.dot d by omega) hc; have := Int.mul_nonneg (h u hu) hd; omega
  · rw [dot_along, Int.neg_mul, Int.mul_comm (u.dot l)]; omega
  · rw [dot_along, h3, h4, Int.mul_zero, Int.mul_zero]; rfl

/-- Four vectors of three numbers depend on one another, and how. Here `l` is on the planes of `u` and `v`. -/
private theorem on_line {u v l : Three} (hu : u.dot l = 0) (hv : v.dot l = 0) (c w : Three) : w.dot (cross u v) * c.dot l = c.dot (cross u v) * w.dot l := by
  have h : w.dot (cross u v) * c.dot l - c.dot (cross u v) * w.dot l = (cross v w).dot c * u.dot l + (cross w u).dot c * v.dot l := by
    simp only [Three.dot, cross, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]; omega
  rw [hu, hv] at h; omega

/-- **Two limits are enough.** If some multipliers keep every limit of `us` and give `c` more than 0, then a line in which two of the limits meet does too. -/
theorem corner {us : List Three} {c l : Three} (ha : ∀ e ∈ axes, e ∈ us) (h : ∀ u ∈ us, 0 ≤ u.dot l) (hc : 0 < c.dot l) : ∃ u ∈ us, ∃ v ∈ us, (∀ w ∈ us, 0 ≤ w.dot (cross u v)) ∧ 0 < c.dot (cross u v) := by
  have below {d : Three} (hd : d.x < 0 ∨ d.y < 0 ∨ d.z < 0) : ∃ u ∈ us, u.dot d < 0 := by
    rcases hd with hd | hd | hd
    · exact ⟨_, ha _ (.head _), by simp only [Three.dot]; omega⟩
    · exact ⟨_, ha _ (.tail _ (.head _)), by simp only [Three.dot]; omega⟩
    · exact ⟨_, ha _ (.tail _ (.tail _ (.head _))), by simp only [Three.dot]; omega⟩
  -- Any direction that keeps `c` and lowers some multiplier.
  have start : ∃ d : Three, 0 ≤ c.dot d ∧ (d.x < 0 ∨ d.y < 0 ∨ d.z < 0) := by
    rcases Int.lt_or_le c.x 0 with hx | hx
    · exact ⟨⟨-c.y, c.x, 0⟩, by have := Int.mul_comm c.x c.y; simp only [Three.dot, Int.mul_neg]; omega, .inr (.inl hx)⟩
    · rcases Int.lt_or_le 0 c.x with hx' | hx'
      · exact ⟨⟨c.y, -c.x, 0⟩, by have := Int.mul_comm c.x c.y; simp only [Three.dot, Int.mul_neg]; omega, .inr (.inl (by show -c.x < 0; omega))⟩
      · exact ⟨⟨-1, 0, 0⟩, by simp only [Three.dot]; omega, .inl (by decide)⟩
  obtain ⟨d, hd, hn⟩ := start
  obtain ⟨u, hu, hud, l, h, hc, hl, -⟩ := walk h hc hd (below hn)
  -- Along the plane of `u`, with `c` as it is, in the direction that lowers something.
  have flat : c.dot (cross u c) = 0 ∧ u.dot (cross u c) = 0 ∧ c.dot (cross c u) = 0 ∧ u.dot (cross c u) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Three.dot, cross, Int.mul_sub, Int.mul_comm, Int.mul_left_comm] <;> omega
  have turn (v : Three) : c.dot (cross u v) = -v.dot (cross u c) ∧ c.dot (cross v u) = -v.dot (cross c u) := by
    constructor <;> simp only [Three.dot, cross, Int.mul_sub, Int.mul_comm, Int.mul_left_comm] <;> omega
  have done {p q l : Three} (hp : p.dot l = 0) (hq : q.dot l = 0) (h : ∀ w ∈ us, 0 ≤ w.dot l) (hc : 0 < c.dot l) (hs : 0 < c.dot (cross p q)) : ∀ w ∈ us, 0 ≤ w.dot (cross p q) := fun w hw =>
    Int.nonneg_of_mul_nonneg_left (by rw [on_line hp hq c w]; exact Int.mul_nonneg (Int.le_of_lt hs) (h w hw)) hc
  by_cases h1 : (cross u c).x < 0 ∨ (cross u c).y < 0 ∨ (cross u c).z < 0
  · obtain ⟨v, hv, h2, l', h', hc', hl', keep⟩ := walk h hc (by omega) (below h1)
    have hs : 0 < c.dot (cross u v) := by have := (turn v).1; omega
    exact ⟨u, hu, v, hv, done (keep u hl flat.2.1) hl' h' hc' hs, hs⟩
  by_cases h1' : (cross c u).x < 0 ∨ (cross c u).y < 0 ∨ (cross c u).z < 0
  · obtain ⟨v, hv, h2, l', h', hc', hl', keep⟩ := walk h hc (by omega) (below h1')
    have hs : 0 < c.dot (cross v u) := by have := (turn v).2; omega
    exact ⟨v, hv, u, hu, done hl' (keep u hl flat.2.2.2) h' hc' hs, hs⟩
  -- Otherwise `c` is a multiple of `u`, and `l` is on the plane of `u`.
  exfalso
  have e1 : u.x * c.dot l = c.x * u.dot l + (cross u c).z * l.y - (cross u c).y * l.z := by simp only [Three.dot, cross, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]; omega
  have e2 : u.y * c.dot l = c.y * u.dot l + (cross u c).x * l.z - (cross u c).z * l.x := by simp only [Three.dot, cross, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]; omega
  have e3 : u.z * c.dot l = c.z * u.dot l + (cross u c).y * l.x - (cross u c).x * l.y := by simp only [Three.dot, cross, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]; omega
  have z : (cross u c).x = 0 ∧ (cross u c).y = 0 ∧ (cross u c).z = 0 := by
    obtain ⟨a1, h1⟩ := not_or.mp h1; obtain ⟨a2, a3⟩ := not_or.mp h1; obtain ⟨b1, h1'⟩ := not_or.mp h1'; obtain ⟨b2, b3⟩ := not_or.mp h1'
    clear h1 h1' hn
    simp only [cross, Int.mul_comm c.x, Int.mul_comm c.y, Int.mul_comm c.z] at a1 a2 a3 b1 b2 b3 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> omega
  clear h1 h1' hn
  simp only [z.1, z.2.1, z.2.2, hl, Int.mul_zero, Int.zero_mul] at e1 e2 e3
  have zero {a : Int} (h : a * c.dot l = 0) : a = 0 := (Int.mul_eq_zero.mp h).resolve_right (by omega)
  have x0 := zero (a := u.x) (by omega); have y0 := zero (a := u.y) (by omega); have z0 := zero (a := u.z) (by omega)
  simp only [Three.dot, x0, y0, z0] at hud; omega

/-! ## Three rows -/

/-- What three rows have for each unknown. -/
def columns : List Int → List Int → List Int → List Three
  | a :: as, b :: bs, c :: cs => ⟨a, b, c⟩ :: columns as bs cs
  | _, _, _ => []

/-- **The three rows contradict one another with these multipliers**: nothing negative is left of any unknown, and the constant is positive. -/
structure Clash (g h r : Con) (l : Three) : Prop where
  sign : ∀ e ∈ axes, 0 ≤ e.dot l
  left : ∀ c ∈ columns g.cs h.cs r.cs, 0 ≤ c.dot l
  const : 0 < (Three.mk g.k h.k r.k).dot l

/-- **The multipliers that are tried**: the lines in which two limits meet. With both orders of the two, each line is there in both directions. -/
def triples (g h r : List Int) : List Three := let us := axes ++ columns g h r; us.flatMap fun u => us.map (cross u)

/-- **No other multipliers are needed.** If any three make the rows contradict one another, then three of these do. -/
theorem triples_complete {g h r : Con} {l : Three} (c : Clash g h r l) : ∃ t ∈ triples g.cs h.cs r.cs, Clash g h r t := by
  obtain ⟨u, hu, v, hv, h1, h2⟩ := corner (us := axes ++ columns g.cs h.cs r.cs) (c := ⟨g.k, h.k, r.k⟩) (l := l) (fun e he => List.mem_append_left _ he)
    (fun u hu => (List.mem_append.mp hu).elim (c.sign u) (c.left u)) c.const
  exact ⟨_, List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩, fun e he => h1 e (List.mem_append_left _ he), fun e he => h1 e (List.mem_append_right _ he), h2⟩

/-- **Two rows are three with one that isn't used**, so every clash of step M218 is one here. -/
theorem of_two {g r : Con} {l m : Int} (h : Con) (c : M218Joint.Clash g r l m) : Clash g h r ⟨l, 0, m⟩ := by
  refine ⟨fun e he => ?_, fun e he => ?_, by have := c.const; simp only [Three.dot, Int.mul_comm g.k, Int.mul_comm r.k]; omega⟩
  · have := c.first; have := c.second
    simp only [axes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [Three.dot] <;> omega
  · have go : ∀ {as bs cs : List Int}, (∀ x ∈ lin2 l as m cs, 0 ≤ x) → ∀ e ∈ columns as bs cs, 0 ≤ e.dot ⟨l, 0, m⟩ := fun {as} => by
      induction as with
      | nil => intro _ _ _ e he; cases he
      | cons a as ih =>
        intro bs cs h e he
        match bs, cs with
        | [], _ | _ :: _, [] => cases he
        | b :: bs, c :: cs =>
          rcases List.mem_cons.mp he with rfl | he
          · have : 0 ≤ l * a + m * c := h _ (.head _)
            simp only [Three.dot, Int.mul_comm a, Int.mul_comm c]; omega
          · exact ih (fun x hx => h x (.tail _ hx)) e he
    exact go c.left e he

/-! ## The leaf that has them -/

/-- The multiplier of the row at `k`: `l.x` for the row at `i`, `l.y` at `j`, and `l.z` for the value's row "at most" or, with the mark, "at least". -/
def leafOf (guards i j : Nat) (atLeast : Bool) (l : Three) : Leaf :=
  ⟨List.replicate i 0 ++ l.x :: (List.replicate (j - i - 1) 0 ++ l.y :: (List.replicate (guards - j - 1) 0 ++ if atLeast then [0, l.z] else [l.z, 0])), []⟩

private theorem combine_zeros {n : Nat} {ds : List Con} {ls : List Int} : ∀ cs : List Con, combine n (cs ++ ds) (List.replicate cs.length 0 ++ ls) = combine n ds ls
  | [] => rfl
  | c :: cs => by
    show combine n (c :: (cs ++ ds)) (0 :: (List.replicate cs.length 0 ++ ls)) = _
    rw [show combine n (c :: (cs ++ ds)) (0 :: (List.replicate cs.length 0 ++ ls)) = match combine n (cs ++ ds) (List.replicate cs.length 0 ++ ls) with
      | none => none
      | some (A, K) => some (A, K) from rfl, combine_zeros cs]
    cases combine n ds ls <;> rfl

private theorem combine_cons {n : Nat} {c : Con} {cs : List Con} {l K : Int} {ls A : List Int} (hl : 0 ≤ l) (hc : c.cs.length = n) (hA : A.length = n) (h : combine n cs ls = some (A, K)) :
    combine n (c :: cs) (l :: ls) = some (lin2 l c.cs 1 A, l * c.k + K) := by
  unfold combine
  rw [h]
  dsimp only
  split
  · rename_i h0
    rw [h0, M158Value.lin2_none (hc.trans hA.symm), Int.zero_mul, Int.zero_add]
  · rw [ite_eq_left (by rw [Bool.and_eq_true_iff]; exact ⟨decide_eq_true hl, beq_iff_eq.mpr hc⟩)]

private theorem lin2_length {l m : Int} {as bs : List Int} {n : Nat} (h1 : as.length = n) (h2 : bs.length = n) : (lin2 l as m bs).length = n := by
  unfold lin2; rw [List.length_zipWith, h1, h2, Nat.min_self]

/-- What the check adds up, and the columns. -/
private theorem sums {l : Three} : ∀ {n : Nat} {as bs cs : List Int}, as.length = n → bs.length = n → cs.length = n → (∀ u ∈ columns as bs cs, 0 ≤ u.dot l) →
    ∀ x ∈ lin2 l.x as 1 (lin2 l.y bs 1 (lin2 l.z cs 1 (List.replicate n 0))), 0 ≤ x
  | 0, [], _, _, _, _, _, _, x, hx => by cases hx
  | n + 1, a :: as, b :: bs, c :: cs, h1, h2, h3, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · have := h _ (.head _)
      simp only [Three.dot, Int.mul_comm a, Int.mul_comm b, Int.mul_comm c] at this
      show 0 ≤ l.x * a + 1 * (l.y * b + 1 * (l.z * c + 1 * 0)); omega
    · exact sums (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3) (fun u hu => h u (.tail _ hu)) x hx

/-- A place in a list splits it. -/
private theorem split_at {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) : xs = xs.take i ++ x :: xs.drop (i + 1) ∧ (xs.take i).length = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨by rw [List.getElem_cons_drop, List.take_append_drop], by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]⟩

/-- **A clash passes the check of a leaf.** -/
theorem leafOf_ok {n i j : Nat} {gs : List Con} {g h r r' : Con} {s : Bool} {l : Three} (hij : i < j) (hg : gs[i]? = some g) (hh : gs[j]? = some h) (hn : ∀ c ∈ gs, c.cs.length = n) (h2 : r.cs.length = n) (h2' : r'.cs.length = n)
    (c : Clash g h r l) : leafOk n (gs ++ if s then [r', r] else [r, r']) [] (leafOf gs.length i j s l) = true := by
  have hx : 0 ≤ l.x := by have := c.sign _ (.head _); simp only [Three.dot] at this; omega
  have hy : 0 ≤ l.y := by have := c.sign _ (.tail _ (.head _)); simp only [Three.dot] at this; omega
  have hz : 0 ≤ l.z := by have := c.sign _ (.tail _ (.tail _ (.head _))); simp only [Three.dot] at this; omega
  have h0 : (List.replicate n (0 : Int)).length = n := List.length_replicate
  have two : combine n (if s then [r', r] else [r, r']) (if s then [0, l.z] else [l.z, 0]) = some (lin2 l.z r.cs 1 (List.replicate n 0), l.z * r.k + 0) := by
    have e : combine n [] [] = some (List.replicate n 0, 0) := rfl
    cases s with
    | true =>
      have := combine_cons (c := r') (Int.le_refl 0) h2' (lin2_length h2 h0) (combine_cons hz h2 h0 e)
      rwa [M158Value.lin2_none (h2'.trans (lin2_length h2 h0).symm), Int.zero_mul, Int.zero_add] at this
    | false =>
      have h1 := combine_cons (c := r') (Int.le_refl 0) h2' h0 e
      rw [M158Value.lin2_none (h2'.trans h0.symm), Int.zero_mul, Int.zero_add] at h1
      exact combine_cons hz h2 h0 h1
  obtain ⟨e1, t1⟩ := split_at hg
  have hh' : (gs.drop (i + 1))[j - i - 1]? = some h := by rw [List.getElem?_drop, show i + 1 + (j - i - 1) = j by omega]; exact hh
  obtain ⟨e2, t2⟩ := split_at hh'
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hh).1
  generalize hA : gs.take i = A at e1 t1
  generalize hB : (gs.drop (i + 1)).take (j - i - 1) = B at e2 t2
  generalize hC : (gs.drop (i + 1)).drop (j - i - 1 + 1) = C at e2
  have t3 : C.length = gs.length - j - 1 := by rw [← hC, List.length_drop, List.length_drop]; omega
  have hgn := hn g (List.mem_of_getElem? hg); have hhn := hn h (List.mem_of_getElem? hh)
  have all : combine n (gs ++ if s then [r', r] else [r, r']) (leafOf gs.length i j s l).rows = some (lin2 l.x g.cs 1 (lin2 l.y h.cs 1 (lin2 l.z r.cs 1 (List.replicate n 0))), l.x * g.k + (l.y * h.k + (l.z * r.k + 0))) := by
    have x1 := combine_cons (c := h) hy hhn (lin2_length h2 h0) ((combine_zeros C).trans two)
    have x2 := combine_cons (c := g) hx hgn (lin2_length hhn (lin2_length h2 h0)) ((combine_zeros B).trans x1)
    have x3 := (combine_zeros A).trans x2
    rw [t1, t2, t3] at x3
    rw [show gs ++ (if s then [r', r] else [r, r']) = A ++ g :: (B ++ h :: (C ++ if s then [r', r] else [r, r'])) by
      conv => lhs; rw [e1, e2]
      simp only [List.append_assoc, List.cons_append]]
    exact x3
  unfold leafOk
  rw [Bool.and_eq_true_iff]
  refine ⟨decide_eq_true ?_, ?_⟩
  · unfold leafOf
    cases s <;> simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false] <;> omega
  · unfold sumOk
    rw [show (leafOf gs.length i j s l).assumed = [] from rfl, List.append_nil, List.map_nil, List.append_nil, List.length_replicate, all]
    have hd : ∀ (n : Nat) (A : List Int), dot A (List.replicate n 0) = 0 := fun n => by
      induction n with
      | zero => intro A; cases A <;> rfl
      | succ n ih => intro A; cases A with
        | nil => rfl
        | cons a A => show a * ((0 : Nat) : Int) + dot A (List.replicate n 0) = 0; rw [ih]; omega
    dsimp only
    rw [Bool.and_eq_true_iff]
    refine ⟨List.all_eq_true.mpr fun x hx => decide_eq_true (sums hgn hhn h2 c.left x hx), decide_eq_true ?_⟩
    have := c.const
    simp only [Three.dot, Int.mul_comm g.k, Int.mul_comm h.k, Int.mul_comm r.k] at this
    rw [hd]; omega

/-! ## The tree of a table's evidence -/

/-- All leaves of two rows of named guards and one side of the value. An equation has two rows, and they may be the two. -/
def leaves (guards value : List Con) (named : List Nat) : List Leaf :=
  let rows := guards.zipIdx.filter fun g => named.contains g.1.guard
  rows.flatMap fun (g, i) => rows.flatMap fun (h, j) => if i < j then
    value.zipIdx.flatMap fun (r, s) => (triples g.cs h.cs r.cs).map (leafOf guards.length i j (s == 1))
  else []

/-- **Two rows that the evidence names, and one side of the value.** `value` has the two rows "at most" and "at least". -/
def pairTree (n : Nat) (guards value : List Con) (c : LineCert) : Except Why Tree :=
  match (leaves guards value (M218Joint.cited c)).find? (leafOk n (guards ++ value) []) with
  | some x => .ok (.leaf x)
  | none => .error .otherRule

/-- **A tree is found wherever two named rows and one side of the value are enough**, with any multipliers. -/
theorem pair_found {n i j : Nat} {gs : List Con} {r r' g h : Con} {c : LineCert} {s : Bool} {l : Three} (hij : i < j) (hg : gs[i]? = some g) (hh : gs[j]? = some h) (hgc : g.guard ∈ M218Joint.cited c) (hhc : h.guard ∈ M218Joint.cited c)
    (hn : ∀ c ∈ gs, c.cs.length = n) (h2 : r.cs.length = n) (h2' : r'.cs.length = n) (hl : Clash g h r l) :
    ∃ t, pairTree n gs (if s then [r', r] else [r, r']) c = .ok t ∧ treeOk n (gs ++ if s then [r', r] else [r, r']) [] t = true := by
  obtain ⟨l, hw, hl⟩ := triples_complete hl
  have ok := leafOf_ok (s := s) hij hg hh hn h2 h2' hl
  have hm : leafOf gs.length i j s l ∈ leaves gs (if s then [r', r] else [r, r']) (M218Joint.cited c) := by
    refine List.mem_flatMap.mpr ⟨(g, i), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hg, List.contains_iff_mem.mpr hgc⟩, List.mem_flatMap.mpr ⟨(h, j), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hh, List.contains_iff_mem.mpr hhc⟩, ?_⟩⟩
    dsimp only
    rw [ite_eq_left hij]
    exact List.mem_flatMap.mpr ⟨(r, if s then 1 else 0), by cases s <;> simp, List.mem_map.mpr ⟨l, hw, by cases s <;> rfl⟩⟩
  unfold pairTree
  cases hf : (leaves gs (if s then [r', r] else [r, r']) (M218Joint.cited c)).find? (leafOk n (gs ++ if s then [r', r] else [r, r']) []) with
  | none => exact absurd ok (List.find?_eq_none.mp hf _ hm)
  | some x => exact ⟨.leaf x, rfl, List.find?_some (p := leafOk n _ []) hf⟩

/-- The reader of a sum: today's first, so that nothing that it reads gets other words. -/
def tree (n : Nat) (guards value : List Con) (c : LineCert) : Except Why Tree :=
  match M218Joint.tree n guards value c with
  | .ok t => .ok t
  | .error w => match pairTree n guards value c with
    | .ok t => .ok t
    | .error _ => .error w

end Cleap.Bridge.M227Three
