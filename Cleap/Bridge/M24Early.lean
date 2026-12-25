import Cleap.Bridge.M14Find

/-!
# Cleap.Bridge.M24Early: a sum of guards that is seen before the elimination ends (step M24)

doc/TASK-LEAN-PARALLEL-501.md, M24; trace: `doc/trace/M24.md`. An experiment that no rule of the library uses. The elimination of step M14 reads
its multipliers when all unknowns are gone. A row may say `0 < k` with no unknown long before, and then a later step can still stop at a
limit, and the finder says nothing. Here the rows are looked through at the start and after each step:

* `early` returns the first candidate at once. It loses no success and never costs more (`early_reply`), but may give other multipliers;
* `held` remembers it and goes on, and uses it only where the elimination stops. It keeps each old reply but the stops (`held_reply`).

Both answer the same requests (`same_success`). The order of the unknowns is a parameter, for the tests; the finder's own is `List.range n`.
Nothing found here is trusted: a candidate is checked on the guards where it is seen, and `answer` checks it again.
-/

open Cleap.Source (Ctx Env Rel)
open Cleap.Bridge.AbsRules (Atom)

namespace Cleap.Bridge.M24Early

open Cleap.Bridge.AbsCases
open Cleap.Bridge.M14Find

/-! ## Looking for a candidate -/

/-- What is asked of the coefficients of a row. -/
abbrev Test : Type := List Int → Bool

/-- No unknown is left in the row. -/
def zeros : Test := fun cs => cs.all fun c => decide (c = 0)

/-- No coefficient is negative. As no unknown is negative, `Σ c · y + k ≤ 0` is impossible with `0 < k`. -/
def nonneg : Test := fun cs => cs.all fun c => decide (0 ≤ c)

/-- **The first row with a positive constant that passes the test, and whose multipliers the check accepts.** -/
def look (t : Test) (ok : List Int → Bool) : List FMRow → Option (List Int)
  | [] => none
  | r :: rs => if decide (0 < r.k) && t r.co && ok r.mult then some r.mult else look t ok rs

/-- What a scan is, for the steps. -/
abbrev Look : Type := List FMRow → Option (List Int)

/-- A scan with the check on the guards themselves. It is the check of the rule (`rowsOk_eq`). -/
def scan (t : Test) (n : Nat) (rows : List Row) : Look := look t (rowsOk n rows)

/-! ## The steps -/

/-- What one step of M14's elimination comes to: a limit, or the next rows. -/
inductive Next where
  | stop (limit : Limit) (need : Nat) (used : Work)
  | go (rows : List FMRow) (used : Work)

/-- One step of M14's `steps` with the sharpest bounds for the last unknown; `js` are the unknowns after `j`. -/
def advance (b : Budget) (j : Nat) (js : List Nat) (rs : List FMRow) (w : Work) : Next :=
  let rs := lastCut (j :: js) rs
  let made := w.combos + combosAt j rs
  let next := countAt j (fun c => decide (c = 0)) rs + combosAt j rs
  if b.combos < made then .stop .combos made w
  else if b.rows < next then .stop .rows next w
  else
    let rs' := fmStep j rs
    let top := rowsTop rs'
    if b.size < top then .stop .size top { w with combos := made }
    else .go rs' ⟨made, max w.rows next, max w.size top⟩

/-- A scan, unless it is one of the `skip` first ones, which are left out. -/
def seen (s : Look) (skip : Nat) (rs : List FMRow) : Option (List Int) := match skip with
  | 0 => s rs
  | _ + 1 => none

/-- The candidate that was remembered, or else a new one. -/
def kept (h : Option (List Int)) (s : Look) (skip : Nat) (rs : List FMRow) : Option (List Int) := match h with
  | some v => some v
  | none => seen s skip rs

/-- **Return a candidate at once.** `skip` is how many scans are left out, from the start on. After the last step no scan is needed. -/
def early (s : Look) (b : Budget) : Nat → List Nat → List FMRow → Work → Elim
  | _, [], rs, w => .done (contradictions rs) w
  | skip, j :: js, rs, w =>
    match seen s skip rs with
    | some v => .done [v] w
    | none => match advance b j js rs w with
      | .stop l k w => .stopped l (some j) k w
      | .go rs w => early s b (skip - 1) js rs w

/-- **Remember a candidate**, and use it only if a later step stops. After the first one nothing is looked through. -/
def held (s : Look) (b : Budget) : Nat → Option (List Int) → List Nat → List FMRow → Work → Elim
  | _, _, [], rs, w => .done (contradictions rs) w
  | skip, h, j :: js, rs, w =>
    let h := kept h s skip rs
    match advance b j js rs w with
    | .stop l k w => match h with
      | some v => .done [v] w
      | none => .stopped l (some j) k w
    | .go rs w => held s b (skip - 1) h js rs w

/-- The rows of the guards, if they are within the budget, and then `run`. -/
def start (run : List FMRow → Work → Elim) (b : Budget) (n : Nat) (rows : List Row) : Elim :=
  let count := startCount n rows
  if b.rows < count then .stopped .rows none count ⟨0, 0, 0⟩
  else
    let rs := startRows n rows
    let top := rowsTop rs
    if b.size < top then .stopped .size none top ⟨0, count, 0⟩
    else run rs ⟨0, count, top⟩

/-- M14's elimination with the unknowns in the order `js`. -/
def elimIn (js : List Nat) (b : Budget) (n : Nat) (rows : List Row) : Elim := start (steps b lastCut js) b n rows

/-- The same, returning a candidate at once. -/
def elimEarly (t : Test) (skip : Nat) (js : List Nat) (b : Budget) (n : Nat) (rows : List Row) : Elim :=
  start (early (scan t n rows) b skip js) b n rows

/-- The same, remembering a candidate. -/
def elimHeld (t : Test) (skip : Nat) (js : List Nat) (b : Budget) (n : Nat) (rows : List Row) : Elim :=
  start (held (scan t n rows) b skip none js) b n rows

/-- The control: in M14's order it is M14's elimination. -/
theorem elimIn_range (b : Budget) (n : Nat) (rows : List Row) : elimIn (List.range n) b n rows = elimSharp b n rows := rfl

/-- **The finder of this step**: M14's order, no negative coefficient, and no scan before the third (`skip_two`). -/
def finder (b : Budget) : Fallback := fun n => elimEarly nonneg 2 (List.range n) b n

/-! ## A step is M14's step -/

theorem steps_cons {b : Budget} {j : Nat} {js : List Nat} {rs : List FMRow} {w : Work} :
    steps b lastCut (j :: js) rs w = match advance b j js rs w with
      | .stop l k w => .stopped l (some j) k w
      | .go rs w => steps b lastCut js rs w := by
  unfold advance
  rw [steps]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem advance_go {b : Budget} {j : Nat} {js : List Nat} {rs rs' : List FMRow} {w w' : Work} (h : advance b j js rs w = .go rs' w') :
    rs' = fmStep j (lastCut (j :: js) rs) ∧ w.combos ≤ w'.combos ∧ w.rows ≤ w'.rows ∧ w.size ≤ w'.size := by
  unfold advance at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, Nat.le_add_right _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩

theorem advance_stop {b : Budget} {j : Nat} {js : List Nat} {rs : List FMRow} {w w' : Work} {l : Limit} {k : Nat}
    (h : advance b j js rs w = .stop l k w') : w.combos ≤ w'.combos ∧ w.rows ≤ w'.rows ∧ w.size ≤ w'.size := by
  unfold advance at h
  dsimp only at h
  split at h
  · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · split at h
      · cases h; exact ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _⟩
      · cases h

theorem mem_lastCut {js : List Nat} {rs : List FMRow} {r : FMRow} (h : r ∈ lastCut js rs) : r ∈ rs := by
  unfold lastCut at h
  split at h
  · exact mem_sharp h
  · exact h

/-! ## The check on a combination of two rows

`combineRows` by coordinates: a multiplier `l` of a guard adds `l` times its coefficients and `l` times its constant. -/

/-- A guard may have this multiplier. -/
def Allowed (r : Row) (l : Int) : Prop := l ≠ 0 → admits r.rel l = true ∧ r.const.isSome = true

theorem allowed_zero (r : Row) : Allowed r 0 := fun h => absurd rfl h

theorem getD_scale (l : Int) : ∀ (cs A : List Int) (j : Nat), cs.length = A.length →
    (List.zipWith (fun c a => l * c + a) cs A).getD j 0 = l * cs.getD j 0 + A.getD j 0
  | [], [], _, _ => (Int.mul_zero l).symm ▸ rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: cs, _ :: A, j + 1, h => getD_scale l cs A j (Nat.succ.inj h)

theorem combine_cons {n : Nat} {r : Row} {rs : List Row} {l : Int} {ls A : List Int} {K : Int} (hr : r.coeffs.length = n)
    (h : combineRows n rs ls = some (A, K)) (hA : A.length = n) (ha : Allowed r l) :
    ∃ B, combineRows n (r :: rs) (l :: ls) = some (B, l * r.const.getD 0 + K) ∧ B.length = n ∧
      ∀ j, B.getD j 0 = l * r.coeffs.getD j 0 + A.getD j 0 := by
  unfold combineRows
  rw [h]
  dsimp only
  by_cases hl : l = 0
  · subst hl
    exact ⟨A, by rw [ite_eq_left rfl, Int.zero_mul, Int.zero_add], hA, fun j => by rw [Int.zero_mul, Int.zero_add]⟩
  · obtain ⟨h1, h2⟩ := ha hl
    rw [ite_eq_right hl, ite_eq_left h1]
    cases hk : r.const with
    | none => rw [hk] at h2; cases h2
    | some k =>
      exact ⟨_, rfl, by rw [List.length_zipWith, hr, hA, Nat.min_self], fun j => getD_scale l _ _ j (hr.trans hA.symm)⟩

theorem combine_cons_inv {n : Nat} {r : Row} {rs : List Row} {l : Int} {ls B : List Int} {M : Int}
    (h : combineRows n (r :: rs) (l :: ls) = some (B, M)) : Allowed r l ∧ ∃ A K, combineRows n rs ls = some (A, K) := by
  unfold combineRows at h
  split at h
  · cases h
  · rename_i A K hA
    refine ⟨fun hl => ?_, A, K, hA⟩
    rw [ite_eq_right hl] at h
    split at h
    · rename_i h1
      split at h
      · rename_i k hk; exact ⟨h1, by rw [hk]; rfl⟩
      · cases h
    · cases h

theorem combine_length {n : Nat} : ∀ {rows : List Row} {ls A : List Int} {K : Int}, (∀ r ∈ rows, r.coeffs.length = n) →
    combineRows n rows ls = some (A, K) → A.length = n
  | [], [], _, _, _, h => by cases h; exact List.length_replicate
  | [], _ :: _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, h => nomatch h
  | r :: rows, l :: ls, _, _, hw, h => by
    obtain ⟨ha, A, K, hA⟩ := combine_cons_inv h
    obtain ⟨B, hB, hl, -⟩ := combine_cons (hw r (.head _)) hA (combine_length (fun r hr => hw r (.tail _ hr)) hA) ha
    rw [h] at hB; cases hB; exact hl

theorem allowed_lin {r : Row} {x y a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : Allowed r x) (hy : Allowed r y) : Allowed r (a * x + b * y) := by
  intro h
  have hs : r.const.isSome = true := by
    by_cases h0 : x = 0
    · by_cases h1 : y = 0
      · subst h0; subst h1; exact absurd (by rw [Int.mul_zero, Int.mul_zero]; rfl) h
      · exact (hy h1).2
    · exact (hx h0).2
  refine ⟨?_, hs⟩
  cases hr : r.rel with
  | eq => rfl
  | le =>
    have hp : ∀ z, Allowed r z → 0 ≤ z := by
      intro z hz
      by_cases h0 : z = 0
      · exact h0 ▸ Int.le_refl _
      · have := (hz h0).1; rw [hr] at this; exact of_decide_eq_true this
    exact decide_eq_true (Int.add_nonneg (Int.mul_nonneg ha (hp x hx)) (Int.mul_nonneg hb (hp y hy)))

/-- **The sum of a combination is the combination of the sums.** -/
theorem combine_lin {n : Nat} {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ {rows : List Row} {xs ys A B : List Int} {K L : Int},
    (∀ r ∈ rows, r.coeffs.length = n) → combineRows n rows xs = some (A, K) → combineRows n rows ys = some (B, L) →
    ∃ C, combineRows n rows (lin2 a xs b ys) = some (C, a * K + b * L) ∧ C.length = n ∧ ∀ j, C.getD j 0 = a * A.getD j 0 + b * B.getD j 0
  | [], [], [], _, _, _, _, _, h, h' => by
    cases h; cases h'
    have hz : ∀ m j : Nat, (List.replicate m (0 : Int)).getD j 0 = 0 := by
      intro m; induction m with
      | zero => exact fun _ => rfl
      | succ m ih => exact fun j => by cases j with | zero => rfl | succ j => exact ih j
    exact ⟨List.replicate n 0, by rw [Int.mul_zero, Int.mul_zero]; rfl, List.length_replicate, fun j => by rw [hz, Int.mul_zero, Int.mul_zero]; rfl⟩
  | [], _ :: _, _, _, _, _, _, _, h, _ => nomatch h
  | [], [], _ :: _, _, _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h => nomatch h
  | r :: rows, x :: xs, y :: ys, _, _, _, _, hw, h, h' => by
    have hr := hw r (.head _)
    have hw' : ∀ r ∈ rows, r.coeffs.length = n := fun r hr => hw r (.tail _ hr)
    obtain ⟨hx, A, K, hA⟩ := combine_cons_inv h
    obtain ⟨hy, B, L, hB⟩ := combine_cons_inv h'
    obtain ⟨A', h1, -, h2⟩ := combine_cons hr hA (combine_length hw' hA) hx
    obtain ⟨B', h1', -, h2'⟩ := combine_cons hr hB (combine_length hw' hB) hy
    rw [h] at h1; cases h1
    rw [h'] at h1'; cases h1'
    obtain ⟨C, hC, hl, hj⟩ := combine_lin ha hb hw' hA hB
    obtain ⟨D, hD, hl', hj'⟩ := combine_cons hr hC hl (allowed_lin ha hb hx hy)
    have e : ∀ c u v : Int, (a * x + b * y) * c + (a * u + b * v) = a * (x * c + u) + b * (y * c + v) := by
      intro c u v
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc]; omega
    exact ⟨D, by rw [← e]; exact hD, hl', fun j => by rw [hj', hj, h2, h2', e]⟩

/-! ## What a row says about its multipliers -/

/-- The row `0 ≤ y`. It is no guard, so it has no multiplier. -/
def bound (n m i : Nat) : FMRow := ⟨unit n i (-1), 0, List.replicate m 0⟩

/-- **A row and the sum that its multipliers make of the guards**: the same constant, and coefficients that are at most those of the sum. They
are less only where `0 ≤ y` was used, and that is for an unknown that is gone: for one in `js` they are the same, unless the row is a
bound itself. -/
structure Backed (n : Nat) (rows : List Row) (js : List Nat) (r : FMRow) (A : List Int) : Prop where
  width : r.co.length = n
  sum : combineRows n rows r.mult = some (A, r.k)
  most : ∀ j, r.co.getD j 0 ≤ A.getD j 0
  same : (∀ j ∈ js, r.co.getD j 0 = A.getD j 0) ∨ ∃ i, r = bound n rows.length i
  gone : ∀ j, j < n → j ∉ js → r.co.getD j 0 = 0

/-- Every row is backed. -/
def AllBacked (n : Nat) (rows : List Row) (js : List Nat) (rs : List FMRow) : Prop := ∀ r ∈ rs, ∃ A, Backed n rows js r A

theorem getD_zeros : ∀ m j : Nat, (List.replicate m (0 : Int)).getD j 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, j + 1 => getD_zeros m j

theorem unit_len : ∀ (m i : Nat) (l : Int), (unit m i l).length = m
  | 0, _, _ => rfl
  | _ + 1, 0, _ => congrArg (· + 1) List.length_replicate
  | m + 1, i + 1, l => congrArg (· + 1) (unit_len m i l)

theorem unit_ne (l : Int) : ∀ (m i j : Nat), j ≠ i → (unit m i l).getD j 0 = 0
  | 0, _, _, _ => rfl
  | _ + 1, 0, 0, h => absurd rfl h
  | m + 1, 0, j + 1, _ => getD_zeros m j
  | _ + 1, _ + 1, 0, _ => rfl
  | m + 1, i + 1, j + 1, h => unit_ne l m i j fun e => h (congrArg (· + 1) e)

theorem unit_at (l : Int) : ∀ (m i : Nat), i < m → (unit m i l).getD i 0 = l
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, i + 1, h => unit_at l m i (Nat.lt_of_succ_lt_succ h)

theorem combine_zeros {n : Nat} : ∀ rows : List Row, combineRows n rows (List.replicate rows.length 0) = some (List.replicate n 0, 0)
  | [] => rfl
  | r :: rows => by
    show (match combineRows n rows (List.replicate rows.length 0) with
      | none => none
      | some (A, K) => if (0 : Int) = 0 then some (A, K) else _) = _
    rw [combine_zeros rows]; rfl

theorem combine_unit {n : Nat} {l : Int} : ∀ {rows : List Row} {i : Nat} (hi : i < rows.length), (∀ r ∈ rows, r.coeffs.length = n) →
    Allowed rows[i] l → ∃ A, combineRows n rows (unit rows.length i l) = some (A, l * rows[i].const.getD 0) ∧
      ∀ j, A.getD j 0 = l * rows[i].coeffs.getD j 0
  | r :: rows, 0, _, hw, ha => by
    obtain ⟨B, hB, -, hj⟩ := combine_cons (hw r (.head _)) (combine_zeros rows) List.length_replicate ha
    exact ⟨B, by rw [Int.add_zero] at hB; exact hB, fun j => by rw [hj, getD_zeros, Int.add_zero]; rfl⟩
  | r :: rows, i + 1, hi, hw, ha => by
    have hw' : ∀ r ∈ rows, r.coeffs.length = n := fun r hr => hw r (.tail _ hr)
    obtain ⟨A, hA, hj⟩ := combine_unit (Nat.lt_of_succ_lt_succ hi) hw' ha
    obtain ⟨B, hB, -, hj'⟩ := combine_cons (hw r (.head _)) hA (combine_length hw' hA) (allowed_zero r)
    exact ⟨B, by rw [Int.zero_mul, Int.zero_add] at hB; exact hB, fun j => by rw [hj', hj, Int.zero_mul, Int.zero_add]; rfl⟩

theorem getD_neg : ∀ (xs : List Int) (j : Nat), (xs.map (- ·)).getD j 0 = -xs.getD j 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, j + 1 => getD_neg xs j

theorem mem_start {n : Nat} {rows : List Row} {r : FMRow} (h : r ∈ startRows n rows) :
    (∃ i, ∃ hi : i < rows.length, ∃ k, rows[i].const = some k ∧
      (r = ⟨rows[i].coeffs, k, unit rows.length i 1⟩ ∨
        rows[i].rel = .eq ∧ r = ⟨rows[i].coeffs.map (- ·), -k, unit rows.length i (-1)⟩)) ∨
    ∃ i, i < n ∧ r = bound n rows.length i := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range.mp hi
    refine .inl ⟨i, hi, ?_⟩
    unfold guardRows at hr
    rw [show rows.getD i ⟨[], none, .le⟩ = rows[i] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl] at hr
    generalize rows[i] = g at hr ⊢
    obtain ⟨co, _ | k, _ | _⟩ := g
    · cases hr
    · cases hr
    all_goals refine ⟨k, rfl, ?_⟩
    · rcases List.mem_singleton.mp hr with rfl; exact .inl rfl
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl rfl
      · rcases List.mem_singleton.mp hr with rfl; exact .inr ⟨rfl, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact .inr ⟨i, List.mem_range.mp hi, rfl⟩

theorem start_backed {n : Nat} {rows : List Row} {js : List Nat} (hw : ∀ r ∈ rows, r.coeffs.length = n) (hj : ∀ j, j < n → j ∈ js) :
    AllBacked n rows js (startRows n rows) := by
  intro r hr
  have hg : ∀ j, j < n → j ∉ js → r.co.getD j 0 = 0 := fun j h h' => absurd (hj j h) h'
  rcases mem_start hr with ⟨i, hi, k, hk, rfl | ⟨he, rfl⟩⟩ | ⟨i, hi, rfl⟩
  · obtain ⟨A, hA, h1⟩ := combine_unit (l := 1) hi hw fun _ => ⟨by cases rows[i].rel <;> rfl, by rw [hk]; rfl⟩
    have h1 : ∀ j, rows[i].coeffs.getD j 0 = A.getD j 0 := fun j => by rw [h1, Int.one_mul]
    exact ⟨A, hw _ (List.getElem_mem hi), by rw [hk, Int.one_mul] at hA; exact hA, fun j => Int.le_of_eq (h1 j), .inl fun j _ => h1 j, hg⟩
  · obtain ⟨A, hA, h1⟩ := combine_unit (l := -1) hi hw fun _ => ⟨by rw [he]; rfl, by rw [hk]; rfl⟩
    have h1 : ∀ j, (rows[i].coeffs.map (- ·)).getD j 0 = A.getD j 0 := fun j => by rw [h1, getD_neg, Int.neg_one_mul]
    exact ⟨A, (List.length_map _).trans (hw _ (List.getElem_mem hi)), by rw [hk, Int.neg_one_mul] at hA; exact hA,
      fun j => Int.le_of_eq (h1 j), .inl fun j _ => h1 j, hg⟩
  · refine ⟨_, unit_len _ _ _, combine_zeros rows, fun j => ?_, .inr ⟨i, rfl⟩, hg⟩
    rw [getD_zeros]
    by_cases h : j = i
    · subst h; show (unit n j (-1)).getD j 0 ≤ 0; rw [unit_at _ _ _ hi]; decide
    · show (unit n i (-1)).getD j 0 ≤ 0; rw [unit_ne _ _ _ _ h]; exact Int.le_refl _

theorem getD_lin (a b : Int) : ∀ (xs ys : List Int) (j : Nat), xs.length = ys.length →
    (lin2 a xs b ys).getD j 0 = a * xs.getD j 0 + b * ys.getD j 0
  | [], [], _, _ => by show (0 : Int) = a * 0 + b * 0; rw [Int.mul_zero, Int.mul_zero]; rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, j + 1, h => getD_lin a b xs ys j (Nat.succ.inj h)

/-- **A step keeps this**, whatever unknown it removes. -/
theorem step_backed {n : Nat} {rows : List Row} {j : Nat} {js : List Nat} {rs : List FMRow} (hw : ∀ r ∈ rows, r.coeffs.length = n)
    (hj : j ∉ js) (h : AllBacked n rows (j :: js) rs) : AllBacked n rows js (fmStep j rs) := by
  intro r hr
  have old : ∀ {r : FMRow} {i}, i ∉ js → i ≠ j → i ∉ j :: js := fun h1 h2 h => (List.mem_cons.mp h).elim h2 h1
  rcases mem_fmStep.mp hr with ⟨hr, h0⟩ | ⟨p, hp, hp0, q, hq, hq0, rfl⟩
  · obtain ⟨A, hA⟩ := h r hr
    refine ⟨A, hA.width, hA.sum, hA.most, hA.same.imp (fun h i hi => h i (.tail _ hi)) id, fun i hi hn => ?_⟩
    by_cases hij : i = j
    · exact hij ▸ h0
    · exact hA.gone i hi (old (r := r) hn hij)
  · obtain ⟨A, hA⟩ := h p hp
    obtain ⟨B, hB⟩ := h q hq
    have hl := hA.width.trans hB.width.symm
    have ha : (0 : Int) ≤ (q.co.getD j 0).natAbs := Int.natCast_nonneg _
    have hb := Int.le_of_lt hp0
    obtain ⟨C, hC, -, hc⟩ := combine_lin ha hb hw hA.sum hB.sum
    have hv := fun i => getD_lin (q.co.getD j 0).natAbs (p.co.getD j 0) p.co q.co i hl
    refine ⟨C, ?_, hC, fun i => ?_, .inl fun i hi => ?_, fun i hi hn => ?_⟩
    · show (List.zipWith _ _ _).length = n
      rw [List.length_zipWith, ← hl, Nat.min_self]; exact hA.width
    · show (lin2 _ _ _ _).getD i 0 ≤ _
      rw [hv, hc]
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (hA.most i) ha) (Int.mul_le_mul_of_nonneg_left (hB.most i) hb)
    · show (lin2 _ _ _ _).getD i 0 = _
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      have h1 : p.co.getD i 0 = A.getD i 0 := by
        rcases hA.same with h | ⟨i', rfl⟩
        · exact h i (.tail _ hi)
        · refine absurd hp0 (Int.not_lt.mpr ?_)
          have := hA.most j
          have hs := hA.sum
          rw [show (bound n rows.length i').mult = List.replicate rows.length 0 from rfl, combine_zeros] at hs
          cases hs
          rw [getD_zeros] at this; exact this
      have h2 : q.co.getD i 0 = B.getD i 0 := by
        rcases hB.same with h | ⟨i', rfl⟩
        · exact h i (.tail _ hi)
        · have hs := hB.sum
          rw [show (bound n rows.length i').mult = List.replicate rows.length 0 from rfl, combine_zeros] at hs
          cases hs
          have e : j = i' := Decidable.byContradiction fun e => by
            rw [show (bound n rows.length i').co = unit n i' (-1) from rfl, unit_ne _ _ _ _ e] at hq0; exact absurd hq0 (Int.lt_irrefl _)
          rw [getD_zeros]; exact unit_ne _ _ _ _ (e ▸ hij)
      rw [hv, hc, h1, h2]
    · show (lin2 _ _ _ _).getD i 0 = 0
      rw [hv]
      by_cases hij : i = j
      · subst hij
        rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hq0), Int.neg_mul, Int.mul_comm]
        exact Int.add_left_neg _
      · rw [hA.gone i hi (old (r := p) hn hij), hB.gone i hi (old (r := q) hn hij), Int.mul_zero, Int.mul_zero]; rfl

theorem all_getD {p : Int → Bool} (h0 : p 0 = true) : ∀ {xs : List Int}, xs.all p = true ↔ ∀ j, p (xs.getD j 0) = true
  | [] => ⟨fun _ _ => h0, fun _ => rfl⟩
  | x :: xs => by
    rw [List.all_cons, Bool.and_eq_true, all_getD h0 (xs := xs)]
    exact ⟨fun h j => by cases j with | zero => exact h.1 | succ j => exact h.2 j, fun h => ⟨h 0, fun j => h (j + 1)⟩⟩

theorem nonneg_iff {cs : List Int} : nonneg cs = true ↔ ∀ j, 0 ≤ cs.getD j 0 :=
  (all_getD rfl).trans ⟨fun h j => of_decide_eq_true (h j), fun h j => decide_eq_true (h j)⟩

theorem zeros_nonneg {cs : List Int} (h : zeros cs = true) : nonneg cs = true :=
  nonneg_iff.mpr fun j => Int.le_of_eq (of_decide_eq_true ((all_getD rfl).mp h j)).symm

/-- **The test on a row decides the check of its multipliers on the guards.** So the check rejects no candidate, and to ask it for the other rows
finds nothing more: a bound `0 ≤ y` lowers a coefficient only to zero, when its unknown goes. -/
theorem backed_ok {n : Nat} {rows : List Row} {js : List Nat} {r : FMRow} {A : List Int} (h : Backed n rows js r A) :
    rowsOk n rows r.mult = (nonneg r.co && decide (0 < r.k)) := by
  have hA : (A.all fun a => decide (0 ≤ a)) = nonneg A := rfl
  unfold rowsOk
  rw [h.sum]
  dsimp only
  rw [hA]
  cases hk : decide (0 < r.k) with
  | false => rw [Bool.and_false, Bool.and_false]
  | true =>
    rw [Bool.and_true, Bool.and_true, Bool.eq_iff_iff, nonneg_iff, nonneg_iff]
    refine ⟨fun hn j => ?_, fun hn j => Int.le_trans (hn j) (h.most j)⟩
    rcases h.same with hs | ⟨i, rfl⟩
    · by_cases hm : j ∈ js
      · rw [hs j hm]; exact hn j
      · by_cases hl : j < n
        · rw [h.gone j hl hm]; exact Int.le_refl _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.width]; exact Nat.le_of_not_lt hl)]; exact Int.le_refl _
    · exact absurd (of_decide_eq_true hk) (Int.lt_irrefl _)

/-! ## A candidate that is seen is not lost later -/

/-- What holds of the rows while the unknowns `js` are left. The order is free, but each unknown comes once. -/
structure State (n : Nat) (rows : List Row) (js : List Nat) (rs : List FMRow) : Prop where
  once : js.Nodup
  lt : ∀ j ∈ js, j < n
  backed : AllBacked n rows js rs
  bounds : ∀ j ∈ js, bound n rows.length j ∈ rs

/-- An order that has each of the unknowns once. -/
def Order (n : Nat) (js : List Nat) : Prop := js.Nodup ∧ ∀ j, j ∈ js ↔ j < n

/-- The library's proof uses choice. -/
theorem range_once : ∀ n : Nat, (List.range n).Nodup
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ]
    exact List.pairwise_append.mpr ⟨range_once n, List.pairwise_singleton _ _, fun x hx y hy =>
      Nat.ne_of_lt (List.mem_singleton.mp hy ▸ List.mem_range.mp hx)⟩

theorem range_order (n : Nat) : Order n (List.range n) := ⟨range_once n, fun _ => List.mem_range⟩

theorem start_state {n : Nat} {rows : List Row} {js : List Nat} (hw : ∀ r ∈ rows, r.coeffs.length = n) (hj : Order n js) :
    State n rows js (startRows n rows) where
  once := hj.1
  lt j h := (hj.2 j).mp h
  backed := start_backed hw fun j h => (hj.2 j).mpr h
  bounds j h := List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr ((hj.2 j).mp h), rfl⟩)

theorem State.step {n : Nat} {rows : List Row} {j : Nat} {js : List Nat} {rs : List FMRow} (hw : ∀ r ∈ rows, r.coeffs.length = n)
    (h : State n rows (j :: js) rs) : State n rows js (fmStep j rs) :=
  have hn := List.nodup_cons.mp h.once
  { once := hn.2
    lt := fun i hi => h.lt i (.tail _ hi)
    backed := step_backed hw hn.1 h.backed
    bounds := fun i hi => mem_fmStep.mpr (.inl ⟨h.bounds i (.tail _ hi), unit_ne _ _ _ _ fun e => hn.1 (e ▸ hi)⟩) }

theorem State.after {n : Nat} {rows : List Row} (hw : ∀ r ∈ rows, r.coeffs.length = n) : ∀ {js : List Nat} {rs : List FMRow},
    State n rows js rs → State n rows [] (after js rs)
  | [], _, h => h
  | _ :: js, _, h => State.after hw (js := js) (h.step hw)

/-- **From a row with a positive constant and no negative coefficient, the full elimination gets a contradiction**: where its unknown goes, such a
row is combined with the bound `0 ≤ y`, or it stays. -/
theorem stays {n : Nat} {rows : List Row} (hw : ∀ r ∈ rows, r.coeffs.length = n) : ∀ {js : List Nat} {rs : List FMRow} {r : FMRow},
    State n rows js rs → r ∈ rs → 0 < r.k → nonneg r.co = true → contradictions (after js rs) ≠ []
  | [], _, _, _, hr, hk, _ => List.ne_nil_of_mem (mem_contradictions.mpr ⟨_, hr, hk, rfl⟩)
  | j :: js, rs, r, h, hr, hk, hc => by
    have hc' := nonneg_iff.mp hc
    by_cases h0 : r.co.getD j 0 = 0
    · exact stays hw (js := js) (h.step hw) (mem_fmStep.mpr (.inl ⟨hr, h0⟩)) hk hc
    · have hp : 0 < r.co.getD j 0 := Int.lt_iff_le_and_ne.mpr ⟨hc' j, Ne.symm h0⟩
      have hu : (bound n rows.length j).co.getD j 0 = -1 := unit_at _ _ _ (h.lt j (.head _))
      obtain ⟨_, hA⟩ := h.backed r hr
      refine stays hw (js := js) (h.step hw) (mem_fmStep.mpr (.inr ⟨r, hr, hp, _, h.bounds j (.head _), by rw [hu]; decide, rfl⟩)) ?_ (nonneg_iff.mpr fun i => ?_)
      · show 0 < _ * r.k + _ * (0 : Int)
        rw [hu, Int.mul_zero, Int.add_zero]; show 0 < 1 * r.k; rw [Int.one_mul]; exact hk
      · show 0 ≤ (lin2 _ _ _ _).getD i 0
        rw [getD_lin _ _ r.co (bound n rows.length j).co i (hA.width.trans (unit_len n j (-1)).symm), hu]
        by_cases hi : i = j
        · subst hi; rw [hu]; show 0 ≤ 1 * _ + _; rw [Int.one_mul, Int.mul_neg_one, Int.add_right_neg]; exact Int.le_refl _
        · rw [show (bound n rows.length j).co.getD i 0 = 0 from unit_ne _ _ _ _ hi, Int.mul_zero, Int.add_zero]
          exact Int.mul_nonneg (Int.natCast_nonneg _) (hc' i)

/-- **Every vector of an elimination that ends passes the check.** So one that ends without a sum has no vector at all. -/
theorem done_ok {n : Nat} {rows : List Row} (hw : ∀ r ∈ rows, r.coeffs.length = n) {b : Budget} {js : List Nat} {rs : List FMRow}
    {w w' : Work} {vs : List (List Int)} (h : State n rows js rs) (hd : steps b lastCut js rs w = .done vs w') :
    ∀ v ∈ vs, rowsOk n rows v = true := by
  intro v hv
  obtain ⟨r, hr, hk, rfl⟩ := mem_contradictions.mp ((steps_sharp hd).1 v hv)
  obtain ⟨A, hA⟩ := (h.after hw).backed r hr
  rw [backed_ok hA, decide_eq_true hk, Bool.and_true, nonneg_iff]
  intro j
  by_cases hj : j < n
  · rw [hA.gone j hj List.not_mem_nil]; exact Int.le_refl _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hA.width]; exact Nat.le_of_not_lt hj)]; exact Int.le_refl _

theorem look_some {t : Test} {ok : List Int → Bool} : ∀ {rs : List FMRow} {v : List Int}, look t ok rs = some v →
    ∃ r ∈ rs, 0 < r.k ∧ t r.co = true ∧ r.mult = v ∧ ok v = true
  | [], _, h => nomatch h
  | r :: rs, v, h => by
    unfold look at h
    split at h
    · rename_i hr
      cases h
      have h1 := Bool.and_eq_true_iff.mp hr
      have h2 := Bool.and_eq_true_iff.mp h1.1
      exact ⟨r, .head _, of_decide_eq_true h2.1, h2.2, rfl, h1.2⟩
    · obtain ⟨r, hr, h⟩ := look_some h
      exact ⟨r, .tail _ hr, h⟩

theorem look_none {t : Test} {ok : List Int → Bool} : ∀ {rs : List FMRow}, (∀ r ∈ rs, ok r.mult = false) → look t ok rs = none
  | [], _ => rfl
  | r :: rs, h => by
    unfold look
    rw [h r (.head _), Bool.and_false, ite_eq_right Bool.false_ne_true]
    exact look_none fun r hr => h r (.tail _ hr)

/-- **The check costs no candidate**: the scan gives the first row that passes the test. -/
theorem scan_first {t : Test} (ht : ∀ cs, t cs = true → nonneg cs = true) {n : Nat} {rows : List Row} {js : List Nat} : ∀ {rs : List FMRow},
    AllBacked n rows js rs → scan t n rows rs = (rs.find? fun r => decide (0 < r.k) && t r.co).map (·.mult)
  | [], _ => rfl
  | r :: rs, h => by
    have ih := scan_first ht (rs := rs) fun r hr => h r (.tail _ hr)
    obtain ⟨A, hA⟩ := h r (.head _)
    show (if _ then _ else _) = _
    rw [List.find?_cons, backed_ok hA]
    cases hk : decide (0 < r.k) with
    | false => exact ih
    | true =>
      cases h1 : t r.co with
      | false => exact ih
      | true => rw [ht _ h1]; rfl

/-! ## The two ways, and the elimination without scans -/

/-- No more of anything. -/
def Work.Le (w w' : Work) : Prop := w.combos ≤ w'.combos ∧ w.rows ≤ w'.rows ∧ w.size ≤ w'.size

theorem Work.Le.trans {a b c : Work} (h : Work.Le a b) (h' : Work.Le b c) : Work.Le a c :=
  ⟨Nat.le_trans h.1 h'.1, Nat.le_trans h.2.1 h'.2.1, Nat.le_trans h.2.2 h'.2.2⟩

theorem Work.Le.refl (a : Work) : Work.Le a a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem early_grows {s : Look} {b : Budget} : ∀ {js : List Nat} {skip : Nat} {rs : List FMRow} {w : Work}, Work.Le w (early s b skip js rs w).used
  | [], _, _, _ => Work.Le.refl _
  | j :: js, skip, rs, w => by
    unfold early
    split
    · exact Work.Le.refl _
    · split
      · rename_i h; exact advance_stop h
      · rename_i h; exact Work.Le.trans (advance_go h).2 early_grows

/-- Without scans it is M14's elimination. -/
theorem early_never {b : Budget} : ∀ {js : List Nat} {skip : Nat} {rs : List FMRow} {w : Work},
    early (fun _ => none) b skip js rs w = steps b lastCut js rs w
  | [], _, _, _ => rfl
  | j :: js, skip, rs, w => by
    rw [steps_cons]
    unfold early
    split
    · rename_i h; unfold seen at h; split at h <;> cases h
    · cases advance b j js rs w with
      | stop => rfl
      | go => exact early_never

/-- **A scan that sees more returns the same or returns before**, and then with no more work. -/
theorem early_mono {s s' : Look} {b : Budget} (hs : ∀ rs, s' rs = none → s rs = none) :
    ∀ {js : List Nat} {skip : Nat} {rs : List FMRow} {w : Work}, early s' b skip js rs w = early s b skip js rs w ∨
      ∃ v w', early s' b skip js rs w = .done [v] w' ∧ (∃ rs, s' rs = some v) ∧ Work.Le w' (early s b skip js rs w).used
  | [], _, _, _ => .inl rfl
  | j :: js, skip, rs, w => by
    cases hc : seen s' skip rs with
    | some v =>
      refine .inr ⟨v, w, by unfold early; rw [hc], ?_, early_grows⟩
      cases skip with
      | zero => exact ⟨rs, hc⟩
      | succ => cases hc
    | none =>
      have hc' : seen s skip rs = none := by
        cases skip with
        | zero => exact hs rs hc
        | succ => rfl
      unfold early
      rw [hc, hc']
      dsimp only
      cases advance b j js rs w with
      | stop => exact .inl rfl
      | go rs w => exact early_mono hs

theorem scan_ok {t : Test} {n : Nat} {rows : List Row} {rs : List FMRow} {v : List Int} (h : scan t n rows rs = some v) : rowsOk n rows v = true := by
  obtain ⟨_, _, _, _, _, h⟩ := look_some h; exact h

/-- A remembered candidate changes only a stop. -/
theorem held_some {s : Look} {b : Budget} {v : List Int} : ∀ {js : List Nat} {skip : Nat} {rs : List FMRow} {w : Work},
    held s b skip (some v) js rs w = match steps b lastCut js rs w with
      | .stopped _ _ _ w => .done [v] w
      | .done vs w => .done vs w
  | [], _, _, _ => rfl
  | j :: js, skip, rs, w => by
    rw [steps_cons]
    unfold held
    dsimp only
    cases advance b j js rs w with
    | stop => rfl
    | go rs w => exact held_some

theorem held_cases {s : Look} {b : Budget} : ∀ {js : List Nat} {skip : Nat} {rs : List FMRow} {w : Work},
    held s b skip none js rs w = steps b lastCut js rs w ∨ ∃ v l j k w', held s b skip none js rs w = .done [v] w' ∧
      steps b lastCut js rs w = .stopped l j k w' ∧ ∃ rs, s rs = some v
  | [], _, _, _ => .inl rfl
  | j :: js, skip, rs, w => by
    cases hc : seen s skip rs with
    | some v =>
      have e : held s b skip none (j :: js) rs w = held s b skip (some v) (j :: js) rs w := by
        unfold held kept; dsimp only; rw [hc]
      rw [e, held_some]
      cases hd : steps b lastCut (j :: js) rs w with
      | done => exact .inl rfl
      | stopped l j k w =>
        refine .inr ⟨v, l, j, k, w, rfl, rfl, ?_⟩
        cases skip with
        | zero => exact ⟨rs, hc⟩
        | succ => cases hc
    | none =>
      have e : held s b skip none (j :: js) rs w = match advance b j js rs w with
          | .stop l k w => .stopped l (some j) k w
          | .go rs w => held s b (skip - 1) none js rs w := by
        rw [held]; unfold kept; dsimp only; rw [hc]
      rw [e, steps_cons]
      cases advance b j js rs w with
      | stop => exact .inl rfl
      | go rs w => exact held_cases

section Runs

variable {t : Test} {n : Nat} {rows : List Row} {b : Budget} (ht : ∀ cs, t cs = true → nonneg cs = true) (hw : ∀ r ∈ rows, r.coeffs.length = n)
include ht hw

/-- Where a scan sees a candidate, the elimination of all unknowns ends with a vector if it ends. -/
theorem seen_ends {js : List Nat} {rs : List FMRow} {w w' : Work} {v : List Int} {vs : List (List Int)} (h : State n rows js rs)
    (hs : scan t n rows rs = some v) (hd : steps b lastCut js rs w = .done vs w') : vs ≠ [] := by
  obtain ⟨r, hr, hk, hc, -, -⟩ := look_some hs
  exact fun e => stays hw h hr hk (ht _ hc) ((steps_sharp hd).2 e)

/-- **The two ways side by side**: either no candidate is seen, and both are the old elimination; or the first returns the candidate, and the
second has a vector too. -/
theorem both_runs : ∀ {js : List Nat} {skip : Nat} {rs : List FMRow} {w : Work}, State n rows js rs →
    (early (scan t n rows) b skip js rs w = steps b lastCut js rs w ∧ held (scan t n rows) b skip none js rs w = steps b lastCut js rs w) ∨
    ∃ v w', early (scan t n rows) b skip js rs w = .done [v] w' ∧ (held (scan t n rows) b skip none js rs w).vectors ≠ [] ∧
      ∀ vs w'', steps b lastCut js rs w = .done vs w'' → vs ≠ []
  | [], _, _, _, _ => .inl ⟨rfl, rfl⟩
  | j :: js, skip, rs, w, h => by
    cases hc : seen (scan t n rows) skip rs with
    | some v =>
      have hd := fun vs w'' => seen_ends ht hw (b := b) (w := w) (w' := w'') (vs := vs) (v := v) h (by
        cases skip with
        | zero => exact hc
        | succ => cases hc)
      refine .inr ⟨v, w, by unfold early; rw [hc], ?_, hd⟩
      have e : held (scan t n rows) b skip none (j :: js) rs w = held (scan t n rows) b skip (some v) (j :: js) rs w := by
        unfold held kept; dsimp only; rw [hc]
      rw [e, held_some]
      cases hs : steps b lastCut (j :: js) rs w with
      | stopped => exact List.cons_ne_nil _ _
      | done => exact hd _ _ hs
    | none =>
      have e1 : early (scan t n rows) b skip (j :: js) rs w = match advance b j js rs w with
          | .stop l k w => .stopped l (some j) k w
          | .go rs w => early (scan t n rows) b (skip - 1) js rs w := by rw [early]; rw [hc]
      have e2 : held (scan t n rows) b skip none (j :: js) rs w = match advance b j js rs w with
          | .stop l k w => .stopped l (some j) k w
          | .go rs w => held (scan t n rows) b (skip - 1) none js rs w := by
        rw [held]; unfold kept; dsimp only; rw [hc]
      rw [e1, e2, steps_cons]
      cases ha : advance b j js rs w with
      | stop => exact .inl ⟨rfl, rfl⟩
      | go rs' w' =>
        cases js with
        | nil => exact .inl ⟨rfl, rfl⟩
        | cons j' js =>
          have hr : rs' = fmStep j rs := (advance_go ha).1
          exact both_runs (hr ▸ h.step hw)

end Runs

/-! ## What the finder says -/

theorem start_cases (b : Budget) (n : Nat) (rows : List Row) :
    (∃ l k w, ∀ run, start run b n rows = .stopped l none k w) ∨ ∃ w, ∀ run, start run b n rows = run (startRows n rows) w := by
  unfold start
  dsimp only
  split
  · exact .inl ⟨_, _, _, fun _ => rfl⟩
  · split
    · exact .inl ⟨_, _, _, fun _ => rfl⟩
    · exact .inr ⟨_, fun _ => rfl⟩

/-- What the finder makes of vectors that all pass. -/
theorem answer_done {Q : Fallback} {n : Nat} {rows : List Row} {vs : List (List Int)} {w : Work} (hq : Q n rows = .done vs w)
    (hv : ∀ v ∈ vs, rowsOk n rows v = true) (hp : firstOk (rowsOk n rows) (pairProposer n rows) = none) (hl : ¬ rows.length ≤ 2) :
    answer Q n rows = (match vs.head? with | none => .noSum 0 w | some v => .sum v w) := by
  unfold answer
  rw [hp]
  dsimp only
  rw [ite_eq_right hl, hq]
  dsimp only
  cases vs with
  | nil => rfl
  | cons v vs => unfold firstOk; rw [ite_eq_left (hv v (.head _))]; rfl

/-- Replies differ only by what the fallback says, and that is asked only after the pairs. -/
theorem answer_or (Q : Fallback) (n : Nat) (rows : List Row) :
    (∀ Q', answer Q' n rows = answer Q n rows) ∨ (firstOk (rowsOk n rows) (pairProposer n rows) = none ∧ ¬ rows.length ≤ 2) := by
  cases hp : firstOk (rowsOk n rows) (pairProposer n rows) with
  | some => exact .inl fun Q' => by unfold answer; rw [hp]
  | none =>
    by_cases hl : rows.length ≤ 2
    · exact .inl fun Q' => by unfold answer; rw [hp]; dsimp only; rw [ite_eq_left hl, ite_eq_left hl]
    · exact .inr ⟨rfl, hl⟩

theorem answer_congr {Q Q' : Fallback} {n : Nat} {rows : List Row} (h : Q n rows = Q' n rows) : answer Q n rows = answer Q' n rows := by
  unfold answer; rw [h]

theorem answer_stopped {Q : Fallback} {n : Nat} {rows : List Row} {l : Limit} {j : Option Nat} {k : Nat} {w : Work}
    (hq : Q n rows = .stopped l j k w) (hp : firstOk (rowsOk n rows) (pairProposer n rows) = none) (hl : ¬ rows.length ≤ 2) :
    answer Q n rows = .stopped l j k w := by
  unfold answer; rw [hp]; dsimp only; rw [ite_eq_right hl, hq]

/-- A reply that carries no answer but a certain end: no vector was found though all unknowns went. -/
def Reply.ended : Reply → Bool
  | .noSum .. => true
  | _ => false

section Replies

variable {t : Test} {n : Nat} {rows : List Row} {b : Budget} {js : List Nat} {skip : Nat}

/-- **Remembering keeps every reply but the stops**, multipliers and work included; and where a stop becomes a sum, the work is that of the stop.
This needs nothing of the test, the order or the guards. -/
theorem held_reply : answer (elimHeld t skip js b) n rows = answer (elimIn js b) n rows ∨
    ∃ ls l j k w, answer (elimIn js b) n rows = .stopped l j k w ∧ answer (elimHeld t skip js b) n rows = .sum ls w := by
  rcases answer_or (elimIn js b) n rows with h | ⟨hp, hl⟩
  · exact .inl (h _)
  rcases start_cases b n rows with ⟨l, k, w, h⟩ | ⟨w, h⟩
  · exact .inl (answer_congr ((h _).trans (h _).symm))
  · rcases held_cases (s := scan t n rows) (b := b) (js := js) (skip := skip) (rs := startRows n rows) (w := w) with e | ⟨v, l, j, k, w', e, e', rs, hs⟩
    · exact .inl (answer_congr ((h _).trans (e.trans (h _).symm)))
    · refine .inr ⟨v, l, j, k, w', answer_stopped ((h _).trans e') hp hl, ?_⟩
      exact answer_done ((h _).trans e) (fun x hx => List.mem_singleton.mp hx ▸ scan_ok hs) hp hl

/-- What remembering uses is what the old elimination uses. -/
theorem held_used : (elimHeld t skip js b n rows).used = (elimIn js b n rows).used := by
  unfold elimHeld elimIn
  rcases start_cases b n rows with ⟨l, k, w, h⟩ | ⟨w, h⟩
  · rw [h, h]
  · rw [h, h]
    rcases held_cases (s := scan t n rows) (b := b) (js := js) (skip := skip) (rs := startRows n rows) (w := w) with e | ⟨v, l, j, k, w', e, e', -⟩
    · rw [e]
    · rw [e, e']; rfl

/-- **Returning at once never uses more** than the old elimination, whatever the test and the order. So it is within the budget (`elim_used`). -/
theorem early_used : Work.Le (elimEarly t skip js b n rows).used (elimIn js b n rows).used := by
  unfold elimEarly elimIn
  rcases start_cases b n rows with ⟨l, k, w, h⟩ | ⟨w, h⟩
  · rw [h, h]; exact Work.Le.refl _
  · rw [h, h, ← early_never (skip := skip)]
    rcases early_mono (s := fun _ => none) (s' := scan t n rows) (b := b) (fun _ _ => rfl) (js := js) (skip := skip)
      (rs := startRows n rows) (w := w) with e | ⟨v, w', e, -, hu⟩
    · rw [e]; exact Work.Le.refl _
    · rw [e]; exact hu

variable (ht : ∀ cs, t cs = true → nonneg cs = true) (hw : ∀ r ∈ rows, r.coeffs.length = n) (hj : Order n js)
include ht hw hj

/-- **Returning at once loses no success and no certain end.** Where the reply isn't the old one it is a sum, and the old one was a sum or a stop. -/
theorem early_reply : answer (elimEarly t skip js b) n rows = answer (elimIn js b) n rows ∨
    ∃ ls w, answer (elimEarly t skip js b) n rows = .sum ls w ∧ Reply.ended (answer (elimIn js b) n rows) = false := by
  rcases answer_or (elimIn js b) n rows with h | ⟨hp, hl⟩
  · exact .inl (h _)
  rcases start_cases b n rows with ⟨l, k, w, h⟩ | ⟨w, h⟩
  · exact .inl (answer_congr ((h _).trans (h _).symm))
  have hs := start_state hw hj
  rcases both_runs ht hw (b := b) (skip := skip) (w := w) hs with ⟨e, -⟩ | ⟨v, w', e, -, hv⟩
  · exact .inl (answer_congr ((h _).trans (e.trans (h _).symm)))
  · refine .inr ⟨v, w', ?_, ?_⟩
    · refine answer_done ((h _).trans e) (fun x hx => ?_) hp hl
      rcases early_mono (s := fun _ => none) (s' := scan t n rows) (b := b) (fun _ _ => rfl) (js := js) (skip := skip)
        (rs := startRows n rows) (w := w) with e' | ⟨v', _, e', ⟨_, hs⟩, -⟩
      · exact done_ok hw hs (early_never.symm.trans (e'.symm.trans e)) x hx
      · rw [e] at e'; cases e'; exact List.mem_singleton.mp hx ▸ scan_ok hs
    · cases hd : steps b lastCut js (startRows n rows) w with
      | stopped => rw [answer_stopped (Q := elimIn js b) ((h _).trans hd) hp hl]; rfl
      | done vs w'' =>
        rw [answer_done (Q := elimIn js b) ((h _).trans hd) (done_ok hw hs hd) hp hl]
        cases vs with
        | nil => exact absurd rfl (hv _ _ hd)
        | cons => rfl

/-- **Both ways answer the same requests.** -/
theorem same_success : (answer (elimEarly t skip js b) n rows).vector.isSome = (answer (elimHeld t skip js b) n rows).vector.isSome := by
  rcases answer_or (elimIn js b) n rows with h | ⟨hp, hl⟩
  · rw [h, h (elimHeld t skip js b)]
  rcases start_cases b n rows with ⟨l, k, w, h⟩ | ⟨w, h⟩
  · rw [answer_congr (Q := elimEarly t skip js b) (Q' := elimHeld t skip js b) ((h _).trans (h _).symm)]
  have hs := start_state hw hj
  have hh : ∀ v ∈ (held (scan t n rows) b skip none js (startRows n rows) w).vectors, rowsOk n rows v = true := by
    rcases held_cases (s := scan t n rows) (b := b) (js := js) (skip := skip) (rs := startRows n rows) (w := w) with e | ⟨v, _, _, _, _, e, -, _, hs'⟩
    · rw [e]
      cases hd : steps b lastCut js (startRows n rows) w with
      | stopped => exact fun _ h => nomatch h
      | done vs w'' => exact done_ok hw hs hd
    · rw [e]; exact fun x hx => List.mem_singleton.mp hx ▸ scan_ok hs'
  rcases both_runs ht hw (b := b) (skip := skip) (w := w) hs with ⟨e, e'⟩ | ⟨v, w', e, hv, hd⟩
  · rw [answer_congr (Q := elimEarly t skip js b) (Q' := elimHeld t skip js b) ((h _).trans ((e.trans e'.symm).trans (h _).symm))]
  · have h1 : ∃ ls w1, answer (elimEarly t skip js b) n rows = .sum ls w1 := by
      refine ⟨v, w', answer_done ((h _).trans e) (fun x hx => ?_) hp hl⟩
      rcases early_mono (s := fun _ => none) (s' := scan t n rows) (b := b) (fun _ _ => rfl) (js := js) (skip := skip)
        (rs := startRows n rows) (w := w) with e' | ⟨v', _, e', ⟨_, hs'⟩, -⟩
      · exact done_ok hw hs (early_never.symm.trans (e'.symm.trans e)) x hx
      · rw [e] at e'; cases e'; exact List.mem_singleton.mp hx ▸ scan_ok hs'
    obtain ⟨ls, w1, h1⟩ := h1
    rw [h1]
    cases he : held (scan t n rows) b skip none js (startRows n rows) w with
    | stopped => rw [he] at hv; exact absurd rfl hv
    | done vs w'' =>
      rw [he] at hv hh
      rw [answer_done (Q := elimHeld t skip js b) ((h _).trans he) hh hp hl]
      cases vs with
      | nil => exact absurd rfl hv
      | cons => rfl

end Replies

/-- **The weaker test sees no less and never costs more**: a row without unknowns has no negative coefficient. -/
theorem nonneg_first {skip : Nat} {js : List Nat} {b : Budget} {n : Nat} {rows : List Row} :
    Work.Le (elimEarly nonneg skip js b n rows).used (elimEarly zeros skip js b n rows).used ∧
      ((answer (elimEarly zeros skip js b) n rows).vector.isSome → (answer (elimEarly nonneg skip js b) n rows).vector.isSome) := by
  have hz : ∀ rs, scan nonneg n rows rs = none → scan zeros n rows rs = none := by
    intro rs
    induction rs with
    | nil => exact fun _ => rfl
    | cons r rs ih =>
      intro h
      unfold scan look at h ⊢
      split at h
      · cases h
      · rename_i h1
        rw [ite_eq_right, show look zeros (rowsOk n rows) rs = none from ih h]
        intro h2
        have h2 := Bool.and_eq_true_iff.mp h2
        have h3 := Bool.and_eq_true_iff.mp h2.1
        exact h1 (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h3.1, zeros_nonneg h3.2⟩, h2.2⟩)
  rcases start_cases b n rows with ⟨l, k, w, h⟩ | ⟨w, h⟩
  · have e : elimEarly nonneg skip js b n rows = elimEarly zeros skip js b n rows := (h _).trans (h _).symm
    exact ⟨e ▸ Work.Le.refl _, by rw [answer_congr e]; exact id⟩
  rcases early_mono hz (b := b) (js := js) (skip := skip) (rs := startRows n rows) (w := w) with e | ⟨v, w', e, ⟨_, hs⟩, hu⟩
  · have e : elimEarly nonneg skip js b n rows = elimEarly zeros skip js b n rows := (h _).trans (e.trans (h _).symm)
    exact ⟨e ▸ Work.Le.refl _, by rw [answer_congr e]; exact id⟩
  · have e : elimEarly nonneg skip js b n rows = .done [v] w' := (h _).trans e
    refine ⟨by rw [e, show elimEarly zeros skip js b n rows = _ from h _]; exact hu, fun hi => ?_⟩
    rcases answer_or (elimEarly zeros skip js b) n rows with h' | ⟨hp, hl⟩
    · rw [h']; exact hi
    · rw [answer_done e (fun x hx => List.mem_singleton.mp hx ▸ scan_ok hs) hp hl]; rfl

/-! ## The first two scans see nothing that the pairs miss

A row of the start uses one guard, and a row after one step two. -/

/-- How many guards a vector uses. -/
def uses (ls : List Int) : Nat := ls.countP (· != 0)

theorem uses_replicate : ∀ m : Nat, uses (List.replicate m 0) = 0
  | 0 => rfl
  | m + 1 => uses_replicate m

theorem uses_cons (x : Int) (xs : List Int) : uses (x :: xs) = uses xs + if x != 0 then 1 else 0 := List.countP_cons

theorem uses_unit (l : Int) : ∀ m i : Nat, uses (unit m i l) ≤ 1
  | 0, _ => Nat.zero_le _
  | m + 1, 0 => by
    show uses (l :: List.replicate m 0) ≤ 1
    rw [uses_cons, uses_replicate, Nat.zero_add]; split <;> decide
  | m + 1, i + 1 => uses_unit l m i

theorem uses_lin (a b : Int) : ∀ xs ys : List Int, uses (lin2 a xs b ys) ≤ uses xs + uses ys
  | [], ys => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x :: xs, y :: ys => by
    have ih := uses_lin a b xs ys
    show uses ((a * x + b * y) :: lin2 a xs b ys) ≤ _
    rw [uses_cons, uses_cons, uses_cons]
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · subst hx; subst hy; rw [Int.mul_zero, Int.mul_zero]; exact ih
      · rw [ite_eq_left (show (y != 0) = true from bne_iff_ne.mpr hy)]; split <;> omega
    · rw [ite_eq_left (show (x != 0) = true from bne_iff_ne.mpr hx)]; split <;> omega

theorem start_uses {n : Nat} {rows : List Row} : ∀ r ∈ startRows n rows, uses r.mult ≤ 1 := by
  intro r hr
  rcases mem_start hr with ⟨i, _, _, _, rfl | ⟨_, rfl⟩⟩ | ⟨i, _, rfl⟩
  · exact uses_unit _ _ _
  · exact uses_unit _ _ _
  · exact Nat.le_trans (Nat.le_of_eq (uses_replicate _)) (Nat.zero_le _)

theorem step_uses {j : Nat} {rs : List FMRow} {c : Nat} (h : ∀ r ∈ rs, uses r.mult ≤ c) : ∀ r ∈ fmStep j rs, uses r.mult ≤ c + c := by
  intro r hr
  rcases mem_fmStep.mp hr with ⟨hr, _⟩ | ⟨p, hp, -, q, hq, -, rfl⟩
  · exact Nat.le_trans (h r hr) (Nat.le_add_right _ _)
  · exact Nat.le_trans (uses_lin _ _ _ _) (Nat.add_le_add (h p hp) (h q hq))

section Skip

variable {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {t : Test} {b : Budget}

theorem width (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) : ∀ r ∈ rowsOf n ρ cs, r.coeffs.length = n := by
  intro r hr
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
  exact (List.length_map _).trans List.length_range

theorem scan_two (hp : findRefutN pairProposer n ρ cs = none) {rs : List FMRow} (h : ∀ r ∈ rs, uses r.mult ≤ 2) :
    scan t n (rowsOf n ρ cs) rs = none := by
  refine look_none fun r hr => ?_
  rw [rowsOk_eq]
  cases hc : refutesN n ρ cs r.mult with
  | false => rfl
  | true => have := findRefutN_support2 hc (h r hr); rw [hp] at this; cases this

/-- **To leave out the first two scans changes no reply**: what they could see the pairs have found. For both ways, any order and any test. -/
theorem skip_two (js : List Nat) : answer (elimEarly t 2 js b) n (rowsOf n ρ cs) = answer (elimEarly t 0 js b) n (rowsOf n ρ cs) ∧
    answer (elimHeld t 2 js b) n (rowsOf n ρ cs) = answer (elimHeld t 0 js b) n (rowsOf n ρ cs) := by
  cases hp : findRefutN pairProposer n ρ cs with
  | some ls => rw [answer_pair hp, answer_pair hp, answer_pair hp, answer_pair hp]; exact ⟨rfl, rfl⟩
  | none =>
    rcases start_cases b n (rowsOf n ρ cs) with ⟨l, k, w, h⟩ | ⟨w, h⟩
    · exact ⟨answer_congr ((h _).trans (h _).symm), answer_congr ((h _).trans (h _).symm)⟩
    have h0 : scan t n (rowsOf n ρ cs) (startRows n (rowsOf n ρ cs)) = none :=
      scan_two hp fun r hr => Nat.le_trans (start_uses r hr) (by decide)
    refine ⟨answer_congr ((h _).trans (.trans ?_ (h _).symm)), answer_congr ((h _).trans (.trans ?_ (h _).symm))⟩
    · cases js with
      | nil => rfl
      | cons j js =>
        rw [early, early]; unfold seen; rw [h0]; dsimp only
        cases ha : advance b j js (startRows n (rowsOf n ρ cs)) w with
        | stop => rfl
        | go rs w =>
          have h1 : scan t n (rowsOf n ρ cs) rs = none :=
            scan_two hp ((advance_go ha).1 ▸ step_uses fun r hr => start_uses r (mem_lastCut hr))
          cases js with
          | nil => rfl
          | cons j js => dsimp only; rw [early, early]; unfold seen; rw [h1]; rfl
    · cases js with
      | nil => rfl
      | cons j js =>
        rw [held, held]; unfold kept seen; rw [h0]; dsimp only
        cases ha : advance b j js (startRows n (rowsOf n ρ cs)) w with
        | stop => rfl
        | go rs w =>
          have h1 : scan t n (rowsOf n ρ cs) rs = none :=
            scan_two hp ((advance_go ha).1 ▸ step_uses fun r hr => start_uses r (mem_lastCut hr))
          cases js with
          | nil => rfl
          | cons j js => dsimp only; rw [held, held]; unfold kept seen; rw [h1]; rfl

/-! ## On guards -/

/-- **The finder of this step, on the guards of a program.** Its vectors are refutations of the rule; it keeps the pairs' own; it has no reply that is
worse than M14's; and it uses no more. The first two hold for every fallback (`answer_ok`, `answer_pair`). -/
theorem finder_spec (b : Budget) (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) :
    let new := answer (finder b) n (rowsOf n ρ cs)
    let old := answer (elimSharp b) n (rowsOf n ρ cs)
    (∀ ls, new.vector = some ls → refutesN n ρ cs ls = true) ∧ (∀ ls, old = .pair ls → new = .pair ls) ∧
      (new = old ∨ (∃ ls w, new = .sum ls w) ∧ Reply.ended old = false) ∧
      Work.Le (finder b n (rowsOf n ρ cs)).used (elimSharp b n (rowsOf n ρ cs)).used := by
  have hr := early_reply (t := nonneg) (skip := 2) (b := b) (fun _ h => h) (width n ρ cs) (range_order n)
  refine ⟨fun ls h => answer_ok h, fun ls h => ?_, hr.imp id fun ⟨ls, w, h, h'⟩ => ⟨⟨ls, w, h⟩, h'⟩, early_used⟩
  rcases answer_or (elimSharp b) n (rowsOf n ρ cs) with h' | ⟨hp, hl⟩
  · exact (h' _).trans h
  · unfold answer at h; rw [hp] at h; dsimp only at h; rw [ite_eq_right hl] at h
    split at h
    · cases h
    · split at h <;> cases h

/-- It keeps the guarantee for sums of two guards. -/
theorem finder_two (b : Budget) : SupportTwo (thenSum (finder b)) := thenSum_two _

end Skip

end Cleap.Bridge.M24Early
