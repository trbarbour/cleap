import Cleap.Bridge.ValRule

/-!
# Cleap.Bridge.M14Find: sums of guards by pairs, then by an elimination with a budget (step M14)

doc/TASK-LEAN-AFTER-451.md, M14; trace: `doc/trace/M14.md`. An experiment that no rule of the library uses. The rule `freeN` checks a
sum of guards with multipliers, and the command's proposer looks at two guards at a time. Elimination finds sums of any number of
them, but `fmProposer` has no limit. Here is a proposer that

* asks for the pairs first and checks them, and starts the elimination only if none passes (`answer`);
* stops the elimination before it does more than a budget allows, and then says which limit it met (`Elim.stopped`);
* keeps each answer that the pairs give, exactly (`findRefutN_keep`, `findAtX_freeN_keep`), and with it the exactness for sums of two
  guards (`thenSum_two`).

There are two eliminations: `elimWithin` works as `fmProposer` does, and `elimSharp` makes one combination for the last unknown instead of
all, which finds a sum whenever the other steps leave one (`elimSharp_done`).

It is a `Proposer`, so the table's checker takes it as it is. The second way to use it is after a table that is left unanswered (`retry`):
then every answer of the old table is kept, whatever the rule. Nothing found here is trusted: each vector passes `refutesN`.
-/

open Cleap.Source (Ctx Ty Tm Env Val Rel)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.NegTable (RuleLib TableChecker Table RootSearch)

namespace Cleap.Bridge.M14Find

open Cleap.Bridge.AbsCases

/-! ## The check of `freeN` on rows

A proposer sees the rows of the guards and no term. What `refutesN` says depends on the rows alone, so the proposer can ask it. -/

/-- `combineN` on rows. -/
def combineRows (n : Nat) : List Row → List Int → Option (List Int × Int)
  | [], [] => some (List.replicate n 0, 0)
  | r :: rs, l :: ls =>
    match combineRows n rs ls with
    | none => none
    | some (A, K) =>
      if l = 0 then some (A, K)
      else if admits r.rel l then
        match r.const with
        | some k => some (List.zipWith (fun c a => l * c + a) r.coeffs A, l * k + K)
        | none => none
      else none
  | _, _ => none

/-- `refutesN` on rows. -/
def rowsOk (n : Nat) (rows : List Row) (ls : List Int) : Bool :=
  match combineRows n rows ls with
  | some (A, K) => A.all (fun a => decide (0 ≤ a)) && decide (0 < K)
  | none => false

theorem map_zero : ∀ n : Nat, (List.range n).map (fun _ => (0 : Int)) = List.replicate n 0
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, map_zero n, List.replicate_succ']; rfl

theorem zipWith_map_map {α : Type} (f g : α → Int) (l : Int) :
    ∀ xs : List α, List.zipWith (fun c a => l * c + a) (xs.map f) (xs.map g) = xs.map fun x => l * f x + g x
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (zipWith_map_map f g l xs)

theorem combineRows_eq {Γ : Ctx} (n : Nat) (ρ : Env Γ) : ∀ (cs : List (Atom (natCtx n Γ))) (ls : List Int),
    combineRows n (rowsOf n ρ cs) ls = (combineN n ρ cs ls).map fun p => ((List.range n).map p.1, p.2)
  | [], [] => by
    show some (List.replicate n (0 : Int), (0 : Int)) = some ((List.range n).map (fun _ => (0 : Int)), 0)
    rw [map_zero]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, l :: ls => by
    have ih := combineRows_eq n ρ cs ls
    unfold combineN
    show (match combineRows n (rowsOf n ρ cs) ls with
      | none => none
      | some (A, K) =>
        if l = 0 then some (A, K)
        else if admits c.rel l then
          match (splitN n ρ c.ts).rest.map (· + c.k) with
          | some k => some (List.zipWith (fun c a => l * c + a) ((List.range n).map (splitN n ρ c.ts).row) A, l * k + K)
          | none => none
        else none) = _
    rw [ih]
    cases combineN n ρ cs ls with
    | none => rfl
    | some p =>
      obtain ⟨A, K⟩ := p
      dsimp only [Option.map_some]
      by_cases hl : l = 0
      · rw [ite_eq_left hl, ite_eq_left hl]; rfl
      · rw [ite_eq_right hl, ite_eq_right hl]
        cases admits c.rel l with
        | false => rfl
        | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]
          cases (splitN n ρ c.ts).rest with
          | none => rfl
          | some r => exact congrArg (fun A => some (A, l * (r + c.k) + K)) (zipWith_map_map _ _ l _)

theorem allBelow_eq (p : Nat → Bool) : ∀ n : Nat, (List.range n).all p = allBelow p n := by
  intro n
  cases h : allBelow p n with
  | true => exact List.all_eq_true.mpr fun j hj => allBelow_spec h j (List.mem_range.mp hj)
  | false =>
    cases h' : (List.range n).all p with
    | false => rfl
    | true =>
      exact absurd (allBelow_intro fun j hj => List.all_eq_true.mp h' j (List.mem_range.mpr hj)) (by rw [h]; exact Bool.false_ne_true)

/-- **The check on rows is the check of the rule.** -/
theorem rowsOk_eq {Γ : Ctx} (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) :
    rowsOk n (rowsOf n ρ cs) = refutesN n ρ cs := by
  funext ls
  unfold rowsOk refutesN
  rw [combineRows_eq]
  cases combineN n ρ cs ls with
  | none => rfl
  | some p =>
    show (((List.range n).map p.1).all _ && _) = _
    rw [List.all_map, allBelow_eq]; rfl

/-! ## Elimination with a budget -/

/-- **What an elimination may use.** `rows`: the most rows it may have at one time, with those for `0 ≤ y`. `combos`: the most
combinations of two rows, over all its steps. `size`: the largest number in a row, multipliers included, by its absolute value. -/
structure Budget where
  rows : Nat
  combos : Nat
  size : Nat
  deriving DecidableEq, Repr

inductive Limit where
  | rows | combos | size
  deriving DecidableEq, Repr

/-- What an elimination has used. -/
structure Work where
  combos : Nat
  rows : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- **What an elimination says**: the multipliers of each contradiction, or the limit that it met, the unknown whose turn it was (`none`:
the guards themselves are over the limit), how much it needed there, and what it had used. -/
inductive Elim where
  | done (vectors : List (List Int)) (used : Work)
  | stopped (limit : Limit) (at_ : Option Nat) (need : Nat) (used : Work)
  deriving DecidableEq, Repr

def Elim.vectors : Elim → List (List Int)
  | .done vs _ => vs
  | .stopped .. => []

def Elim.used : Elim → Work
  | .done _ w => w
  | .stopped _ _ _ w => w

def listTop (xs : List Int) : Nat := xs.foldl (fun m x => max m x.natAbs) 0

/-- The largest number in a row. -/
def rowTop (r : FMRow) : Nat := max (max (listTop r.co) r.k.natAbs) (listTop r.mult)

def rowsTop (rs : List FMRow) : Nat := rs.foldl (fun m r => max m (rowTop r)) 0

/-- The rows that a guard gives: one, two for an equation, none where its constant is unknown. -/
def Row.count (r : Row) : Nat := match r.const, r.rel with
  | some _, .le => 1
  | some _, .eq => 2
  | none, _ => 0

/-- How many rows an elimination begins with, before any is made. -/
def startCount (n : Nat) (rows : List Row) : Nat := (rows.map Row.count).sum + n

/-- The rows of the guard at `i`. -/
def guardRows (rows : List Row) (i : Nat) : List FMRow :=
  match rows.getD i ⟨[], none, .le⟩ with
  | ⟨co, some k, .le⟩ => [⟨co, k, unit rows.length i 1⟩]
  | ⟨co, some k, .eq⟩ => [⟨co, k, unit rows.length i 1⟩, ⟨co.map (- ·), -k, unit rows.length i (-1)⟩]
  | _ => []

/-- The rows an elimination begins with, as in `fmProposer`: those of the guards, and `0 ≤ y` for each unknown. -/
def startRows (n : Nat) (rows : List Row) : List FMRow :=
  (List.range rows.length).flatMap (guardRows rows) ++
    (List.range n).map fun j => ⟨unit n j (-1), 0, List.replicate rows.length 0⟩

/-- The multipliers of the rows `k ≤ 0` with `0 < k`. -/
def contradictions (rs : List FMRow) : List (List Int) := (rs.filter fun r => 0 < r.k).map (·.mult)

/-- The rows in which the coefficient at depth `j` is as `p` says. -/
def countAt (j : Nat) (p : Int → Bool) (rs : List FMRow) : Nat := rs.countP fun r => p (r.co.getD j 0)

/-- How many rows a step would combine. -/
def combosAt (j : Nat) (rs : List FMRow) : Nat :=
  countAt j (fun c => decide (0 < c)) rs * countAt j (fun c => decide (c < 0)) rs

/-- What a step may leave out: from the unknowns that are left, the rows to go on with. -/
abbrev Cut : Type := List Nat → List FMRow → List FMRow

/-- **The steps, each counted before it is made.** A step that would pass the limit on combinations or on rows isn't taken. The sizes are
read when its rows are there, so for one step a number may be twice the square of the limit. -/
def steps (b : Budget) (cut : Cut) : List Nat → List FMRow → Work → Elim
  | [], rs, w => .done (contradictions rs) w
  | j :: js, rs, w =>
    let rs := cut (j :: js) rs
    let made := w.combos + combosAt j rs
    let next := countAt j (fun c => decide (c = 0)) rs + combosAt j rs
    if b.combos < made then .stopped .combos (some j) made w
    else if b.rows < next then .stopped .rows (some j) next w
    else
      let rs' := fmStep j rs
      let top := rowsTop rs'
      if b.size < top then .stopped .size (some j) top { w with combos := made }
      else steps b cut js rs' ⟨made, max w.rows next, max w.size top⟩

/-- An elimination: the rows of the guards, if they are within the budget, and its steps. -/
def elim (cut : Cut) (b : Budget) (n : Nat) (rows : List Row) : Elim :=
  let count := startCount n rows
  if b.rows < count then .stopped .rows none count ⟨0, 0, 0⟩
  else
    let rs := startRows n rows
    let top := rowsTop rs
    if b.size < top then .stopped .size none top ⟨0, count, 0⟩
    else steps b cut (List.range n) rs ⟨0, count, top⟩

/-- **Fourier–Motzkin elimination with a budget.** It has the order and the arithmetic of `fmProposer`, whose vectors it gives if it comes
to its end (`elimWithin_done`). Stopped, it gives none. -/
def elimWithin : Budget → Nat → List Row → Elim := elim fun _ rs => rs

/-- The row that bounds the unknown at depth `j` most: `k / |c|` is largest, for its coefficient `c` there. -/
def sharpest (j : Nat) : List FMRow → Option FMRow
  | [] => none
  | r :: rs => match sharpest j rs with
    | none => some r
    | some t => if t.k * (r.co.getD j 0).natAbs ≤ r.k * (t.co.getD j 0).natAbs then some r else some t

/-- The rows without the unknown, its sharpest upper bound, and its sharpest lower bound. -/
def sharp (j : Nat) (rs : List FMRow) : List FMRow :=
  (rs.filter fun r => r.co.getD j 0 = 0) ++
    ((sharpest j (rs.filter fun r => 0 < r.co.getD j 0)).toList ++ (sharpest j (rs.filter fun r => r.co.getD j 0 < 0)).toList)

/-- For the last unknown, only the sharpest bounds. -/
def lastCut : Cut
  | [j], rs => sharp j rs
  | _, rs => rs

/-- **The same with one combination for the last unknown.** Where the other steps are within the budget, its vectors are some of those of
`fmProposer`, and at least one if there is any (`elimSharp_done`). -/
def elimSharp : Budget → Nat → List Row → Elim := elim lastCut

theorem startRows_length (n : Nat) (rows : List Row) : (startRows n rows).length = startCount n rows := by
  unfold startRows startCount
  rw [List.length_append, List.length_map, List.length_range]
  congr 1
  rw [List.length_flatMap]
  have h : ∀ i, (guardRows rows i).length = Row.count (rows.getD i ⟨[], none, .le⟩) := by
    intro i
    unfold guardRows
    rcases rows.getD i ⟨[], none, .le⟩ with ⟨co, _ | k, _ | _⟩ <;> rfl
  rw [List.map_congr_left fun i _ => h i]
  clear h
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, List.map_cons, List.sum_cons]
    exact congrArg (_ + ·) ih

theorem sum_const {α : Type} (q : Nat) : ∀ xs : List α, (xs.map fun _ => q).sum = xs.length * q
  | [] => (Nat.zero_mul _).symm
  | _ :: xs => by rw [List.map_cons, List.sum_cons, sum_const q xs, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- A step leaves as many rows as were counted. -/
theorem fmStep_length (j : Nat) (rs : List FMRow) :
    (fmStep j rs).length = countAt j (fun c => decide (c = 0)) rs + combosAt j rs := by
  unfold fmStep combosAt countAt
  dsimp only
  rw [List.length_append, ← List.countP_eq_length_filter]
  congr 1
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [← List.countP_eq_length_filter, sum_const, ← List.countP_eq_length_filter]

/-- Within the budget. -/
def Work.Within (w : Work) (b : Budget) : Prop := w.combos ≤ b.combos ∧ w.rows ≤ b.rows ∧ w.size ≤ b.size

theorem steps_within {b : Budget} {cut : Cut} : ∀ {js : List Nat} {rs : List FMRow} {w : Work}, w.Within b → (steps b cut js rs w).used.Within b
  | [], _, _, h => h
  | j :: js, rs, w, h => by
    unfold steps
    dsimp only
    split
    · exact h
    · rename_i h1
      split
      · exact h
      · rename_i h2
        split
        · exact ⟨Nat.le_of_not_lt h1, h.2⟩
        · rename_i h3
          exact steps_within ⟨Nat.le_of_not_lt h1, Nat.max_le.mpr ⟨h.2.1, Nat.le_of_not_lt h2⟩,
            Nat.max_le.mpr ⟨h.2.2, Nat.le_of_not_lt h3⟩⟩

/-- **What an elimination uses is within its budget**, whether it ends or stops. -/
theorem elim_used (cut : Cut) (b : Budget) (n : Nat) (rows : List Row) : (elim cut b n rows).used.Within b := by
  unfold elim
  dsimp only
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · rename_i h1
    split
    · exact ⟨Nat.zero_le _, Nat.le_of_not_lt h1, Nat.zero_le _⟩
    · rename_i h2
      exact steps_within ⟨Nat.zero_le _, Nat.le_of_not_lt h1, Nat.le_of_not_lt h2⟩

/-- The rows after the unknowns `js`. -/
def after (js : List Nat) (rs : List FMRow) : List FMRow := js.foldl (fun rs j => fmStep j rs) rs

theorem steps_done {b : Budget} : ∀ {js : List Nat} {rs : List FMRow} {w w' : Work} {vs : List (List Int)},
    steps b (fun _ rs => rs) js rs w = .done vs w' →
      vs = contradictions (after js rs) ∧
      ∀ k, 0 < k → k ≤ js.length → (after (js.take k) rs).length ≤ b.rows ∧ rowsTop (after (js.take k) rs) ≤ b.size
  | [], _, _, _, _, h => by
    cases h
    exact ⟨rfl, fun k hk hl => absurd hk (Nat.not_lt_of_le hl)⟩
  | j :: js, rs, w, w', vs, h => by
    unfold steps at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · rename_i h3
          have ih := steps_done h
          refine ⟨ih.1, fun k hk hl => ?_⟩
          match k, hk with
          | 1, _ => exact ⟨(fmStep_length j rs).symm ▸ Nat.le_of_not_lt h2, Nat.le_of_not_lt h3⟩
          | k + 2, _ => exact ih.2 (k + 1) (Nat.succ_pos _) (Nat.le_of_succ_le_succ hl)

theorem fmProposer_eq (n : Nat) (rows : List Row) :
    fmProposer n rows = contradictions (after (List.range n) (startRows n rows)) := by
  unfold fmProposer contradictions after startRows
  dsimp only
  refine congrArg (fun f => (((List.range n).foldl (fun rs j => fmStep j rs) ((List.range rows.length).flatMap f ++
    (List.range n).map fun j => ⟨unit n j (-1), 0, List.replicate rows.length 0⟩)).filter fun r => 0 < r.k).map (·.mult))
    (funext fun i => ?_)
  unfold guardRows
  rcases rows.getD i ⟨[], none, .le⟩ with ⟨co, _ | k, _ | _⟩ <;> rfl

/-- **An elimination that ends gives exactly the vectors of `fmProposer`**, and no list of rows on the way was over the budget. -/
theorem elimWithin_done {b : Budget} {n : Nat} {rows : List Row} {vs : List (List Int)} {w : Work}
    (h : elimWithin b n rows = .done vs w) :
    vs = fmProposer n rows ∧ ∀ k, k ≤ n →
      (after ((List.range n).take k) (startRows n rows)).length ≤ b.rows ∧
      rowsTop (after ((List.range n).take k) (startRows n rows)) ≤ b.size := by
  unfold elimWithin elim at h
  dsimp only at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      have hs := steps_done h
      refine ⟨hs.1.trans (fmProposer_eq n rows).symm, fun k hk => ?_⟩
      match k with
      | 0 => exact ⟨(startRows_length n rows).symm ▸ Nat.le_of_not_lt h1, Nat.le_of_not_lt h2⟩
      | k + 1 => exact hs.2 (k + 1) (Nat.succ_pos _) (by rw [List.length_range]; exact hk)

/-! ## The last unknown by its sharpest bounds -/

theorem sharpest_none {j : Nat} : ∀ {rs : List FMRow}, sharpest j rs = none → rs = []
  | [], _ => rfl
  | r :: rs, h => by
    unfold sharpest at h
    split at h
    · cases h
    · split at h <;> cases h

theorem le_ratio_trans {x a y b z c : Int} (hb : 0 < b) (h₁ : 0 ≤ a) (h₂ : 0 ≤ c) (hxy : x * b ≤ y * a) (hyz : y * c ≤ z * b) :
    x * c ≤ z * a := by
  apply Int.le_of_mul_le_mul_right _ hb
  have h3 := Int.mul_le_mul_of_nonneg_right hxy h₂
  have h4 := Int.mul_le_mul_of_nonneg_right hyz h₁
  rw [Int.mul_right_comm x c b, Int.mul_right_comm z a b]
  rw [Int.mul_right_comm y a c] at h3
  exact Int.le_trans h3 h4

theorem natAbs_pos' {c : Int} (h : c ≠ 0) : (0 : Int) < c.natAbs := Int.natCast_pos.mpr (Int.natAbs_pos.mpr h)

/-- The sharpest row is one of them, and no other bounds more. -/
theorem sharpest_some {j : Nat} : ∀ {rs : List FMRow} {t : FMRow}, (∀ r ∈ rs, r.co.getD j 0 ≠ 0) → sharpest j rs = some t →
    t ∈ rs ∧ ∀ r ∈ rs, r.k * (t.co.getD j 0).natAbs ≤ t.k * (r.co.getD j 0).natAbs
  | [], _, _, h => by cases h
  | r :: rs, t, h0, h => by
    have h0' : ∀ r ∈ rs, r.co.getD j 0 ≠ 0 := fun r hr => h0 r (.tail _ hr)
    unfold sharpest at h
    split at h
    · rename_i hn
      cases h
      rw [sharpest_none hn]
      refine ⟨.head _, fun x hx => ?_⟩
      cases hx with
      | head => exact Int.le_refl _
      | tail _ hx => cases hx
    · rename_i u hu
      have ih := sharpest_some h0' hu
      split at h
      · rename_i hle
        cases h
        refine ⟨.head _, fun x hx => ?_⟩
        cases hx with
        | head => exact Int.le_refl _
        | tail _ hx =>
          exact le_ratio_trans (natAbs_pos' (h0' u ih.1)) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (ih.2 x hx) hle
      · rename_i hle
        cases h
        refine ⟨.tail _ ih.1, fun x hx => ?_⟩
        cases hx with
        | head => exact Int.le_of_lt (Int.not_le.mp hle)
        | tail _ hx => exact ih.2 x hx

theorem mem_fmStep {j : Nat} {rs : List FMRow} {r : FMRow} : r ∈ fmStep j rs ↔
    (r ∈ rs ∧ r.co.getD j 0 = 0) ∨ ∃ p ∈ rs, 0 < p.co.getD j 0 ∧ ∃ q ∈ rs, q.co.getD j 0 < 0 ∧
      r = ⟨lin2 (q.co.getD j 0).natAbs p.co (p.co.getD j 0) q.co, (q.co.getD j 0).natAbs * p.k + p.co.getD j 0 * q.k,
        lin2 (q.co.getD j 0).natAbs p.mult (p.co.getD j 0) q.mult⟩ := by
  unfold fmStep
  dsimp only
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_flatMap, List.mem_map, and_assoc]
  constructor
  · rintro (h | ⟨p, hp, hp0, q, hq, hq0, rfl⟩)
    · exact .inl h
    · exact .inr ⟨p, hp, hp0, q, hq, hq0, rfl⟩
  · rintro (h | ⟨p, hp, hp0, q, hq, hq0, rfl⟩)
    · exact .inl h
    · exact .inr ⟨p, hp, hp0, q, hq, hq0, rfl⟩

theorem mem_sharp {j : Nat} {rs : List FMRow} {r : FMRow} (h : r ∈ sharp j rs) : r ∈ rs := by
  unfold sharp at h
  rcases List.mem_append.mp h with h | h
  · exact (List.mem_filter.mp h).1
  · rcases List.mem_append.mp h with h | h
    · have h := Option.mem_toList.mp h
      exact (List.mem_filter.mp (sharpest_some (fun r hr => Int.ne_of_gt (of_decide_eq_true (List.mem_filter.mp hr).2)) h).1).1
    · have h := Option.mem_toList.mp h
      exact (List.mem_filter.mp (sharpest_some (fun r hr => Int.ne_of_lt (of_decide_eq_true (List.mem_filter.mp hr).2)) h).1).1

theorem mem_contradictions {rs : List FMRow} {ls : List Int} : ls ∈ contradictions rs ↔ ∃ r ∈ rs, 0 < r.k ∧ r.mult = ls := by
  unfold contradictions
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

/-- What two contradicting bounds say, the two sharpest say too. -/
theorem sharp_pos {a a' b b' k k' l l' : Int} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (hk : k * a' ≤ k' * a)
    (hl : l * b' ≤ l' * b) (h : 0 < b * k + a * l) : 0 < b' * k' + a' * l' := by
  apply Int.lt_of_mul_lt_mul_left (a := a * b) _ (Int.le_of_lt (Int.mul_pos ha hb))
  rw [Int.mul_zero]
  have h1 := Int.mul_le_mul_of_nonneg_left hk (Int.le_of_lt (Int.mul_pos hb hb'))
  have h2 := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt (Int.mul_pos ha ha'))
  have h3 : 0 < (a' * b') * (b * k + a * l) := Int.mul_pos (Int.mul_pos ha' hb') h
  have e1 : (a' * b') * (b * k + a * l) = b * b' * (k * a') + a * a' * (l * b') := by
    rw [Int.mul_add]; congr 1 <;> simp only [Int.mul_comm, Int.mul_left_comm]
  have e2 : a * b * (b' * k' + a' * l') = b * b' * (k' * a) + a * a' * (l' * b) := by
    rw [Int.mul_add]; congr 1 <;> simp only [Int.mul_comm, Int.mul_left_comm]
  rw [e2]; rw [e1] at h3
  exact Int.lt_of_lt_of_le h3 (Int.add_le_add h1 h2)

theorem nil_of_not_mem {α : Type} {xs : List α} (h : ∀ x, ¬ x ∈ xs) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x _ => exact absurd (.head _) (h x)

/-- **The sharpest bounds lose no contradiction**: if a step with all rows has one, a step with those has one. -/
theorem sharp_complete {j : Nat} {rs : List FMRow} (h : contradictions (fmStep j (sharp j rs)) = []) :
    contradictions (fmStep j rs) = [] := by
  refine nil_of_not_mem fun ls hls => ?_
  obtain ⟨r, hr, hk, _⟩ := mem_contradictions.mp hls
  have hno : ∀ ls, ¬ ls ∈ contradictions (fmStep j (sharp j rs)) := fun ls hm => by rw [h] at hm; cases hm
  rcases mem_fmStep.mp hr with ⟨hm, h0⟩ | ⟨p, hp, hp0, q, hq, hq0, rfl⟩
  · exact hno r.mult (mem_contradictions.mpr ⟨r, mem_fmStep.mpr (.inl
      ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hm, decide_eq_true h0⟩), h0⟩), hk, rfl⟩)
  · have hpm : p ∈ rs.filter fun r => 0 < r.co.getD j 0 := List.mem_filter.mpr ⟨hp, decide_eq_true hp0⟩
    have hqm : q ∈ rs.filter fun r => r.co.getD j 0 < 0 := List.mem_filter.mpr ⟨hq, decide_eq_true hq0⟩
    cases hP : sharpest j (rs.filter fun r => 0 < r.co.getD j 0) with
    | none => rw [sharpest_none hP] at hpm; cases hpm
    | some p' =>
      cases hQ : sharpest j (rs.filter fun r => r.co.getD j 0 < 0) with
      | none => rw [sharpest_none hQ] at hqm; cases hqm
      | some q' =>
        have sp := sharpest_some (fun r hr => Int.ne_of_gt (of_decide_eq_true (List.mem_filter.mp hr).2)) hP
        have sq := sharpest_some (fun r hr => Int.ne_of_lt (of_decide_eq_true (List.mem_filter.mp hr).2)) hQ
        have hp0' : 0 < p'.co.getD j 0 := of_decide_eq_true (List.mem_filter.mp sp.1).2
        have hq0' : q'.co.getD j 0 < 0 := of_decide_eq_true (List.mem_filter.mp sq.1).2
        have h1 := sp.2 p hpm
        rw [Int.natAbs_of_nonneg (Int.le_of_lt hp0), Int.natAbs_of_nonneg (Int.le_of_lt hp0')] at h1
        refine hno _ (mem_contradictions.mpr ⟨_, mem_fmStep.mpr (.inr ⟨p', ?_, hp0', q', ?_, hq0', rfl⟩), ?_, rfl⟩)
        · exact List.mem_append_right _ (List.mem_append_left _ (Option.mem_toList.mpr hP))
        · exact List.mem_append_right _ (List.mem_append_right _ (Option.mem_toList.mpr hQ))
        · exact sharp_pos hp0 (natAbs_pos' (Int.ne_of_lt hq0)) hp0' (natAbs_pos' (Int.ne_of_lt hq0')) h1 (sq.2 q hqm) hk

theorem steps_sharp {b : Budget} : ∀ {js : List Nat} {rs : List FMRow} {w w' : Work} {vs : List (List Int)},
    steps b lastCut js rs w = .done vs w' →
      (∀ ls ∈ vs, ls ∈ contradictions (after js rs)) ∧ (vs = [] → contradictions (after js rs) = [])
  | [], _, _, _, _, h => by cases h; exact ⟨fun _ h => h, fun h => h⟩
  | [j], rs, w, w', vs, h => by
    unfold steps at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          refine ⟨fun ls hls => ?_, sharp_complete⟩
          obtain ⟨r, hr, hk, hm⟩ := mem_contradictions.mp hls
          refine mem_contradictions.mpr ⟨r, mem_fmStep.mpr ?_, hk, hm⟩
          rcases mem_fmStep.mp hr with ⟨hr, h0⟩ | ⟨p, hp, hp0, q, hq, hq0, e⟩
          · exact .inl ⟨mem_sharp hr, h0⟩
          · exact .inr ⟨p, mem_sharp hp, hp0, q, mem_sharp hq, hq0, e⟩
  | j :: j' :: js, rs, w, w', vs, h => by
    unfold steps at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact steps_sharp (js := j' :: js) (rs := fmStep j rs) h

/-- **With one combination for the last unknown**, an elimination that ends gives only vectors of `fmProposer`, and none only where
`fmProposer` has none. -/
theorem elimSharp_done {b : Budget} {n : Nat} {rows : List Row} {vs : List (List Int)} {w : Work}
    (h : elimSharp b n rows = .done vs w) :
    (∀ ls ∈ vs, ls ∈ fmProposer n rows) ∧ (vs = [] → fmProposer n rows = []) := by
  unfold elimSharp elim at h
  dsimp only at h
  rw [fmProposer_eq]
  split at h
  · cases h
  · split at h
    · cases h
    · exact steps_sharp h

/-! ## Pairs first -/

/-- What is asked where no pair passes. -/
abbrev Fallback : Type := Nat → List Row → Elim

/-- No fallback. -/
def noFallback : Fallback := fun _ _ => .stopped .combos none 0 ⟨0, 0, 0⟩

/-- **What the finder says.** Only the first two carry an answer. -/
inductive Reply where
  /-- One guard, or two, by the library's own search. -/
  | pair (ls : List Int)
  /-- A sum that the fallback proposed and the check accepts. -/
  | sum (ls : List Int) (used : Work)
  /-- No pair passes, and there are at most two guards, so no sum does (`answer_twoRows`). The fallback isn't asked. -/
  | twoRows
  /-- The fallback ended, and none of its `tried` vectors passes. -/
  | noSum (tried : Nat) (used : Work)
  /-- The fallback met a limit. This says nothing about the guards. -/
  | stopped (limit : Limit) (at_ : Option Nat) (need : Nat) (used : Work)
  deriving DecidableEq, Repr

def Reply.vector : Reply → Option (List Int)
  | .pair ls | .sum ls _ => some ls
  | _ => none

/-- Whether the fallback was asked. -/
def Reply.entered : Reply → Bool
  | .pair _ | .twoRows => false
  | _ => true

/-- **The finder**: the pairs, checked; and only where none passes and there are three guards or more, the fallback, checked too. -/
def answer (Q : Fallback) (n : Nat) (rows : List Row) : Reply :=
  match firstOk (rowsOk n rows) (pairProposer n rows) with
  | some ls => .pair ls
  | none =>
    if rows.length ≤ 2 then .twoRows else
    match Q n rows with
    | .stopped l a k w => .stopped l a k w
    | .done vs w => match firstOk (rowsOk n rows) vs with
      | some ls => .sum ls w
      | none => .noSum vs.length w

/-- **The finder as a proposer**, for the checkers of the library. -/
def thenSum (Q : Fallback) : Proposer := fun n rows => (answer Q n rows).vector.toList

/-- Pairs, then the elimination of the library within `b`. -/
def pairsThen (b : Budget) : Proposer := thenSum (elimWithin b)

/-- Pairs, then the elimination with one combination for the last unknown. -/
def pairsThenSharp (b : Budget) : Proposer := thenSum (elimSharp b)

section Find

variable {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {Q : Fallback}

/-- **Every vector of a reply passes the check of the rule**, whatever the fallback proposes. -/
theorem answer_ok {ls : List Int} (h : (answer Q n (rowsOf n ρ cs)).vector = some ls) : refutesN n ρ cs ls = true := by
  unfold answer at h
  rw [rowsOk_eq] at h
  split at h
  · rename_i hp; cases h; exact firstOk_spec hp
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hq; cases h; exact firstOk_spec hq
        · cases h

/-- The rule's search with the finder gives the finder's vector. -/
theorem findRefutN_answer : findRefutN (thenSum Q) n ρ cs = (answer Q n (rowsOf n ρ cs)).vector := by
  unfold findRefutN thenSum
  cases h : (answer Q n (rowsOf n ρ cs)).vector with
  | none => rfl
  | some ls => show (if _ then _ else _) = _; rw [ite_eq_left (answer_ok h)]

theorem answer_pair {ls : List Int} (h : findRefutN pairProposer n ρ cs = some ls) : answer Q n (rowsOf n ρ cs) = .pair ls := by
  unfold answer
  rw [rowsOk_eq]
  unfold findRefutN at h
  rw [h]

/-- **An old success is kept exactly**: where the pairs have a vector, the finder gives that one. -/
theorem findRefutN_keep {ls : List Int} (h : findRefutN pairProposer n ρ cs = some ls) :
    findRefutN (thenSum Q) n ρ cs = some ls := by
  rw [findRefutN_answer, answer_pair h]; rfl

/-- **Sums of two guards**: the finder has one wherever there is one, for any number of unknowns. -/
theorem thenSum_two (Q : Fallback) : SupportTwo (thenSum Q) := fun _ n ρ cs _ h hs => by
  obtain ⟨ls, hl⟩ := Option.isSome_iff_exists.mp (findRefutN_support2 h hs)
  rw [findRefutN_keep hl]; rfl

/-- With at most two guards, no pair means no sum at all. -/
theorem no_sum_of_two (hl : cs.length ≤ 2) (h : findRefutN pairProposer n ρ cs = none) (ls : List Int) :
    refutesN n ρ cs ls = false := by
  cases hr : refutesN n ρ cs ls with
  | false => rfl
  | true =>
    have hs := findRefutN_support2 hr (Nat.le_trans List.countP_le_length (refutesN_length hr ▸ hl))
    rw [h] at hs; cases hs

/-- **`twoRows` is a certain answer**: no multipliers refute the guards. -/
theorem answer_twoRows (h : answer Q n (rowsOf n ρ cs) = .twoRows) (ls : List Int) : refutesN n ρ cs ls = false := by
  unfold answer at h
  rw [rowsOk_eq] at h
  split at h
  · cases h
  · rename_i hp
    split at h
    · rename_i hl
      exact no_sum_of_two (by rw [rowsOf, List.length_map] at hl; exact hl) hp ls
    · split at h
      · cases h
      · split at h <;> cases h

theorem firstOk_append {p : List Int → Bool} : ∀ xs ys : List (List Int),
    firstOk p (xs ++ ys) = match firstOk p xs with | some l => some l | none => firstOk p ys
  | [], _ => rfl
  | x :: xs, ys => by
    show (if p x then some x else firstOk p (xs ++ ys)) = match (if p x then some x else firstOk p xs) with
      | some l => some l | none => firstOk p ys
    cases p x with
    | true => rfl
    | false => exact firstOk_append xs ys

theorem firstOk_none {p : List Int → Bool} (h : ∀ l, p l = false) : ∀ xs : List (List Int), firstOk p xs = none
  | [] => rfl
  | x :: xs => by unfold firstOk; rw [h x]; exact firstOk_none h xs

/-- **The finder and the two lists one after the other** (`Proposer.orElse`) give the same vector. Only the work differs: there both lists
are made at every call. -/
theorem findRefutN_append :
    findRefutN (thenSum Q) n ρ cs = findRefutN (pairProposer.orElse fun n rows => (Q n rows).vectors) n ρ cs := by
  rw [findRefutN_answer]
  unfold findRefutN Proposer.orElse
  rw [firstOk_append]
  unfold answer
  rw [rowsOk_eq]
  cases hp : firstOk (refutesN n ρ cs) (pairProposer n (rowsOf n ρ cs)) with
  | some ls => rfl
  | none =>
    dsimp only
    by_cases hl : (rowsOf n ρ cs).length ≤ 2
    · rw [ite_eq_left hl, firstOk_none (no_sum_of_two (by rw [rowsOf, List.length_map] at hl; exact hl) hp)]; rfl
    · rw [ite_eq_right hl]
      cases Q n (rowsOf n ρ cs) with
      | stopped => rfl
      | done vs w =>
        dsimp only [Elim.vectors]
        cases firstOk (refutesN n ρ cs) vs <;> rfl

/-- **Within the budget nothing is lost**: where the elimination ends, the finder is as good as pairs and then `fmProposer`. -/
theorem pairsThen_full {b : Budget} {vs : List (List Int)} {w : Work} (h : elimWithin b n (rowsOf n ρ cs) = .done vs w) :
    findRefutN (pairsThen b) n ρ cs = findRefutN (pairProposer.orElse fmProposer) n ρ cs := by
  unfold pairsThen
  rw [findRefutN_append]
  unfold findRefutN Proposer.orElse
  dsimp only
  rw [h]
  exact congrArg (fun vs => firstOk _ (_ ++ vs)) (elimWithin_done h).1

end Find

/-! ## In the rule `freeN` -/

theorem leadAtoms_short {Γ : Ctx} {a : Ty} {n : Nat} {e : Tm Γ a} {body : Tm (natCtx n Γ) a} (h : peel n e = some body)
    (hn : n < chainLen e) : leadAtoms body = [] := by
  have hl := chainLen_lets n body
  rw [← peel_spec h] at hl
  have hb : chainLen body ≠ 0 := by omega
  cases body with
  | guard g e => exact absurd rfl hb
  | _ => rfl

theorem findRefutN_nil {Γ : Ctx} {P : Proposer} {n : Nat} {ρ : Env Γ} : findRefutN P n ρ [] = none :=
  firstOk_none (fun ls => by cases ls with | nil => exact refutesN_zeros [] | cons => rfl) _

/-- The candidates for `freeN` come from the whole chain of unknowns. -/
def freeCand {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  match peel (chainLen e) e with
  | some body => (findRefutN P (chainLen e) ρ (leadAtoms body)).map (.freeN (chainLen e))
  | none => none

theorem candsAt_freeN {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) (e : Tm Γ a) :
    candsAt P .freeN ρ e = (freeCand P ρ e).toList := by
  show (List.range (chainLen e + 1)).reverse.filterMap (fun n => match peel n e with
    | some body => (findRefutN P n ρ (leadAtoms body)).map (CertX.freeN n)
    | none => none) = _
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  have hr : (List.range (chainLen e)).reverse.filterMap (fun n => match peel n e with
      | some body => (findRefutN P n ρ (leadAtoms body)).map (CertX.freeN n)
      | none => none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro n hn
    have hn := List.mem_range.mp (List.mem_reverse.mp hn)
    split
    · rename_i body hb
      rw [leadAtoms_short hb hn, findRefutN_nil]; rfl
    · rfl
  rw [hr]
  unfold freeCand
  cases peel (chainLen e) e with
  | none => rfl
  | some body => cases findRefutN P (chainLen e) ρ (leadAtoms body) <;> rfl

/-- **The rule keeps its certificates**: where `freeN` answers with the command's proposer, it gives the same certificate with the
finder, supplied certificates first in both. -/
theorem findAtX_freeN_keep {Γ : Ctx} {a : Ty} {Q : Fallback} {hints : List CertX} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : findAtX pairProposer hints .freeN ρ e = some c) : findAtX (thenSum Q) hints .freeN ρ e = some c := by
  unfold findAtX at h ⊢
  rw [candsAt_freeN, List.find?_append] at h ⊢
  cases hh : hints.find? (fun c => c.root == .freeN && checkX c ρ e) with
  | some c' => rw [hh] at h; exact h
  | none =>
    rw [hh] at h
    have hf : ∀ c', freeCand pairProposer ρ e = some c' → freeCand (thenSum Q) ρ e = some c' := by
      intro c' hc
      unfold freeCand at hc ⊢
      split at hc
      · rename_i body hb
        obtain ⟨ls, hl, rfl⟩ := Option.map_eq_some_iff.mp hc
        rw [findRefutN_keep hl]; rfl
      · cases hc
    cases hc : freeCand pairProposer ρ e with
    | none => rw [hc] at h; cases h
    | some c' => rw [hc] at h; rw [hf c' hc]; exact h

/-! ## In a table: inside the rule, or after the table

Inside the rule, a table's later rule can lose its turn, and a tree whose parts use `freeN` can change. After the table, nothing can. -/

/-- **The finder inside the rule `freeN`**, for the table's checker. -/
def inserted (Q : Fallback) (hints : List CertX := []) : TableChecker Cleap.Bridge.ValRule.libXV :=
  { TableChecker.ofRootSearch (Cleap.Bridge.ValRule.rsXV (thenSum Q) hints (some ⟨thenSum_two Q⟩)) with name := "pairs, then sums" }

/-- A search that finds nothing and claims nothing. -/
def nothing (L : RuleLib) : RootSearch L where
  name := "nothing"
  find _ _ _ _ := none
  find_sound h := nomatch h
  findExact _ _ _ _ := false
  find_exact h := nomatch h
  abs _ _ _ := none
  abs_sound h := nomatch h
  absExact _ _ _ := false
  abs_exact h := nomatch h

/-- The rules that a proposer can change: the absence rules. A value rule that found nothing would find nothing again. -/
def sumsOnly (Q : Fallback) (hints : List CertX := []) : TableChecker Cleap.Bridge.ValRule.libXV :=
  .ofRootSearch ((rsX (thenSum Q) hints (some ⟨thenSum_two Q⟩)).sum (nothing Cleap.Bridge.ValRule.libVal))

/-- **A second checker, asked only where the first gives no answer and doesn't know that there is none.** What the first knows is what the
two know. -/
def retry {L : RuleLib} (ck ck' : TableChecker L) : TableChecker L where
  check tbl ρ e v := match ck.check tbl ρ e v with
    | some c => some c
    | none => if ck.exactAt tbl ρ e v then none else ck'.check tbl ρ e v
  sound h := by
    split at h
    · rename_i hc; cases h; exact ck.sound hc
    · split at h
      · cases h
      · exact ck'.sound h
  exactAt := ck.exactAt
  exact_spec hx h := by
    split at h
    · cases h
    · rename_i hc; exact ck.exact_spec hx hc
  listAll tbl ρ e v := match ck.check tbl ρ e v with
    | some _ => ck.listAll tbl ρ e v
    | none => if ck.exactAt tbl ρ e v then [] else ck'.listAll tbl ρ e v
  list_sound h := by
    split at h
    · exact ck.list_sound h
    · split at h
      · cases h
      · exact ck'.list_sound h
  listExact tbl ρ e v := (ck.check tbl ρ e v).isSome && ck.listExact tbl ρ e v
  list_exact {_ _ tbl ρ e v} hx {r} := by
    have hx := Bool.and_eq_true_iff.mp hx
    split
    · exact ck.list_exact hx.2
    · rename_i hc; rw [hc] at hx; exact nomatch hx.1
  coherent {_ _ tbl ρ e v} h := by
    split at h
    · cases h
    · split at h
      · rename_i hx; rw [ite_eq_left hx]
      · rename_i hx; rw [ite_eq_right hx]; exact ck'.coherent h
  absent tbl ρ e := match ck.absent tbl ρ e with
    | some c => some c
    | none => if ck.absentExact tbl ρ e then none else ck'.absent tbl ρ e
  absent_sound h := by
    split at h
    · rename_i hc; cases h; exact ck.absent_sound hc
    · split at h
      · cases h
      · exact ck'.absent_sound h
  absentExact := ck.absentExact
  absent_exact hx h := by
    split at h
    · cases h
    · rename_i hc; exact ck.absent_exact hx hc
  name := ck.name ++ ", then sums"
  gaps := ck.gaps
  gaps_spec := ck.gaps_spec
  absGaps := ck.absGaps
  absGaps_spec := ck.absGaps_spec

section Retry

variable {L : RuleLib} {ck ck' : TableChecker L} {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {c : L.Cert}

/-- **Every answer about a value is kept**, with its certificate. -/
theorem retry_check {v : Val a} (h : ck.check tbl ρ e v = some c) : (retry ck ck').check tbl ρ e v = some c := by
  show (match ck.check tbl ρ e v with | some c => some c | none => _) = _
  rw [h]

/-- **Every "no result" is kept**, with its certificate. -/
theorem retry_absent (h : ck.absent tbl ρ e = some c) : (retry ck ck').absent tbl ρ e = some c := by
  show (match ck.absent tbl ρ e with | some c => some c | none => _) = _
  rw [h]

end Retry

/-- **The finder after the command's checker.** -/
def afterTable (Q : Fallback) : TableChecker Cleap.Bridge.ValRule.libXV := retry Cleap.Bridge.ValRule.libXVChecker (sumsOnly Q)

/-! ## The diagnosis -/

/-- What the finder says about the guards after a term's private numbers. A table's reply has no place for it. -/
def diagnose {Γ : Ctx} {a : Ty} (Q : Fallback) (ρ : Env Γ) (e : Tm Γ a) : Option Reply :=
  (peel (chainLen e) e).map fun body => answer Q (chainLen e) (rowsOf (chainLen e) ρ (leadAtoms body))

def Limit.text : Limit → String
  | .rows => "rows at one time" | .combos => "combinations" | .size => "for the largest number"

/-- A reply in words. -/
def Reply.text : Reply → String
  | .pair ls => s!"refuted by the multipliers {ls}, from the search in pairs"
  | .sum ls w => s!"refuted by the multipliers {ls}, from an elimination with {w.combos} combinations"
  | .twoRows => "no sum of these guards refutes them, and no elimination was started: there are at most two"
  | .noSum k w => s!"undecided: an elimination with {w.combos} combinations gave {k} vectors, and the check accepts none"
  | .stopped l a k w =>
    let place := match a with | none => "before the first step" | some j => s!"at the unknown of depth {j}, after {w.combos} combinations"
    s!"undecided: no pair, and the elimination stopped {place}, since it needs {k} {l.text}"

end Cleap.Bridge.M14Find
