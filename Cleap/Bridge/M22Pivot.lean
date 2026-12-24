import Cleap.Bridge.M14Find

/-!
# Cleap.Bridge.M22Pivot: which unknown an elimination removes first (step M22)

doc/TASK-LEAN-PARALLEL-478.md, M22; trace: `doc/trace/M22.md`. An experiment that no rule of the library uses. The elimination of step M14
(`elimSharp`) removes the unknowns by their depth, and stops where a step would be too large. Here the unknown is chosen at each step
(`Pivot`): `fewest` takes the one whose step leaves the fewest rows, `given` keeps the old order.

* Every run is a run of M14's `steps` in some order of the same unknowns (`stepsBy_eq`, `orderBy_perm`). So M14's accounting holds as it is
  (`elimBy_used`), and the old order gives M14's elimination itself (`elimBy_given`).
* Only the unknowns change places. The multipliers belong to the guards in their own order, and every row on the way is that sum of the guards
  (`Faithful`, `after_faithful`).
* The finder of step M14 takes the new elimination as its fallback: pairs come first, and each vector passes the rule's check (`answer_ok`,
  `findRefutN_keep`, both for every fallback).
* `orRetry` asks a second elimination only where the first one stops, so every reply that the first one completes is kept (`orRetry_keep`).
-/

open Cleap.Bridge.AbsCases
open Cleap.Bridge.M14Find

namespace Cleap.Bridge.M22Pivot

/-! ## The choice -/

/-- **Which unknown is next**, from the rows and the unknowns that are left, of which there is at least one. -/
abbrev Pivot : Type := List FMRow → Nat → List Nat → Nat

/-- A choice among the unknowns that are left. -/
def Picks (p : Pivot) : Prop := ∀ rs j js, p rs j js ∈ j :: js

/-- The rows after a step on the unknown `j`: those without it, and one for each pair that is combined. The rows `0 ≤ y` count as the others. -/
def nextRows (rs : List FMRow) (j : Nat) : Nat := countAt j (fun c => decide (c = 0)) rs + combosAt j rs

/-- The first with the least count, where `i` with the count `s` is the best so far. Each other unknown is counted once. -/
def least (rs : List FMRow) (i s : Nat) : List Nat → Nat
  | [] => i
  | j :: js =>
    let t := nextRows rs j
    if t < s then least rs j t js else least rs i s js

/-- **The unknown whose step leaves the fewest rows**, the first of them in the old order if there are several. The last unknown isn't
counted. -/
def fewest : Pivot := fun rs j js => match js with
  | [] => j
  | j' :: js => least rs j (nextRows rs j) (j' :: js)

/-- The old order. -/
def given : Pivot := fun _ j _ => j

theorem none_in {P : Nat → Prop} : ∀ x ∈ ([] : List Nat), P x := fun _ h => absurd h List.not_mem_nil

theorem least_spec (rs : List FMRow) : ∀ (js : List Nat) (i : Nat), ∃ pre post, i :: js = pre ++ least rs i (nextRows rs i) js :: post ∧
    (∀ x ∈ pre, nextRows rs (least rs i (nextRows rs i) js) < nextRows rs x) ∧
    ∀ x ∈ post, nextRows rs (least rs i (nextRows rs i) js) ≤ nextRows rs x
  | [], i => ⟨[], [], rfl, none_in, none_in⟩
  | j :: js, i => by
    unfold least
    dsimp only
    split
    · rename_i hlt
      obtain ⟨pre, post, he, h1, h2⟩ := least_spec rs js j
      refine ⟨i :: pre, post, congrArg (i :: ·) he, fun x hx => ?_, h2⟩
      cases hx with
      | tail _ hx => exact h1 x hx
      | head =>
        have hj : j ∈ pre ++ least rs j (nextRows rs j) js :: post := he ▸ .head _
        rcases List.mem_append.mp hj with hj | hj
        · exact Nat.lt_trans (h1 j hj) hlt
        · rcases List.mem_cons.mp hj with hj | hj
          · exact hj ▸ hlt
          · exact Nat.lt_of_le_of_lt (h2 j hj) hlt
    · rename_i hge
      have hge := Nat.le_of_not_lt hge
      obtain ⟨pre, post, he, h1, h2⟩ := least_spec rs js i
      cases pre with
      | nil =>
        injection he with hi hp
        refine ⟨[], j :: post, by rw [← hi, ← hp]; rfl, none_in, fun x hx => ?_⟩
        cases hx with
        | head => rw [← hi]; exact hge
        | tail _ hx => exact h2 x hx
      | cons q pre =>
        injection he with hi hp
        subst hi
        have hl := h1 i (.head _)
        refine ⟨i :: j :: pre, post, congrArg (fun l => i :: j :: l) hp, fun x hx => ?_, h2⟩
        cases hx with
        | head => exact hl
        | tail _ hx => cases hx with
          | head => exact Nat.lt_of_lt_of_le hl hge
          | tail _ hx => exact h1 x (.tail _ hx)

/-- **What `fewest` chooses, exactly**: no unknown that is left has a smaller count, and those before it have a larger one. So there is one choice
for the same rows. -/
theorem fewest_spec (rs : List FMRow) (j : Nat) (js : List Nat) : ∃ pre post, j :: js = pre ++ fewest rs j js :: post ∧
    (∀ x ∈ pre, nextRows rs (fewest rs j js) < nextRows rs x) ∧ ∀ x ∈ post, nextRows rs (fewest rs j js) ≤ nextRows rs x := by
  cases js with
  | nil => exact ⟨[], [], rfl, none_in, none_in⟩
  | cons j' js => exact least_spec rs (j' :: js) j

theorem fewest_picks : Picks fewest := fun rs j js => by
  obtain ⟨pre, post, he, -, -⟩ := fewest_spec rs j js
  exact he ▸ List.mem_append_right _ (.head _)

theorem given_picks : Picks given := fun _ _ _ => .head _

/-! ## The elimination -/

/-- **The steps of step M14, with a choice before each.** The first argument is how many unknowns are left. The sharpest bounds are taken only
where one is left (`lastCut`). -/
def stepsBy (p : Pivot) (b : Budget) : Nat → List Nat → List FMRow → Work → Elim
  | _, [], rs, w => .done (contradictions rs) w
  | 0, _, rs, w => .done (contradictions rs) w
  | m + 1, j :: js, rs, w =>
    let i := p rs j js
    let left := (j :: js).erase i
    let rs := lastCut (i :: left) rs
    let new := combosAt i rs
    let made := w.combos + new
    let next := countAt i (fun c => decide (c = 0)) rs + new
    if b.combos < made then .stopped .combos (some i) made w
    else if b.rows < next then .stopped .rows (some i) next w
    else
      let rs' := fmStep i rs
      let top := rowsTop rs'
      if b.size < top then .stopped .size (some i) top { w with combos := made }
      else stepsBy p b m left rs' ⟨made, max w.rows next, max w.size top⟩

/-- **An elimination that chooses its unknowns**, with M14's rows, limits and replies. -/
def elimBy (p : Pivot) (b : Budget) (n : Nat) (rows : List Row) : Elim :=
  let count := startCount n rows
  if b.rows < count then .stopped .rows none count ⟨0, 0, 0⟩
  else
    let rs := startRows n rows
    let top := rowsTop rs
    if b.size < top then .stopped .size none top ⟨0, count, 0⟩
    else stepsBy p b n (List.range n) rs ⟨0, count, top⟩

/-- **The elimination of this step.** -/
def elimFewest : Budget → Nat → List Row → Elim := elimBy fewest

/-- The order in which a choice takes the unknowns if no limit stops it. For proofs: it makes all rows. -/
def orderBy (p : Pivot) : Nat → List Nat → List FMRow → List Nat
  | _, [], _ => []
  | 0, _, _ => []
  | m + 1, j :: js, rs => p rs j js :: orderBy p m ((j :: js).erase (p rs j js)) (fmStep (p rs j js) rs)

/-- Taking an unknown out and putting it in front (the library's proof uses choice, through its instance for `==`). -/
theorem perm_erase {i : Nat} : ∀ {js : List Nat}, i ∈ js → js.Perm (i :: js.erase i)
  | [], h => absurd h List.not_mem_nil
  | j :: js, h => by
    show (j :: js).Perm (i :: match decide (j = i) with | true => js | false => j :: js.erase i)
    cases hb : decide (j = i) with
    | true => rw [of_decide_eq_true hb]
    | false =>
      cases h with
      | head => exact absurd rfl (of_decide_eq_false hb)
      | tail _ h => exact ((perm_erase h).cons j).trans (.swap i j _)

theorem erase_head (j : Nat) (js : List Nat) : (j :: js).erase j = js := by
  show (match decide (j = j) with | true => js | false => j :: js.erase j) = js
  rw [decide_eq_true rfl]

theorem erase_length {p : Pivot} (hp : Picks p) (rs : List FMRow) (j : Nat) (js : List Nat) :
    ((j :: js).erase (p rs j js)).length = js.length :=
  Nat.succ.inj (perm_erase (hp rs j js)).length_eq.symm

/-- **The order has each unknown once.** -/
theorem orderBy_perm {p : Pivot} (hp : Picks p) : ∀ {m : Nat} {js : List Nat} (rs : List FMRow), js.length ≤ m → (orderBy p m js rs).Perm js
  | 0, [], _, _ => .nil
  | _ + 1, [], _, _ => .nil
  | 0, _ :: _, _, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, j :: js, rs, h =>
    ((orderBy_perm hp (fmStep (p rs j js) rs) (by rw [erase_length hp]; exact Nat.le_of_succ_le_succ h)).cons _).trans
      (perm_erase (hp rs j js)).symm

theorem lastCut_long {i x : Nat} {xs : List Nat} {rs : List FMRow} : lastCut (i :: x :: xs) rs = rs := rfl

/-- **A run with a choice is a run of M14's steps in the order that was chosen.** -/
theorem stepsBy_eq {p : Pivot} (hp : Picks p) {b : Budget} : ∀ {m : Nat} {js : List Nat} (rs : List FMRow) (w : Work), js.length ≤ m →
    stepsBy p b m js rs w = steps b lastCut (orderBy p m js rs) rs w
  | 0, [], _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | 0, _ :: _, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, j :: js, rs, w, h => by
    have hl : ((j :: js).erase (p rs j js)).length ≤ m := by rw [erase_length hp]; exact Nat.le_of_succ_le_succ h
    have ih := fun rs' w' => stepsBy_eq hp (b := b) rs' w' hl
    have ho := orderBy_perm hp (fmStep (p rs j js) rs) hl
    unfold stepsBy orderBy steps
    dsimp only
    cases he : (j :: js).erase (p rs j js) with
    | nil =>
      rw [he] at ih ho
      rw [ho.eq_nil]
      simp only [ih]
      cases m <;> rfl
    | cons x xs =>
      rw [he] at ih ho
      cases hy : orderBy p m (x :: xs) (fmStep (p rs j js) rs) with
      | nil => rw [hy] at ho; exact absurd ho.length_eq (Nat.succ_ne_zero _).symm
      | cons y ys => simp only [lastCut_long, ih, hy]; rfl

theorem range_length_le (n : Nat) : (List.range n).length ≤ n := Nat.le_of_eq List.length_range

/-- **What it uses is within its budget**, whether it ends or stops. -/
theorem elimBy_used {p : Pivot} (hp : Picks p) (b : Budget) (n : Nat) (rows : List Row) : (elimBy p b n rows).used.Within b := by
  unfold elimBy
  dsimp only
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · rename_i h1
    split
    · exact ⟨Nat.zero_le _, Nat.le_of_not_lt h1, Nat.zero_le _⟩
    · rename_i h2
      rw [stepsBy_eq hp _ _ (range_length_le n)]
      exact steps_within ⟨Nat.zero_le _, Nat.le_of_not_lt h1, Nat.le_of_not_lt h2⟩

theorem orderBy_given : ∀ {m : Nat} {js : List Nat} (rs : List FMRow), js.length ≤ m → orderBy given m js rs = js
  | 0, [], _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | 0, _ :: _, _, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, j :: js, rs, h => by
    show j :: orderBy given m ((j :: js).erase j) _ = _
    rw [erase_head, orderBy_given _ (Nat.le_of_succ_le_succ h)]

/-- **The control**: with the old order it is M14's elimination. -/
theorem elimBy_given (b : Budget) (n : Nat) (rows : List Row) : elimBy given b n rows = elimSharp b n rows := by
  unfold elimBy elimSharp elim
  dsimp only
  rw [stepsBy_eq given_picks _ _ (range_length_le n), orderBy_given _ (range_length_le n)]

/-- **An elimination that ends** has vectors of the full elimination in its own order, and none only where that has none. This compares it with
no other order. -/
theorem elimBy_done {p : Pivot} (hp : Picks p) {b : Budget} {n : Nat} {rows : List Row} {vs : List (List Int)} {w : Work}
    (h : elimBy p b n rows = .done vs w) : ∃ js, js.Perm (List.range n) ∧
      (∀ ls ∈ vs, ls ∈ contradictions (after js (startRows n rows))) ∧ (vs = [] → contradictions (after js (startRows n rows)) = []) := by
  refine ⟨_, orderBy_perm hp (startRows n rows) (range_length_le n), ?_⟩
  unfold elimBy at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rw [stepsBy_eq hp _ _ (range_length_le n)] at h
      exact steps_sharp h

/-! ## The multipliers belong to the guards -/

/-- `Σ l · x`. -/
def total : List Int → List Int → Int
  | l :: ls, x :: xs => l * x + total ls xs
  | _, _ => 0

/-- The coefficients of the unknown at depth `j` in the guards, in their order. -/
def column (rows : List Row) (j : Nat) : List Int := rows.map fun r => r.coeffs.getD j 0

/-- The constants of the guards, in their order. -/
def consts (rows : List Row) : List Int := rows.map fun r => r.const.getD 0

/-- **A row says what its multipliers make of the guards**: one multiplier for each guard, the constant of that sum, and coefficients that are at
most those of the sum, since a row may have used `0 ≤ y`. -/
structure Faithful (n : Nat) (rows : List Row) (r : FMRow) : Prop where
  width : r.co.length = n
  length : r.mult.length = rows.length
  const : r.k = total r.mult (consts rows)
  coeffs : ∀ j, r.co.getD j 0 ≤ total r.mult (column rows j)

theorem total_lin2 (a b : Int) : ∀ (xs ys cs : List Int), xs.length = ys.length →
    total (lin2 a xs b ys) cs = a * total xs cs + b * total ys cs
  | [], [], _, _ => by simp only [lin2, List.zipWith_nil_left, total, Int.mul_zero, Int.add_zero]
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | x :: xs, y :: ys, [], _ => by simp only [lin2, List.zipWith_cons_cons, total, Int.mul_zero, Int.add_zero]
  | x :: xs, y :: ys, c :: cs, h => by
    have ih := total_lin2 a b xs ys cs (Nat.succ.inj h)
    show (a * x + b * y) * c + total (lin2 a xs b ys) cs = a * (x * c + total xs cs) + b * (y * c + total ys cs)
    rw [ih, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    omega

theorem getD_lin2 (a b : Int) : ∀ (xs ys : List Int) (j : Nat), xs.length = ys.length →
    (lin2 a xs b ys).getD j 0 = a * xs.getD j 0 + b * ys.getD j 0
  | [], [], _, _ => by simp only [lin2, List.zipWith_nil_left, List.getD_nil, Int.mul_zero, Int.add_zero]
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, j + 1, h => getD_lin2 a b xs ys j (Nat.succ.inj h)

theorem total_replicate_zero : ∀ (m : Nat) (cs : List Int), total (List.replicate m 0) cs = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | m + 1, c :: cs => by
    show 0 * c + total (List.replicate m 0) cs = 0
    rw [total_replicate_zero _ cs, Int.zero_mul]; rfl

theorem unit_length : ∀ (m i : Nat) (l : Int), (unit m i l).length = m
  | 0, _, _ => rfl
  | _ + 1, 0, _ => congrArg (· + 1) List.length_replicate
  | m + 1, i + 1, l => congrArg (· + 1) (unit_length m i l)

theorem total_unit (l : Int) : ∀ (cs : List Int) (i : Nat), total (unit cs.length i l) cs = l * cs.getD i 0
  | [], _ => (Int.mul_zero l).symm
  | c :: cs, 0 => by
    show l * c + total (List.replicate cs.length 0) cs = l * c
    rw [total_replicate_zero, Int.add_zero]
  | c :: cs, i + 1 => by
    show 0 * c + total (unit cs.length i l) cs = l * cs.getD i 0
    rw [total_unit l cs i, Int.zero_mul, Int.zero_add]

theorem getD_replicate_zero : ∀ m j : Nat, (List.replicate m (0 : Int)).getD j 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, j + 1 => getD_replicate_zero m j

theorem unit_getD_nonpos : ∀ (m i j : Nat), (unit m i (-1)).getD j 0 ≤ 0
  | 0, _, _ => Int.le_refl _
  | _ + 1, 0, 0 => show (-1 : Int) ≤ 0 by decide
  | m + 1, 0, j + 1 => by
    show (List.replicate m (0 : Int)).getD j 0 ≤ 0
    rw [getD_replicate_zero]
    exact Int.le_refl _
  | _ + 1, _ + 1, 0 => Int.le_refl _
  | m + 1, i + 1, j + 1 => unit_getD_nonpos m i j

theorem getD_neg : ∀ (xs : List Int) (j : Nat), (xs.map (- ·)).getD j 0 = -xs.getD j 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, j + 1 => getD_neg xs j

theorem getD_map (f : Row → Int) (d : Row) (hd : f d = 0) : ∀ (rows : List Row) (i : Nat), (rows.map f).getD i 0 = f (rows.getD i d)
  | [], _ => hd.symm
  | _ :: _, 0 => rfl
  | _ :: rows, i + 1 => getD_map f d hd rows i

theorem getD_mem (d : Row) : ∀ (rows : List Row) (i : Nat), i < rows.length → rows.getD i d ∈ rows
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .head _
  | _ :: rows, i + 1, h => .tail _ (getD_mem d rows i (Nat.lt_of_succ_lt_succ h))

theorem start_faithful {n : Nat} {rows : List Row} (hw : ∀ r ∈ rows, r.coeffs.length = n) :
    ∀ r ∈ startRows n rows, Faithful n rows r := by
  intro r hr
  have hc : (consts rows).length = rows.length := List.length_map _
  have hj : ∀ j, (column rows j).length = rows.length := fun j => List.length_map _
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    have hm : rows.getD i ⟨[], none, .le⟩ ∈ rows :=
      getD_mem _ rows i hi
    have hk := getD_map (fun r => r.const.getD 0) ⟨[], none, .le⟩ rfl rows i
    have ha := fun j => getD_map (fun r => r.coeffs.getD j 0) ⟨[], none, .le⟩ rfl rows i
    have hwi := hw _ hm
    have tk := fun l => hc ▸ total_unit l (consts rows) i
    have ta := fun l j => hj j ▸ total_unit l (column rows j) i
    unfold guardRows at hr
    generalize rows.getD i ⟨[], none, .le⟩ = g at hr hk ha hwi
    obtain ⟨co, _ | k, _ | _⟩ := g
    · cases hr
    · cases hr
    · rcases List.mem_singleton.mp hr with rfl
      refine ⟨hwi, unit_length _ _ _, ?_, fun j => ?_⟩
      · show k = _; rw [tk, consts, hk, Int.one_mul]; rfl
      · show co.getD j 0 ≤ _; rw [ta, column, ha, Int.one_mul]; exact Int.le_refl _
    · rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨hwi, unit_length _ _ _, ?_, fun j => ?_⟩
        · show k = _; rw [tk, consts, hk, Int.one_mul]; rfl
        · show co.getD j 0 ≤ _; rw [ta, column, ha, Int.one_mul]; exact Int.le_refl _
      · rcases List.mem_singleton.mp hr with rfl
        refine ⟨(List.length_map _).trans hwi, unit_length _ _ _, ?_, fun j => ?_⟩
        · show -k = _; rw [tk, consts, hk, Int.neg_one_mul]; rfl
        · show (co.map (- ·)).getD j 0 ≤ _; rw [ta, column, ha, Int.neg_one_mul, getD_neg]; exact Int.le_refl _
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨unit_length _ _ _, List.length_replicate, (total_replicate_zero _ _).symm,
      fun i => by rw [total_replicate_zero]; exact unit_getD_nonpos n j i⟩

theorem unit_getD_ne (l : Int) : ∀ (m i j : Nat), j ≠ i → (unit m i l).getD j 0 = 0
  | 0, _, _, _ => rfl
  | _ + 1, 0, 0, h => absurd rfl h
  | m + 1, 0, j + 1, _ => getD_replicate_zero m j
  | _ + 1, _ + 1, 0, _ => rfl
  | m + 1, i + 1, j + 1, h => unit_getD_ne l m i j fun e => h (congrArg (· + 1) e)

/-- **The row `0 ≤ y` stays until its own unknown is removed.** So an unknown that is left always has a row with a negative coefficient, and a step
that combines nothing is one without a positive coefficient. -/
theorem nonneg_stays {n m i j : Nat} {rs : List FMRow} (h : j ≠ i) (hr : ⟨unit n i (-1), 0, List.replicate m 0⟩ ∈ rs) :
    ⟨unit n i (-1), 0, List.replicate m 0⟩ ∈ fmStep j rs :=
  mem_fmStep.mpr (.inl ⟨hr, unit_getD_ne (-1) n i j h⟩)

theorem step_faithful {n : Nat} {rows : List Row} {j : Nat} {rs : List FMRow} (h : ∀ r ∈ rs, Faithful n rows r) :
    ∀ r ∈ fmStep j rs, Faithful n rows r := by
  intro r hr
  rcases mem_fmStep.mp hr with ⟨hr, _⟩ | ⟨p, hp, hp0, q, hq, _, rfl⟩
  · exact h r hr
  · have fp := h p hp
    have fq := h q hq
    have hl := fp.length.trans fq.length.symm
    have hw := fp.width.trans fq.width.symm
    refine ⟨?_, ?_, ?_, fun i => ?_⟩
    · show (List.zipWith _ _ _).length = n
      rw [List.length_zipWith, ← hw, Nat.min_self]; exact fp.width
    · show (List.zipWith _ _ _).length = _
      rw [List.length_zipWith, ← hl, Nat.min_self]; exact fp.length
    · show _ = total (lin2 _ _ _ _) _
      rw [total_lin2 _ _ _ _ _ hl, ← fp.const, ← fq.const]
    · show (lin2 _ _ _ _).getD i 0 ≤ total (lin2 _ _ _ _) _
      rw [total_lin2 _ _ _ _ _ hl, getD_lin2 _ _ _ _ _ hw]
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (fp.coeffs i) (Int.natCast_nonneg _))
        (Int.mul_le_mul_of_nonneg_left (fq.coeffs i) (Int.le_of_lt hp0))

/-- **In any order of the unknowns, every row is the sum of the guards that its multipliers say**, in the guards' own order. -/
theorem after_faithful {n : Nat} {rows : List Row} (hw : ∀ r ∈ rows, r.coeffs.length = n) (js : List Nat) :
    ∀ r ∈ after js (startRows n rows), Faithful n rows r := by
  suffices h : ∀ (js : List Nat) (rs : List FMRow), (∀ r ∈ rs, Faithful n rows r) → ∀ r ∈ after js rs, Faithful n rows r from
    h js _ (start_faithful hw)
  intro js
  induction js with
  | nil => exact fun _ h => h
  | cons j js ih => exact fun rs h => ih (fmStep j rs) (step_faithful h)

/-- So each vector that an elimination proposes has one multiplier for each guard, and its sum of the constants is over zero. -/
theorem elimBy_vectors {p : Pivot} (hp : Picks p) {b : Budget} {n : Nat} {rows : List Row} (hw : ∀ r ∈ rows, r.coeffs.length = n) :
    ∀ ls ∈ (elimBy p b n rows).vectors, ls.length = rows.length ∧ 0 < total ls (consts rows) := by
  intro ls hls
  cases h : elimBy p b n rows with
  | stopped => rw [h] at hls; cases hls
  | done vs w =>
    rw [h] at hls
    obtain ⟨js, -, h1, -⟩ := elimBy_done hp h
    obtain ⟨r, hr, hk, rfl⟩ := mem_contradictions.mp (h1 ls hls)
    have hf := after_faithful hw js r hr
    exact ⟨hf.length, hf.const ▸ hk⟩

/-! ## A second attempt -/

/-- **A second elimination, asked only where the first one stops.** Where the first one ends, with a sum or without, its reply stands. -/
def orRetry (Q Q' : Fallback) : Fallback := fun n rows => match Q n rows with
  | .stopped .. => Q' n rows
  | .done vs w => .done vs w

/-- The combinations of both attempts. -/
def charged (Q Q' : Fallback) (n : Nat) (rows : List Row) : Nat := match Q n rows with
  | .stopped _ _ _ w => w.combos + (Q' n rows).used.combos
  | .done _ w => w.combos

/-- **Every reply of the first attempt other than a stop is kept**, multipliers included. -/
theorem orRetry_keep {Q Q' : Fallback} {n : Nat} {rows : List Row} (h : (answer Q n rows matches .stopped ..) = false) :
    answer (orRetry Q Q') n rows = answer Q n rows := by
  unfold answer at h ⊢
  split
  · rfl
  · rename_i hp
    rw [hp] at h
    dsimp only at h
    split
    · rfl
    · rename_i hl
      rw [ite_eq_right hl] at h
      unfold orRetry
      cases hq : Q n rows with
      | stopped => rw [hq] at h; cases h
      | done => rfl

/-- Where the first attempt stops, the reply is the one of the second. -/
theorem orRetry_second {Q Q' : Fallback} {n : Nat} {rows : List Row} (h : (answer Q n rows matches .stopped ..) = true) :
    answer (orRetry Q Q') n rows = answer Q' n rows := by
  unfold answer at h ⊢
  split
  · rename_i hp; rw [hp] at h
  · rename_i hp
    rw [hp] at h
    dsimp only at h
    split
    · rename_i hl; rw [ite_eq_left hl] at h
    · rename_i hl
      rw [ite_eq_right hl] at h
      unfold orRetry
      cases hq : Q n rows with
      | stopped => rfl
      | done vs w =>
        rw [hq] at h
        dsimp only at h
        cases hf : firstOk (rowsOk n rows) vs <;> rw [hf] at h <;> exact nomatch h

/-- **Two attempts make at most the combinations of two budgets.** -/
theorem charged_le {p p' : Pivot} (hp : Picks p) (hp' : Picks p') (b b' : Budget) (n : Nat) (rows : List Row) :
    charged (elimBy p b) (elimBy p' b') n rows ≤ b.combos + b'.combos := by
  have h := (elimBy_used hp b n rows).1
  unfold charged
  split
  · rename_i hq; rw [hq] at h; exact Nat.add_le_add h (elimBy_used hp' b' n rows).1
  · rename_i hq; rw [hq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)

/-! ## The steps that were taken -/

/-- One decision: the unknown, how many were left, the rows before it, the combinations and the rows that its step needs, and how many
coefficients the choice read: three in each row for each unknown that was left, since `nextRows` goes through the rows three times, for the
zeros, the positive and the negative ones. -/
structure Mark where
  pivot : Nat
  left : Nat
  rows : Nat
  combos : Nat
  next : Nat
  looks : Nat
  deriving DecidableEq, Repr

/-- **The decisions of a run**, up to the one that stops it. `scripts/m22` compares them with an independent run. The old order reads
nothing for its choice, so its `looks` don't count. -/
def marksBy (p : Pivot) (b : Budget) : Nat → List Nat → List FMRow → Nat → List Mark
  | _, [], _, _ => []
  | 0, _, _, _ => []
  | m + 1, j :: js, rs, used =>
    let i := p rs j js
    let left := (j :: js).erase i
    let cut := lastCut (i :: left) rs
    let new := combosAt i cut
    let next := countAt i (fun c => decide (c = 0)) cut + new
    let mark : Mark := ⟨i, js.length + 1, rs.length, new, next, if js.isEmpty then 0 else 3 * (js.length + 1) * rs.length⟩
    if b.combos < used + new || b.rows < next then [mark]
    else
      let rs' := fmStep i cut
      if b.size < rowsTop rs' then [mark] else mark :: marksBy p b m left rs' (used + new)

/-- The decisions of an elimination. None if it stops before its first step. -/
def marks (p : Pivot) (b : Budget) (n : Nat) (rows : List Row) : List Mark :=
  if b.rows < startCount n rows || b.size < rowsTop (startRows n rows) then [] else marksBy p b n (List.range n) (startRows n rows) 0

end Cleap.Bridge.M22Pivot
