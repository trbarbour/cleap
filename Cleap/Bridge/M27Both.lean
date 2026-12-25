import Cleap.Bridge.M22Pivot
import Cleap.Bridge.M24Early

/-!
# Cleap.Bridge.M27Both: choosing the next unknown, and looking for a sum before each step (step M27)

doc/TASK-LEAN-AFTER-526.md, M27; trace: `doc/trace/M27.md`. An experiment that no rule of the library uses. Step M22 chooses the unknown that
an elimination removes next, step M24 looks through the rows before each step and returns a sum that it sees. Here both are done.

* For the same choice, looking loses nothing: the choice sees the same rows, so the run is M24's run in the order that the choice takes
  (`earlyBy_eq`), and M24's theorems hold (`scan_reply`, `scan_used`).
* Between two choices nothing of the kind holds under a limit: either may stop where the other has a sum (`M27Tests`). What does hold is that a
  sum is lost **only by a stop** (`lost_by_stop`). An elimination that ends without a sum, in whatever order, shows that no vector passes the check at all
  (`order_final`), because its rows then have a common point, with fractions (`point`).
-/

open Cleap.Source (Ctx Env)
open Cleap.Bridge.AbsRules (Atom)
open Cleap.Bridge.AbsCases
open Cleap.Bridge.M14Find
open Cleap.Bridge.M22Pivot (Pivot Picks fewest given stepsBy elimBy orderBy orderBy_perm stepsBy_eq fewest_picks given_picks erase_length
  range_length_le lastCut_long orderBy_given)
open Cleap.Bridge.M24Early

namespace Cleap.Bridge.M27Both

/-! ## The elimination -/

/-- **Look, and only then choose and step.** The first number is how many unknowns are left, the second how many scans are left out. -/
def earlyBy (p : Pivot) (s : Look) (b : Budget) : Nat → Nat → List Nat → List FMRow → Work → Elim
  | _, _, [], rs, w => .done (contradictions rs) w
  | 0, _, _, rs, w => .done (contradictions rs) w
  | m + 1, skip, j :: js, rs, w =>
    match seen s skip rs with
    | some v => .done [v] w
    | none =>
      let i := p rs j js
      let left := (j :: js).erase i
      match advance b i left rs w with
      | .stop l k w => .stopped l (some i) k w
      | .go rs w => earlyBy p s b m (skip - 1) left rs w

/-- **M22's elimination with M24's scans.** -/
def elimScan (p : Pivot) (t : Test) (skip : Nat) (b : Budget) (n : Nat) (rows : List Row) : Elim :=
  start (earlyBy p (scan t n rows) b n skip (List.range n)) b n rows

/-- **The finder of this step**: the unknown that leaves the fewest rows, a row without a negative coefficient, no scan before the third. -/
def finder (b : Budget) : Fallback := elimScan fewest nonneg 2 b

/-! ## It is M24's elimination in the order that the choice takes -/

/-- The order in which a choice takes the unknowns of these guards if nothing stops it. For proofs: it makes all rows. -/
def orderOf (p : Pivot) (n : Nat) (rows : List Row) : List Nat := orderBy p n (List.range n) (startRows n rows)

theorem advance_long {b : Budget} {i x y : Nat} {xs ys : List Nat} {rs : List FMRow} {w : Work} :
    advance b i (x :: xs) rs w = advance b i (y :: ys) rs w := rfl

theorem earlyBy_eq {p : Pivot} (hp : Picks p) {s : Look} {b : Budget} : ∀ {m skip : Nat} {js : List Nat} (rs : List FMRow) (w : Work),
    js.length ≤ m → earlyBy p s b m skip js rs w = early s b skip (orderBy p m js rs) rs w
  | 0, _, [], _, _, _ => rfl
  | _ + 1, _, [], _, _, _ => rfl
  | 0, _, _ :: _, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, skip, j :: js, rs, w, h => by
    have hl : ((j :: js).erase (p rs j js)).length ≤ m := by rw [erase_length hp]; exact Nat.le_of_succ_le_succ h
    unfold earlyBy orderBy early
    dsimp only
    cases seen s skip rs with
    | some => rfl
    | none =>
      dsimp only
      cases he : (j :: js).erase (p rs j js) with
      | nil =>
        have ho := orderBy_perm hp (fmStep (p rs j js) rs) hl
        rw [he] at ho
        rw [ho.eq_nil]
        cases advance b (p rs j js) [] rs w with
        | stop => rfl
        | go => cases m <;> rfl
      | cons x xs =>
        rw [he] at hl
        have ho := orderBy_perm hp (fmStep (p rs j js) rs) hl
        cases hy : orderBy p m (x :: xs) (fmStep (p rs j js) rs) with
        | nil => rw [hy] at ho; exact absurd ho.length_eq (Nat.succ_ne_zero _).symm
        | cons y ys =>
          rw [advance_long (x := x) (xs := xs) (y := y) (ys := ys)]
          cases ha : advance b (p rs j js) (y :: ys) rs w with
          | stop => rfl
          | go rs' w' =>
            have hr : rs' = fmStep (p rs j js) rs := (advance_go ha).1
            subst hr
            dsimp only
            rw [earlyBy_eq hp _ _ hl, hy]

variable {p : Pivot} {t : Test} {skip : Nat} {b : Budget} {n : Nat} {rows : List Row}

theorem orderOf_order (hp : Picks p) (n : Nat) (rows : List Row) : Order n (orderOf p n rows) :=
  have h := orderBy_perm hp (startRows n rows) (range_length_le n)
  ⟨h.symm.pairwise (range_once n) fun h => Ne.symm h, fun _ => h.mem_iff.trans List.mem_range⟩

/-- **On the same guards, a run with a choice is M24's run in one order.** The order depends on the guards. -/
theorem elimScan_eq (hp : Picks p) : elimScan p t skip b n rows = elimEarly t skip (orderOf p n rows) b n rows := by
  unfold elimScan elimEarly
  rcases start_cases b n rows with ⟨_, _, _, h⟩ | ⟨w, h⟩
  · rw [h, h]
  · rw [h, h]; exact earlyBy_eq hp _ _ (range_length_le n)

/-- The same without scans. -/
theorem elimBy_eq (hp : Picks p) : elimBy p b n rows = elimIn (orderOf p n rows) b n rows := by
  unfold elimBy elimIn start
  dsimp only
  rw [stepsBy_eq hp _ _ (range_length_le n)]
  rfl

/-- **The control**: with the old order it is the elimination of step M24. -/
theorem elimScan_given : elimScan given t skip b n rows = elimEarly t skip (List.range n) b n rows := by
  rw [elimScan_eq given_picks]; unfold orderOf; rw [orderBy_given _ (range_length_le n)]

/-! ## What looking changes, for the same choice -/

/-- **Looking never uses more** than the same choice without it. -/
theorem scan_used (hp : Picks p) : Work.Le (elimScan p t skip b n rows).used (elimBy p b n rows).used := by
  rw [elimScan_eq hp, elimBy_eq hp]; exact early_used

/-- So it is within the budget. -/
theorem scan_within (hp : Picks p) : (elimScan p t skip b n rows).used.Within b :=
  have h := scan_used (t := t) (skip := skip) (b := b) (n := n) (rows := rows) hp
  have h' := M22Pivot.elimBy_used hp b n rows
  ⟨Nat.le_trans h.1 h'.1, Nat.le_trans h.2.1 h'.2.1, Nat.le_trans h.2.2 h'.2.2⟩

/-- **For the same choice, looking loses no sum and no certain end.** Where the reply isn't that of the choice alone it is a sum, and that one
was a sum or a stop. -/
theorem scan_reply (hp : Picks p) (ht : ∀ cs, t cs = true → nonneg cs = true) (hw : ∀ r ∈ rows, r.coeffs.length = n) :
    answer (elimScan p t skip b) n rows = answer (elimBy p b) n rows ∨
      ∃ ls w, answer (elimScan p t skip b) n rows = .sum ls w ∧ Reply.ended (answer (elimBy p b) n rows) = false := by
  rw [answer_congr (Q' := elimEarly t skip (orderOf p n rows) b) (elimScan_eq hp),
    answer_congr (Q := elimBy p b) (Q' := elimIn (orderOf p n rows) b) (elimBy_eq hp)]
  exact early_reply ht hw (orderOf_order hp n rows)

/-! ## A point of the rows

An elimination that ends without a contradiction can be read backwards. All rows without unknowns hold, and each step back gives the unknown that
was removed a value: its largest lower bound. That may be a fraction, so the common denominator is kept beside the point. -/

/-- `Σ c i · y i` over the first `n`. -/
def value : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | n + 1, c, y => value n c y + c n * y n

/-- The coefficients by their place. -/
def at' (cs : List Int) : Nat → Int := fun i => cs.getD i 0

/-- The row holds at the point `y / d`. -/
def Holds (n : Nat) (y : Nat → Int) (d : Int) (r : FMRow) : Prop := value n (at' r.co) y + r.k * d ≤ 0

theorem value_congr {c c' : Nat → Int} {y : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → c i = c' i) → value n c y = value n c' y
  | 0, _ => rfl
  | n + 1, h => by
    unfold value; rw [value_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem value_lin (a b : Int) (c c' y : Nat → Int) : ∀ n : Nat, value n (fun i => a * c i + b * c' i) y = a * value n c y + b * value n c' y
  | 0 => by unfold value; rw [Int.mul_zero, Int.mul_zero]; rfl
  | n + 1 => by
    unfold value
    rw [value_lin a b c c' y n, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    omega

theorem value_zero (c : Nat → Int) : ∀ n : Nat, value n c (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by unfold value; rw [value_zero c n, Int.mul_zero]; rfl

theorem value_scale (c : Nat → Int) (a : Int) (y : Nat → Int) : ∀ n : Nat, value n c (fun i => a * y i) = a * value n c y
  | 0 => (Int.mul_zero a).symm
  | n + 1 => by unfold value; rw [value_scale c a y n, Int.mul_add, Int.mul_left_comm]

/-- Another value for the unknown `j`. -/
def put (y : Nat → Int) (j : Nat) (z : Int) : Nat → Int := fun i => if i = j then z else y i

theorem value_put_far (c : Nat → Int) (y : Nat → Int) {j : Nat} (z : Int) : ∀ {n : Nat}, n ≤ j → value n c (put y j z) = value n c y
  | 0, _ => rfl
  | n + 1, h => by
    unfold value
    rw [value_put_far c y z (Nat.le_of_succ_le h), show put y j z n = y n from ite_eq_right (Nat.ne_of_lt h)]

theorem value_put (c : Nat → Int) (y : Nat → Int) {j : Nat} (z : Int) : ∀ {n : Nat}, j < n → value n c (put y j z) = value n c y + c j * (z - y j)
  | n + 1, h => by
    unfold value
    by_cases e : j = n
    · subst e
      rw [value_put_far c y z (Nat.le_refl _), show put y j z j = z from ite_eq_left rfl, Int.mul_sub]; omega
    · rw [value_put c y z (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e), show put y j z n = y n from ite_eq_right (Ne.symm e)]; omega

theorem value_nonneg {c y : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ c i) → (∀ i, i < n → 0 ≤ y i) → 0 ≤ value n c y
  | 0, _, _ => Int.le_refl _
  | n + 1, h, h' => Int.add_nonneg (value_nonneg (fun i hi => h i (Nat.lt_succ_of_lt hi)) fun i hi => h' i (Nat.lt_succ_of_lt hi))
      (Int.mul_nonneg (h n (Nat.lt_succ_self n)) (h' n (Nat.lt_succ_self n)))

theorem value_none {c y : Nat → Int} {n : Nat} (h : ∀ i, i < n → c i = 0) : value n c y = 0 := by
  rw [value_congr (c' := fun i => 0 * c i + 0 * c i) fun i hi => by rw [h i hi]; rfl, value_lin, Int.zero_mul]; rfl

theorem value_one {c y : Nat → Int} {j : Nat} : ∀ {n : Nat}, j < n → (∀ i, i ≠ j → c i = 0) → value n c y = c j * y j
  | n + 1, h, h' => by
    unfold value
    by_cases e : j = n
    · subst e; rw [value_none fun i hi => h' i (Nat.ne_of_lt hi)]; exact Int.zero_add _
    · rw [value_one (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e) h', h' n (Ne.symm e), Int.zero_mul]; exact Int.add_zero _

/-- The largest of the fractions `a r / b r`. -/
theorem greatest {a b : FMRow → Int} : ∀ {rs : List FMRow}, (∀ r ∈ rs, 0 < b r) → rs ≠ [] → ∃ m ∈ rs, ∀ r ∈ rs, a r * b m ≤ a m * b r
  | [], _, h => absurd rfl h
  | [r], _, _ => ⟨r, .head _, fun _ h => List.mem_singleton.mp h ▸ Int.le_refl _⟩
  | r :: r' :: rs, h, _ => by
    obtain ⟨m, hm, hg⟩ := greatest (a := a) (rs := r' :: rs) (fun r hr => h r (.tail _ hr)) (List.cons_ne_nil _ _)
    have hbm := h m (.tail _ hm)
    have hbr := h r (.head _)
    by_cases hc : a r * b m ≤ a m * b r
    · refine ⟨m, .tail _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact hg x hx
    · have hc := Int.le_of_lt (Int.not_le.mp hc)
      refine ⟨r, .head _, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Int.le_refl _
      · exact le_ratio_trans hbm (Int.le_of_lt (h x (.tail _ hx))) (Int.le_of_lt hbr) (hg x hx) hc

/-- **One step back**: from a point of the rows after a step to a point of the rows before it. -/
theorem step_back {j : Nat} {rs : List FMRow} (hj : j < n) (hl : ∀ r ∈ rs, r.co.length = n) {q₀ : FMRow} (hq₀ : q₀ ∈ rs)
    (hn₀ : q₀.co.getD j 0 < 0) {y : Nat → Int} {d : Int} (hd : 0 < d) (h : ∀ r ∈ fmStep j rs, Holds n y d r) :
    ∃ y' d', 0 < d' ∧ ∀ r ∈ rs, Holds n y' d' r := by
  -- what a row says once the unknown `j` is zero
  let R : FMRow → Int := fun r => value n (at' r.co) y + r.k * d - at' r.co j * y j
  obtain ⟨q, hq, hg⟩ := greatest (a := R) (b := fun r => -at' r.co j) (rs := rs.filter fun r => decide (r.co.getD j 0 < 0))
    (fun r hr => Int.neg_pos_of_neg (of_decide_eq_true (List.mem_filter.mp hr).2))
    (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hq₀, decide_eq_true hn₀⟩))
  obtain ⟨hq, hqn⟩ := List.mem_filter.mp hq
  have hqn : at' q.co j < 0 := of_decide_eq_true hqn
  have hqp : 0 < -at' q.co j := Int.neg_pos_of_neg hqn
  refine ⟨put (fun i => -at' q.co j * y i) j (R q), -at' q.co j * d, Int.mul_pos hqp hd, fun r hr => ?_⟩
  have e : value n (at' r.co) (put (fun i => -at' q.co j * y i) j (R q)) + r.k * (-at' q.co j * d) = -at' q.co j * R r + at' r.co j * R q := by
    rw [value_put _ _ _ hj, value_scale]
    show _ = -at' q.co j * (value n (at' r.co) y + r.k * d - at' r.co j * y j) + _
    simp only [Int.mul_sub, Int.mul_add]
    rw [Int.mul_left_comm r.k, Int.mul_left_comm (at' r.co j)]
    omega
  unfold Holds
  rw [e]
  rcases Int.lt_trichotomy (at' r.co j) 0 with hc | hc | hc
  · have := hg r (List.mem_filter.mpr ⟨hr, decide_eq_true hc⟩)
    rw [Int.mul_comm (R r), Int.mul_neg, Int.mul_comm (R q)] at this
    omega
  · have hr' := h r (mem_fmStep.mpr (.inl ⟨hr, hc⟩))
    unfold Holds at hr'
    have : R r ≤ 0 := by show value n (at' r.co) y + r.k * d - at' r.co j * y j ≤ 0; rw [hc, Int.zero_mul]; omega
    rw [hc, Int.zero_mul, Int.add_zero]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hqp) this
  · have hr' := h _ (mem_fmStep.mpr (.inr ⟨r, hr, hc, q, hq, hqn, rfl⟩))
    have ea : ((q.co.getD j 0).natAbs : Int) = -at' q.co j := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hqn)
    unfold Holds at hr'
    dsimp only at hr'
    rw [value_congr (c' := fun i => -at' q.co j * at' r.co i + at' r.co j * at' q.co i) fun i _ => by
      show (lin2 _ _ _ _).getD i 0 = _
      rw [getD_lin _ _ _ _ _ ((hl r hr).trans (hl q hq).symm), ea]; rfl, value_lin, ea] at hr'
    refine Int.le_trans (Int.le_of_eq ?_) hr'
    show -at' q.co j * (value n (at' r.co) y + r.k * d - at' r.co j * y j) + at' r.co j * (value n (at' q.co) y + q.k * d - at' q.co j * y j) = _
    simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_assoc]
    rw [Int.mul_left_comm (at' r.co j) (at' q.co j)]
    show _ = _ + (-(at' q.co j * (r.k * d)) + at' r.co j * (q.k * d))
    omega

/-- **Rows that eliminate to no contradiction have a common point.** -/
theorem point (hw : ∀ r ∈ rows, r.coeffs.length = n) : ∀ {js : List Nat} {rs : List FMRow}, State n rows js rs → contradictions (after js rs) = [] →
    ∃ y d, 0 < d ∧ ∀ r ∈ rs, Holds n y d r
  | [], _, _, h => by
    refine ⟨fun _ => 0, 1, by decide, fun r hr => ?_⟩
    unfold Holds
    rw [value_zero, Int.zero_add, Int.mul_one]
    exact Int.not_lt.mp fun hk => absurd h (List.ne_nil_of_mem (mem_contradictions.mpr ⟨r, hr, hk, rfl⟩))
  | j :: js, rs, hs, h => by
    obtain ⟨y, d, hd, hp⟩ := point hw (js := js) (hs.step hw) h
    have hj := hs.lt j (.head _)
    exact step_back hj (fun r hr => (hs.backed r hr).elim fun _ h => h.width) (hs.bounds j (.head _))
      (by rw [show (bound n rows.length j).co.getD j 0 = -1 from unit_at _ _ _ hj]; decide) hd hp

/-- A guard at the point `y / d`. -/
def GuardHolds (n : Nat) (y : Nat → Int) (d : Int) (r : Row) : Prop := ∀ k, r.const = some k →
  value n (at' r.coeffs) y + k * d ≤ 0 ∧ (r.rel = .eq → value n (at' r.coeffs) y + k * d = 0)

/-- A sum of the guards holds where they do. -/
theorem sum_holds {y : Nat → Int} {d : Int} : ∀ {rows : List Row} {ls A : List Int} {K : Int}, (∀ r ∈ rows, r.coeffs.length = n) →
    (∀ r ∈ rows, GuardHolds n y d r) → combineRows n rows ls = some (A, K) → value n (at' A) y + K * d ≤ 0
  | [], [], _, _, _, _, h => by
    cases h
    rw [value_none (c := at' (List.replicate n 0)) fun i _ => getD_zeros n i, Int.zero_mul]; exact Int.le_refl _
  | [], _ :: _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | r :: rows, l :: ls, _, _, hw, hg, h => by
    have hw' : ∀ r ∈ rows, r.coeffs.length = n := fun r hr => hw r (.tail _ hr)
    obtain ⟨ha, A, K, hA⟩ := combine_cons_inv h
    obtain ⟨B, hB, -, hj⟩ := combine_cons (hw r (.head _)) hA (combine_length hw' hA) ha
    rw [h] at hB; cases hB
    have ih := sum_holds hw' (fun r hr => hg r (.tail _ hr)) hA
    rw [value_congr (c' := fun i => l * at' r.coeffs i + 1 * at' A i) fun i _ => by rw [Int.one_mul]; exact hj i, value_lin, Int.one_mul]
    have hl : l * (value n (at' r.coeffs) y + r.const.getD 0 * d) ≤ 0 := by
      by_cases h0 : l = 0
      · rw [h0, Int.zero_mul]; exact Int.le_refl _
      · obtain ⟨h1, h2⟩ := ha h0
        cases hk : r.const with
        | none => rw [hk] at h2; cases h2
        | some k =>
          obtain ⟨h3, h4⟩ := hg r (.head _) k hk
          show l * (value n (at' r.coeffs) y + k * d) ≤ 0
          cases hr : r.rel with
          | eq => rw [h4 hr, Int.mul_zero]; exact Int.le_refl _
          | le =>
            rw [hr] at h1
            exact Int.mul_nonpos_of_nonneg_of_nonpos (of_decide_eq_true h1) h3
    rw [Int.mul_add, ← Int.mul_assoc] at hl
    rw [Int.add_mul]
    omega

/-- What the rows of the start say of the guards. -/
theorem start_holds {y : Nat → Int} {d : Int} (h : ∀ r ∈ startRows n rows, Holds n y d r) : ∀ r ∈ rows, GuardHolds n y d r := by
  intro r hr k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hm : ∀ x ∈ guardRows rows i, Holds n y d x := fun x hx =>
    h x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hx⟩))
  unfold guardRows at hm
  rw [show rows.getD i ⟨[], none, .le⟩ = rows[i] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl] at hm
  generalize rows[i] = g at hm hk ⊢
  obtain ⟨co, _ | k', _ | _⟩ := g
  · cases hk
  · cases hk
  all_goals cases hk
  · exact ⟨hm _ (.head _), fun h => nomatch h⟩
  · have h1 : value n (at' co) y + k * d ≤ 0 := hm _ (.head _)
    have h2 : value n (at' (co.map (- ·))) y + -k * d ≤ 0 := hm _ (.tail _ (.head _))
    refine ⟨h1, fun _ => ?_⟩
    show value n (at' co) y + k * d = 0
    rw [value_congr (c' := fun i => -1 * at' co i + 0 * at' co i) fun i _ => by
      rw [Int.zero_mul, Int.add_zero, Int.neg_one_mul]; exact getD_neg co i, value_lin, Int.zero_mul, Int.neg_one_mul, Int.neg_mul] at h2
    omega

/-! ## An end without a sum is final -/

/-- **If one elimination ends without a contradiction, no vector passes the check**, whatever proposes it. -/
theorem none_passes (hw : ∀ r ∈ rows, r.coeffs.length = n) {js : List Nat} (hj : Order n js)
    (h : contradictions (after js (startRows n rows)) = []) (v : List Int) : rowsOk n rows v = false := by
  obtain ⟨y, d, hd, hp⟩ := point hw (start_state hw hj) h
  have hy : ∀ i, i < n → 0 ≤ y i := by
    intro i hi
    have hb : Holds n y d (bound n rows.length i) := hp _ ((start_state hw hj).bounds i ((hj.2 i).mpr hi))
    unfold Holds at hb
    rw [value_one (c := at' (bound n rows.length i).co) hi fun x hx => unit_ne (-1) n i x hx, show at' (bound n rows.length i).co i = -1 from unit_at _ _ _ hi,
      show (bound n rows.length i).k = 0 from rfl, Int.zero_mul, Int.neg_one_mul] at hb
    omega
  cases hv : rowsOk n rows v with
  | false => rfl
  | true =>
    unfold rowsOk at hv
    cases hc : combineRows n rows v with
    | none => rw [hc] at hv; cases hv
    | some AK =>
      obtain ⟨A, K⟩ := AK
      rw [hc] at hv
      have hv := Bool.and_eq_true_iff.mp hv
      have h1 := nonneg_iff.mp hv.1
      have h2 : 0 < K := of_decide_eq_true hv.2
      have h3 := sum_holds hw (start_holds hp) hc
      have h4 : 0 ≤ value n (at' A) y := value_nonneg (fun i _ => h1 i) hy
      have h5 := Int.mul_pos h2 hd
      omega

/-- **An end without a sum is final.** Where an elimination says so, in whatever order and with whatever limits, no multipliers pass the check: no other
order, no larger limit and no scan finds a sum. -/
theorem order_final {js : List Nat} (hj : Order n js) (hw : ∀ r ∈ rows, r.coeffs.length = n)
    (h : Reply.ended (answer (elimIn js b) n rows) = true) (v : List Int) : rowsOk n rows v = false := by
  rcases answer_or (elimIn js b) n rows with h' | ⟨hp', hl⟩
  · -- the reply doesn't depend on the elimination, so it isn't an end
    rw [← h' noFallback] at h
    unfold answer at h
    split at h
    · cases h
    · split at h <;> cases h
  rcases start_cases b n rows with ⟨_, _, _, hs⟩ | ⟨w, hs⟩
  · rw [answer_stopped (Q := elimIn js b) (hs _) hp' hl] at h; cases h
  cases hd : steps b lastCut js (startRows n rows) w with
  | stopped => rw [answer_stopped (Q := elimIn js b) ((hs _).trans hd) hp' hl] at h; cases h
  | done vs w' =>
    rw [answer_done (Q := elimIn js b) ((hs _).trans hd) (done_ok hw (start_state hw hj) hd) hp' hl] at h
    cases vs with
    | nil => exact none_passes hw hj ((steps_sharp hd).2 rfl) v
    | cons => cases h

/-- The same for a choice. -/
theorem ended_final (hp : Picks p) (hw : ∀ r ∈ rows, r.coeffs.length = n) (h : Reply.ended (answer (elimBy p b) n rows) = true) (v : List Int) :
    rowsOk n rows v = false := by
  rw [answer_congr (Q := elimBy p b) (Q' := elimIn (orderOf p n rows) b) (elimBy_eq hp)] at h
  exact order_final (orderOf_order hp n rows) hw h v

/-- The same with scans. -/
theorem scan_final (hp : Picks p) (ht : ∀ cs, t cs = true → nonneg cs = true) (hw : ∀ r ∈ rows, r.coeffs.length = n)
    (h : Reply.ended (answer (elimScan p t skip b) n rows) = true) (v : List Int) : rowsOk n rows v = false := by
  rcases scan_reply (t := t) (skip := skip) (b := b) hp ht hw with e | ⟨_, _, e, _⟩
  · exact ended_final hp hw (e ▸ h) v
  · rw [e] at h; cases h

/-- **Between two choices a sum is lost only by a stop.** If any finder at all has a vector that passes, this elimination has one too, or it says that
it stopped. -/
theorem lost_by_stop (hp : Picks p) (ht : ∀ cs, t cs = true → nonneg cs = true) (hw : ∀ r ∈ rows, r.coeffs.length = n) {v : List Int}
    (hv : rowsOk n rows v = true) : Reply.ended (answer (elimScan p t skip b) n rows) = false := by
  cases h : Reply.ended (answer (elimScan p t skip b) n rows) with
  | false => rfl
  | true => rw [scan_final hp ht hw h v] at hv; cases hv

/-! ## On guards -/

section Guards

variable {Γ : Ctx} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))}

/-- **To leave out the first two scans changes no reply**, for any choice and any test. -/
theorem skip_two (hp : Picks p) : answer (elimScan p t 2 b) n (rowsOf n ρ cs) = answer (elimScan p t 0 b) n (rowsOf n ρ cs) := by
  rw [answer_congr (Q := elimScan p t 2 b) (Q' := elimEarly t 2 (orderOf p n (rowsOf n ρ cs)) b) (elimScan_eq hp),
    answer_congr (Q := elimScan p t 0 b) (Q' := elimEarly t 0 (orderOf p n (rowsOf n ρ cs)) b) (elimScan_eq hp)]
  exact (M24Early.skip_two _).1

/-- **The finder of this step, on the guards of a program**: its vectors are refutations of the rule, it keeps the pairs' own, it has no reply that is
worse than that of step M22 and uses no more, and where it ends without a sum there is none. -/
theorem finder_spec (b : Budget) (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) :
    let new := answer (finder b) n (rowsOf n ρ cs)
    let old := answer (elimBy fewest b) n (rowsOf n ρ cs)
    (∀ ls, new.vector = some ls → refutesN n ρ cs ls = true) ∧ (∀ ls, findRefutN pairProposer n ρ cs = some ls → new = .pair ls) ∧
      (new = old ∨ ∃ ls w, new = .sum ls w ∧ Reply.ended old = false) ∧
      Work.Le (finder b n (rowsOf n ρ cs)).used (elimBy fewest b n (rowsOf n ρ cs)).used ∧
      (Reply.ended new = true → ∀ ls, refutesN n ρ cs ls = false) :=
  ⟨fun _ => answer_ok, fun _ => answer_pair, scan_reply fewest_picks (fun _ h => h) (width n ρ cs), scan_used fewest_picks,
    fun h ls => (congrFun (rowsOk_eq n ρ cs) ls).symm.trans (scan_final fewest_picks (fun _ h => h) (width n ρ cs) h ls)⟩

end Guards

end Cleap.Bridge.M27Both
