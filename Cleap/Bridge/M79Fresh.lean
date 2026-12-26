import Cleap.Bridge.M62Choose

/-!
# Cleap.Bridge.M79Fresh: a larger box without what the smaller one has cleared (step M79, an experiment)

doc/TASK-LEAN-AFTER-754.md M79; doc/reports/REPORT-M79.md. Steps M49 and M62 begin with small boxes (`M21Point.box`), each with the ones before it inside, and
go on with the search `dive`. The question was which points are tested again.

* `last_row`, `last_box`: **no complete point is ever tested and refused.** The limits for the last unknown are exact, so its first number is a solution. What a box
  repeats are lists of numbers for the first few unknowns.
* `ring`: the part of a box that has a number above `A`. What all lies within `A` was cleared before. The index of the exclusion is this one number.
* `ring_says`, `sweepNew_says`: with a cleared box, the ring says what the whole box says, the first solution in dictionary order included.
* `ring_kept`, `sweepNew_kept`, `boxesNew_same`: **wherever the old search ends within its work, the new one ends with the same reply and no more work.** So no
  exclusion hides a solution, and none that comes at the end of the budget is lost.
* `followNew`: the plans of step M62 with the new boxes. `followNew_cost`, `followNew_first`, `followNew_sound`, `followNew_excl`.

**No rule, table or command reads this module.**
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M79Fresh

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Point
open Cleap.Bridge.M40Point
open Cleap.Bridge.M62Choose (Budget Plan Origin Run pair pair_cost follow boxes_work dive_work)

/-! ## The last unknown -/

/-- Rounding up is enough. -/
theorem le_up_mul {s m : Int} (hm : 0 < m) : s ≤ m * (up s m : Int) := by
  have h1 : (-s) / m * m ≤ -s := Int.ediv_mul_le _ (by omega)
  have h2 : m * (-((-s) / m)) ≤ m * (up s m : Int) := Int.mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (by omega)
  rw [Int.mul_neg, Int.mul_comm m] at h2
  omega

theorem up_mono {s t m : Int} (hm : 0 < m) (h : s ≤ t) : up s m ≤ up t m := by
  have := Int.ediv_le_ediv hm (show -t ≤ -s by omega)
  unfold up; omega

/-- With a number for the first unknown, a row has one coefficient less. -/
theorem put_short {n x : Nat} {gs : List Con} (h : ∀ c ∈ gs, c.cs.length ≤ n + 1) : ∀ c ∈ gs.map (put x), c.cs.length ≤ n := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  have := h c hc
  obtain ⟨g, cs, k⟩ := c
  cases cs with
  | nil => exact Nat.zero_le _
  | cons c cs => exact Nat.le_of_succ_le_succ this

theorem fromRow_cons (B g : Nat) (d : Int) (ds : List Int) (k : Int) :
    fromRow B ⟨g, d :: ds, k⟩ = if d < 0 then up (k + low B ds) (-d) else 0 := rfl

theorem toRow_cons (B g : Nat) (d : Int) (ds : List Int) (k : Int) : toRow B ⟨g, d :: ds, k⟩ =
    if 0 < d then (-(k + low B ds) / d + 1).toNat else if d = 0 ∧ 0 < k + low B ds then 0 else B + 1 := rfl

/-- **The limits for the last unknown are exact**: each number between them satisfies the row. -/
theorem last_row {B x : Nat} {c : Con} (hc : c.cs.length ≤ 1) (h1 : fromRow B c ≤ x) (h2 : x < toRow B c) : c.holds [x] = true := by
  obtain ⟨g, cs, k⟩ := c
  match cs with
  | [] =>
    refine decide_eq_true ?_
    show 0 + k ≤ 0
    simp only [toRow] at h2
    split at h2 <;> omega
  | [d] =>
    refine decide_eq_true ?_
    show d * x + 0 + k ≤ 0
    rw [fromRow_cons, show low B [] = 0 from rfl] at h1
    rw [toRow_cons, show low B [] = 0 from rfl] at h2
    by_cases hd : 0 < d
    · rw [ite_eq_left hd] at h2
      have := (Int.le_ediv_iff_mul_le hd).mp (show (x : Int) ≤ -(k + 0) / d by omega)
      rw [Int.mul_comm] at this; omega
    · rw [ite_eq_right hd] at h2
      by_cases h0 : d = 0
      · subst h0
        rw [Int.zero_mul]
        by_cases hk : 0 < k + 0
        · rw [ite_eq_left ⟨rfl, hk⟩] at h2; omega
        · omega
      · rw [ite_eq_right (fun h => h0 h.1)] at h2
        rw [ite_eq_left (by omega)] at h1
        have hu := le_up_mul (s := k + 0) (m := -d) (by omega)
        have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h1) (show 0 ≤ -d by omega)
        rw [Int.neg_mul, Int.neg_mul] at this
        rw [Int.neg_mul] at hu; omega

theorem last_start {B x : Nat} : ∀ {gs : List Con}, (∀ c ∈ gs, c.cs.length ≤ 1) → start B gs ≤ x → x < stop B gs → Sol gs [x]
  | [], _, _, _ => fun _ h => nomatch h
  | c :: gs, h, h1, h2 => by
    have h1 := Nat.max_le.mp h1
    have h2 := Nat.lt_min.mp h2
    intro d hd
    cases hd with
    | head => exact last_row (h c (.head _)) h1.1 h2.1
    | tail _ hd => exact last_start (fun e he => h e (.tail _ he)) h1.2 h2.2 d hd

/-- **No point is tested and refused**: with one unknown left, a box pays for one number at most, and that is a solution. -/
theorem last_box {B left : Nat} {gs : List Con} (h : ∀ c ∈ gs, c.cs.length ≤ 1) :
    box B 1 gs left = if start B gs < stop B gs then (match left with | 0 => .spent | l + 1 => .found [start B gs] l) else .empty left := by
  unfold box
  split
  · rename_i hs
    obtain ⟨m, hm⟩ : ∃ m, stop B gs - start B gs = m + 1 := ⟨stop B gs - start B gs - 1, by omega⟩
    rw [hm]
    cases left with
    | zero => rfl
    | succ l =>
      have := put_sol.mpr (last_start h (Nat.le_refl _) hs)
      unfold walk box
      rw [ite_eq_left (List.all_eq_true.mpr this)]
  · rename_i hs
    rw [Nat.sub_eq_zero_of_le (Nat.not_lt.mp hs)]; rfl

/-! ## The ring -/

/-- **What a number above `A` costs a row**: if one of the next `n` numbers is above `A`, their sum is at least this much more than its least value in the box. -/
def extra (A : Nat) : (n : Nat) → List Int → Int
  | 0, _ | _, [] => 0
  | 1, c :: _ => if 0 < c then c * (A + 1 : Nat) else 0
  | n + 2, c :: cs => min (if 0 < c then c * (A + 1 : Nat) else 0) (extra A (n + 1) cs)

/-- A row for an unknown that stays within `A`, with `n` more after it. -/
def tight (A n : Nat) (c : Con) : Con := ⟨c.guard, c.cs, c.k + extra A n c.cs.tail⟩

/-- How many numbers up to `A` there are for an unknown with `n` more after it. If it is the last, there is none: all numbers would be within `A`. -/
def early (B A n : Nat) (hs : List Con) : Nat := if n = 0 then 0 else min (stop B hs) (A + 1) - start B hs

/-- One search and, where it ends without numbers, another one with the work that is left. -/
def goOn (r : Boxed) (f : Nat → Boxed) : Boxed :=
  match r with
  | .empty l => f l
  | r => r

/-- Where the numbers up to `A` for an unknown start and end, if one of the `n` after it is above `A`. It goes through the rows once, and builds none (`span_eq`). -/
def span (B A n : Nat) : List Con → Nat × Nat
  | [] => (0, min (B + 1) (A + 1))
  | c :: gs =>
    let (x, y) := span B A n gs
    match c.cs with
    | [] => if c.k ≤ 0 then (x, y) else (x, 0)
    | d :: ds =>
      let k := c.k + extra A n ds + low B ds
      if 0 < d then (x, min (-k / d + 1).toNat y)
      else if d < 0 then (max (up k (-d)) x, y)
      else if 0 < k then (x, 0) else (x, y)

/-- **The part of the box up to `B` that has a number above `A`**, in dictionary order: first the numbers up to `A` for the first unknown, where a later one must be
above `A`, and then those above `A`, where nothing is asked of the later ones. -/
def ring (B A : Nat) : (n : Nat) → List Con → (left : Nat) → Boxed
  | 0, _, left => .empty left
  | 1, gs, left => let x := max (start B gs) (A + 1); walk (box B 0) gs (stop B gs - x) x left
  | n + 2, gs, left =>
    let (x, y) := span B A (n + 1) gs
    goOn (walk (ring B A (n + 1)) gs (y - x) x left) fun l => let x := max (start B gs) (A + 1); walk (box B (n + 1)) gs (stop B gs - x) x l

theorem span_eq {B A n : Nat} : ∀ gs : List Con, span B A n gs = (start B (gs.map (tight A n)), min (stop B (gs.map (tight A n))) (A + 1))
  | [] => rfl
  | ⟨g, cs, k⟩ :: gs => by
    unfold span
    rw [span_eq gs]
    have he : extra A n [] = 0 := by cases n <;> rfl
    show _ = (max (fromRow B ⟨g, cs, k + extra A n cs.tail⟩) (start B (gs.map (tight A n))),
      min (min (toRow B ⟨g, cs, k + extra A n cs.tail⟩) (stop B (gs.map (tight A n)))) (A + 1))
    have hs := stop_le B (gs.map (tight A n))
    cases cs with
    | nil =>
      show (if k ≤ 0 then _ else _) = (max 0 _, min (min (if k + extra A n [] ≤ 0 then B + 1 else 0) _) _)
      rw [he, Int.add_zero, Nat.zero_max]
      by_cases h : k ≤ 0
      · rw [ite_eq_left h, ite_eq_left h, Nat.min_eq_right hs]
      · rw [ite_eq_right h, ite_eq_right h, Nat.zero_min, Nat.zero_min]
    | cons d ds =>
      show (if 0 < d then _ else _) = (max (fromRow B ⟨g, d :: ds, k + extra A n ds⟩) _, min (min (toRow B ⟨g, d :: ds, k + extra A n ds⟩) _) _)
      rw [fromRow_cons, toRow_cons]
      by_cases h1 : 0 < d
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), Nat.zero_max, Nat.min_assoc]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : d < 0
        · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (fun h => by omega), Nat.min_eq_right hs]
        · rw [ite_eq_right h2, ite_eq_right h2, Nat.zero_max]
          by_cases h3 : 0 < k + extra A n ds + low B ds
          · rw [ite_eq_left h3, ite_eq_left ⟨by omega, h3⟩, Nat.zero_min, Nat.zero_min]
          · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.2), Nat.min_eq_right hs]

/-- One form for every number of unknowns. -/
theorem ring_succ (B A n : Nat) (gs : List Con) (left : Nat) : ring B A (n + 1) gs left =
    goOn (walk (ring B A n) gs (early B A n (gs.map (tight A n))) (start B (gs.map (tight A n))) left)
      (walk (box B n) gs (stop B gs - max (start B gs) (A + 1)) (max (start B gs) (A + 1))) := by
  cases n with
  | zero => rfl
  | succ n =>
    show (match span B A (n + 1) gs with | (x, y) => goOn (walk (ring B A (n + 1)) gs (y - x) x left) _) = _
    rw [span_eq]
    rfl

/-- The boxes in their order, each without what the one before it has cleared. -/
def sweepNew (n : Nat) (gs : List Con) : (sides : List Nat) → (cleared : Option Nat) → (left : Nat) → Swept
  | [], cleared, left => .missed cleared left
  | B :: Bs, cleared, left =>
    match cleared.elim (box B n gs left) (ring B · n gs left) with
    | .found y l => .found B y l
    | .empty l => sweepNew n gs Bs (some B) l
    | .spent => .spent cleared B

/-! ### Its limits lose nothing -/

/-- Some number is above `A`. -/
def Fresh (A : Nat) (y : List Nat) : Prop := ∃ x ∈ y, A < x

theorem fresh_or {A : Nat} (y : List Nat) : Fresh A y ∨ Within A y := by
  by_cases h : ∃ x ∈ y, A < x
  · exact .inl h
  · exact .inr fun x hx => Nat.not_lt.mp fun hl => h ⟨x, hx, hl⟩

theorem fresh_tail {A x : Nat} {y : List Nat} (h : Fresh A (x :: y)) (hx : x ≤ A) : Fresh A y := by
  obtain ⟨z, hz, h⟩ := h
  cases hz with
  | head => exact absurd h (Nat.not_lt.mpr hx)
  | tail _ hz => exact ⟨z, hz, h⟩

theorem extra_nonneg (A : Nat) : ∀ (n : Nat) (cs : List Int), 0 ≤ extra A n cs
  | 0, _ => Int.le_refl 0
  | _ + 1, [] => Int.le_refl 0
  | 1, c :: _ => by
    unfold extra
    split
    · exact Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    · exact Int.le_refl 0
  | n + 2, c :: cs => by
    unfold extra
    refine Int.le_min.mpr ⟨?_, extra_nonneg A (n + 1) cs⟩
    split
    · exact Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    · exact Int.le_refl 0

/-- One product, for a number above `A` and for any. -/
theorem head_le {A B x : Nat} (c : Int) (hx : x ≤ B) : (if c < 0 then c * B else 0) ≤ c * (x : Int) ∧
    (A < x → (if c < 0 then c * B else 0) + (if 0 < c then c * (A + 1 : Nat) else 0) ≤ c * (x : Int)) := by
  have hx : (x : Int) ≤ B := Int.ofNat_le.mpr hx
  by_cases h : c < 0
  · have := Int.mul_le_mul_of_nonpos_left (show c ≤ 0 by omega) hx
    rw [ite_eq_left h, ite_eq_right (by omega)]
    exact ⟨this, fun _ => by omega⟩
  · rw [ite_eq_right h]
    refine ⟨Int.mul_nonneg (by omega) (Int.natCast_nonneg x), fun ha => ?_⟩
    split
    · have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.succ_le_of_lt ha)) (show 0 ≤ c by omega)
      rw [Int.zero_add]; exact this
    · have := Int.mul_nonneg (show 0 ≤ c by omega) (Int.natCast_nonneg x)
      omega

/-- **The sum with a number above `A`.** -/
theorem extra_le {A B : Nat} : ∀ {n : Nat} {cs : List Int} {y : List Nat}, y.length = n → Within B y → Fresh A y →
    low B cs + extra A n cs ≤ dot cs y
  | 0, _, [], _, _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | n + 1, [], _ :: _, _, _, _ => by unfold low extra dot; exact Int.le_refl 0
  | 1, c :: cs, [x], _, hy, h => by
    obtain ⟨z, hz, h⟩ := h
    cases hz with
    | tail _ hz => cases hz
    | head =>
      have h1 := (head_le c (hy x (.head _))).2 h
      have h2 := low_nonpos B cs
      have h3 : dot cs [] = 0 := by cases cs <;> rfl
      unfold low extra dot
      rw [h3]; omega
  | n + 2, c :: cs, x :: y, hl, hy, h => by
    have hw : Within B y := fun z hz => hy z (.tail _ hz)
    have h0 := head_le (A := A) c (hy x (.head _))
    unfold low extra dot
    by_cases hx : A < x
    · have h1 := h0.2 hx
      have h2 := low_le (cs := cs) hw
      have h3 := Int.min_le_left (if 0 < c then c * (A + 1 : Nat) else 0) (extra A (n + 1) cs)
      omega
    · have h1 := extra_le (cs := cs) (Nat.succ.inj hl) hw (fresh_tail h (Nat.not_lt.mp hx))
      have h3 := Int.min_le_right (if 0 < c then c * (A + 1 : Nat) else 0) (extra A (n + 1) cs)
      omega

theorem tight_row {A B n x : Nat} {c : Con} {y : List Nat} (hl : y.length = n) (hx : x ≤ B) (hy : Within B y) (hf : Fresh A y)
    (h : c.holds (x :: y) = true) : fromRow B (tight A n c) ≤ x ∧ x < toRow B (tight A n c) := by
  obtain ⟨g, cs, k⟩ := c
  cases cs with
  | nil =>
    have h : 0 + k ≤ 0 := of_decide_eq_true h
    have he : extra A n [] = 0 := by cases n <;> rfl
    refine ⟨Nat.zero_le _, ?_⟩
    show x < if k + extra A n [] ≤ 0 then B + 1 else 0
    rw [he, ite_eq_left (by omega)]; omega
  | cons d ds =>
    have hs := extra_le (cs := ds) hl hy hf
    have h : d * x + dot ds y + k ≤ 0 := of_decide_eq_true h
    show fromRow B ⟨g, d :: ds, k + extra A n ds⟩ ≤ x ∧ x < toRow B ⟨g, d :: ds, k + extra A n ds⟩
    rw [fromRow_cons, toRow_cons]
    constructor
    · split
      · have := up_le (s := k + extra A n ds + low B ds) (m := -d) (d := x) (by omega) (by omega) (by rw [Int.neg_mul]; omega)
        omega
      · exact Nat.zero_le _
    · split
      · rename_i hd
        have : (x : Int) ≤ -(k + extra A n ds + low B ds) / d := (Int.le_ediv_iff_mul_le hd).mpr (by rw [Int.mul_comm]; omega)
        omega
      · by_cases hd : d = 0 ∧ 0 < k + extra A n ds + low B ds
        · rw [hd.1, Int.zero_mul] at h; omega
        · rw [ite_eq_right hd]; omega

/-- **The narrower limits keep every solution that has a later number above `A`.** -/
theorem tight_limits {A B n x : Nat} {y : List Nat} (hl : y.length = n) (hx : x ≤ B) (hy : Within B y) (hf : Fresh A y) :
    ∀ {gs : List Con}, Sol gs (x :: y) → start B (gs.map (tight A n)) ≤ x ∧ x < stop B (gs.map (tight A n))
  | [], _ => ⟨Nat.zero_le _, Nat.lt_succ_of_le hx⟩
  | c :: _, h => by
    have h1 := tight_row hl hx hy hf (h c (.head _))
    have h2 := tight_limits hl hx hy hf fun d hd => h d (.tail _ hd)
    exact ⟨Nat.max_le.mpr ⟨h1.1, h2.1⟩, Nat.lt_min.mpr ⟨h1.2, h2.2⟩⟩

theorem early_limits {A B n x : Nat} {gs : List Con} {y : List Nat} (hl : y.length = n) (hx : x ≤ B) (hy : Within B y) (hf : Fresh A y)
    (h : Sol gs (x :: y)) (ha : x ≤ A) :
    start B (gs.map (tight A n)) ≤ x ∧ x < start B (gs.map (tight A n)) + early B A n (gs.map (tight A n)) := by
  have h1 := tight_limits hl hx hy hf h
  have h2 : n ≠ 0 := by
    intro e
    subst e
    obtain ⟨_, hf, _⟩ := hf
    rw [List.length_eq_zero_iff.mp hl] at hf; cases hf
  unfold early
  rw [ite_eq_right h2]
  exact ⟨h1.1, by omega⟩

/-! ## Not more work, and the same reply -/

/-- **What the new search owes the old one**: where the old one ends, the new one ends with the same reply and at least as much work left. -/
def Kept : Boxed → Boxed → Prop
  | .spent, _ => True
  | .found y l, .found z k => y = z ∧ l ≤ k
  | .empty l, .empty k => l ≤ k
  | _, _ => False

/-- A search leaves no more than it was given. -/
def Uses (left : Nat) : Boxed → Prop
  | .found _ l | .empty l => l ≤ left
  | .spent => True

theorem Uses.mono {l k : Nat} (h : l ≤ k) : ∀ {r : Boxed}, Uses l r → Uses k r
  | .found .., h' | .empty _, h' => Nat.le_trans h' h
  | .spent, _ => trivial

theorem walk_uses {next : List Con → Nat → Boxed} (hn : ∀ gs l, Uses l (next gs l)) {gs : List Con} :
    ∀ {count x left : Nat}, Uses left (walk next gs count x left)
  | 0, _, _ => Nat.le_refl _
  | _ + 1, _, 0 => trivial
  | count + 1, x, left + 1 => by
    have h := hn (gs.map (put x)) left
    unfold walk
    cases hr : next (gs.map (put x)) left with
    | spent => trivial
    | found y l => rw [hr] at h; exact Nat.le_succ_of_le h
    | empty l => rw [hr] at h; exact (walk_uses hn).mono (Nat.le_succ_of_le h)

theorem box_uses (B : Nat) : ∀ (n : Nat) (gs : List Con) (left : Nat), Uses left (box B n gs left)
  | 0, gs, left => by unfold box; split <;> exact Nat.le_refl _
  | n + 1, gs, left => walk_uses (box_uses B n)

/-- **Numbers may be left out where the old search finds nothing.** The new walk stays inside the old one. -/
theorem walk_kept {next next' : List Con → Nat → Boxed} (hu : ∀ gs l, Uses l (next gs l)) {gs : List Con} :
    ∀ {count x count' x' l l' : Nat}, l ≤ l' → (0 < count' → x ≤ x' ∧ x' + count' ≤ x + count) →
      (∀ z, x' ≤ z → z < x' + count' → ∀ l l', l ≤ l' → Kept (next (gs.map (put z)) l) (next' (gs.map (put z)) l')) →
      (∀ z, x ≤ z → z < x + count → ¬ (x' ≤ z ∧ z < x' + count') → ∀ l y k, next (gs.map (put z)) l ≠ .found y k) →
      Kept (walk next gs count x l) (walk next' gs count' x' l')
  | 0, x, count', x', l, l', hl, hr, _, _ => by
    cases count' with
    | zero => exact hl
    | succ c => have := hr (Nat.succ_pos _); exfalso; omega
  | count + 1, x, count', x', 0, l', _, _, _, _ => trivial
  | count + 1, x, count', x', l + 1, l', hl, hr, hk, hs => by
    have hu' := hu (gs.map (put x)) l
    by_cases hx : x' ≤ x ∧ x < x' + count'
    · -- both walks take this number
      have := hr (by omega)
      have hx' : x' = x := by omega
      subst hx'
      cases count' with
      | zero => exfalso; omega
      | succ c =>
        cases l' with
        | zero => exfalso; omega
        | succ l' =>
          have h := hk x' (Nat.le_refl _) (by omega) l l' (Nat.le_of_succ_le_succ hl)
          unfold walk
          cases h1 : next (gs.map (put x')) l with
          | spent => trivial
          | found y k =>
            rw [h1] at h
            cases h2 : next' (gs.map (put x')) l' with
            | found z k' => rw [h2] at h; exact ⟨congrArg _ h.1, h.2⟩
            | empty | spent => rw [h2] at h; exact h.elim
          | empty k =>
            rw [h1] at h
            cases h2 : next' (gs.map (put x')) l' with
            | found | spent => rw [h2] at h; exact h.elim
            | empty k' =>
              rw [h2] at h
              exact walk_kept hu h (fun _ => ⟨Nat.le_refl _, by omega⟩) (fun z hz hz' => hk z (by omega) (by omega)) fun z hz hz' hn =>
                hs z (by omega) (by omega) fun h => hn ⟨hz, by omega⟩
    · -- the old one alone
      have h := hs x (Nat.le_refl _) (by omega) hx l
      conv => lhs; unfold walk
      cases h1 : next (gs.map (put x)) l with
      | spent => trivial
      | found y k => exact absurd h1 (h y k)
      | empty k =>
        rw [h1] at hu'
        exact walk_kept hu (Nat.le_trans hu' (Nat.le_of_succ_le hl)) (fun h => by
          have := hr h
          have h0 : x' ≠ x := fun e => hx ⟨by omega, by omega⟩
          exact ⟨by omega, by omega⟩) hk fun z hz hz' => hs z (by omega) (by omega)

/-- More work changes no reply. -/
theorem box_more (B : Nat) : ∀ (n : Nat) (gs : List Con) {l l' : Nat}, l ≤ l' → Kept (box B n gs l) (box B n gs l')
  | 0, gs, l, l', h => by
    unfold box
    split
    · exact ⟨rfl, h⟩
    · exact h
  | n + 1, gs, l, l', h => walk_kept (box_uses B n) h (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun z _ _ _ _ => box_more B n _)
      fun _ hz hz' hn => absurd ⟨hz, hz'⟩ hn

theorem walk_add (next : List Con → Nat → Boxed) (gs : List Con) : ∀ (a b x left : Nat),
    walk next gs (a + b) x left = goOn (walk next gs a x left) (walk next gs b (x + a))
  | 0, b, x, left => by rw [Nat.zero_add]; rfl
  | a + 1, b, x, 0 => by rw [Nat.add_right_comm]; rfl
  | a + 1, b, x, left + 1 => by
    rw [Nat.add_right_comm]
    unfold walk
    cases next (gs.map (put x)) left with
    | spent | found => rfl
    | empty l => dsimp only; rw [walk_add next gs a b (x + 1) l, Nat.add_right_comm x 1 a]; rfl

theorem walk_zero {next : List Con → Nat → Boxed} {gs : List Con} {c x x' l : Nat} (h : 0 < c → x = x') : walk next gs c x l = walk next gs c x' l := by
  cases c with
  | zero => rfl
  | succ c => rw [h (Nat.succ_pos _)]

/-- Two parts in turn keep the reply if each of them does. -/
theorem kept_then {r s : Boxed} {f g : Nat → Boxed} (h : Kept r s) (hf : ∀ {l k}, l ≤ k → Kept (f l) (g k)) :
    Kept (goOn r f) (goOn s g) := by
  cases r with
  | spent => trivial
  | found y l =>
    cases s with
    | found z k => exact h
    | empty | spent => exact h.elim
  | empty l =>
    cases s with
    | empty k => exact hf h
    | found | spent => exact h.elim

/-- What a box finds is a solution in it. -/
theorem box_found {B n l k : Nat} {gs : List Con} {y : List Nat} (h : box B n gs l = .found y k) : y.length = n ∧ Within B y ∧ Sol gs y := by
  have := box_says B n gs l
  rw [h] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- A box without a solution up to `A`. -/
def Cleared (A n : Nat) (gs : List Con) : Prop := ∀ z : List Nat, z.length = n → Within A z → ¬ Sol gs z

theorem Cleared.put {A n x : Nat} {gs : List Con} (h : Cleared A (n + 1) gs) (hx : x ≤ A) : Cleared A n (gs.map (put x)) := by
  intro z hl hz hs
  refine h (x :: z) (congrArg (· + 1) hl) (fun u hu => ?_) (put_sol.mp hs)
  cases hu with
  | head => exact hx
  | tail _ hu => exact hz u hu

theorem up_to {A s x z : Nat} (h : x ≤ z) (h' : z < x + (min s (A + 1) - x)) : z < s ∧ z ≤ A := ⟨by omega, by omega⟩

/-- **The ring in place of the box**: if nothing up to `A` is a solution, the ring replies what the box replies, and pays no more. -/
theorem ring_kept (B A : Nat) : ∀ (n : Nat) {gs : List Con}, Cleared A n gs → ∀ {l l' : Nat}, l ≤ l' → Kept (box B n gs l) (ring B A n gs l')
  | 0, gs, hc, l, l', h => by
    unfold box
    split
    · rename_i hs
      exact absurd (List.all_eq_true.mp hs) (hc [] rfl fun _ h => nomatch h)
    · exact h
  | n + 1, gs, hc, l, l', h => by
    -- the box in two parts, at `A`
    have hs := stop_le B gs
    have hb : box B (n + 1) gs l = goOn (walk (box B n) gs (min (stop B gs) (A + 1) - start B gs) (start B gs) l)
        (walk (box B n) gs (stop B gs - max (start B gs) (A + 1)) (max (start B gs) (A + 1))) := by
      have h1 : stop B gs - start B gs = (min (stop B gs) (A + 1) - start B gs) + (stop B gs - max (start B gs) (A + 1)) := by omega
      unfold box
      rw [h1, walk_add]
      cases walk (box B n) gs (min (stop B gs) (A + 1) - start B gs) (start B gs) l with
      | spent | found => rfl
      | empty k => exact walk_zero fun h => by omega
    -- a solution there with its first number up to `A` is within the narrower limits
    have key : ∀ {z : Nat} {y : List Nat}, z ≤ A → z ≤ B → y.length = n → Within B y → Sol gs (z :: y) →
        start B (gs.map (tight A n)) ≤ z ∧ z < start B (gs.map (tight A n)) + early B A n (gs.map (tight A n)) := by
      intro z y hz hzB hl hy hs
      have hf : Fresh A y := (fresh_or y).elim id fun hw => absurd hs (hc _ (congrArg (· + 1) hl) fun u hu => by
        cases hu with
        | head => exact hz
        | tail _ hu => exact hw u hu)
      exact early_limits hl hzB hy hf hs hz
    have h1 : Kept (walk (box B n) gs (min (stop B gs) (A + 1) - start B gs) (start B gs) l)
        (walk (ring B A n) gs (early B A n (gs.map (tight A n))) (start B (gs.map (tight A n))) l') := by
      refine walk_kept (box_uses B n) h (fun hp => ?_) (fun z hz hz' l l' hl => ?_) fun z hz hz' hn l y k hf => ?_
      · have := tight_le (A := A) (B := B) (n := n) gs
        unfold early at hp ⊢
        split at hp
        · exact absurd hp (Nat.lt_irrefl 0)
        · rename_i h0; rw [ite_eq_right h0]; exact ⟨this.1, by omega⟩
      · refine ring_kept B A n (hc.put ?_) hl
        unfold early at hz'
        split at hz' <;> omega
      · obtain ⟨h1, h2, h3⟩ := box_found hf
        have ⟨h4, h5⟩ := up_to hz hz'
        exact hn (key h5 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h4 hs)) h1 h2 (put_sol.mp h3))
    rw [hb, ring_succ]
    exact kept_then h1 fun hk => walk_kept (box_uses B n) hk (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun z _ _ _ _ => box_more B n _)
      fun _ hz hz' hn => absurd ⟨hz, hz'⟩ hn
where
  /-- The narrower limits are inside the old ones. -/
  tight_le {A B n : Nat} : ∀ gs : List Con, start B gs ≤ start B (gs.map (tight A n)) ∧ stop B (gs.map (tight A n)) ≤ stop B gs
    | [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
    | c :: gs => by
      have ih := tight_le (A := A) (B := B) (n := n) gs
      have h : fromRow B c ≤ fromRow B (tight A n c) ∧ toRow B (tight A n c) ≤ toRow B c := by
        obtain ⟨g, cs, k⟩ := c
        have he := extra_nonneg A n cs.tail
        cases cs with
        | nil => 
          refine ⟨Nat.le_refl _, ?_⟩
          show (if k + extra A n [].tail ≤ 0 then B + 1 else 0) ≤ if k ≤ 0 then B + 1 else 0
          by_cases h : k ≤ 0
          · rw [ite_eq_left h]; split <;> omega
          · rw [ite_eq_right h, ite_eq_right (by omega)]; exact Nat.le_refl _
        | cons d ds =>
          have he : 0 ≤ extra A n ds := he
          show fromRow B ⟨g, d :: ds, k⟩ ≤ fromRow B ⟨g, d :: ds, k + extra A n ds⟩ ∧ toRow B ⟨g, d :: ds, k + extra A n ds⟩ ≤ toRow B ⟨g, d :: ds, k⟩
          rw [fromRow_cons, fromRow_cons, toRow_cons, toRow_cons]
          constructor
          · split
            · exact up_mono (by omega) (by omega)
            · exact Nat.le_refl _
          · split
            · rename_i hd
              have := Int.ediv_le_ediv hd (show -(k + extra A n ds + low B ds) ≤ -(k + low B ds) by omega)
              omega
            · by_cases h : d = 0 ∧ 0 < k + low B ds
              · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩]; exact Nat.le_refl _
              · rw [ite_eq_right h]; split <;> omega
      exact ⟨Nat.max_le.mpr ⟨Nat.le_trans h.1 (Nat.le_max_left ..), Nat.le_trans ih.1 (Nat.le_max_right ..)⟩,
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) h.2, Nat.le_trans (Nat.min_le_right ..) ih.2⟩⟩

/-! ### And no other reply -/

/-- The units that are enough for a box, whatever the rows are. -/
def enough (B : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (B + 1) * (enough B n + 1)

/-- A reply within `w` units. -/
def Ends (left w : Nat) : Boxed → Prop
  | .found _ l | .empty l => left ≤ l + w
  | .spent => False

theorem walk_ends {next : List Con → Nat → Boxed} {w : Nat} (hn : ∀ gs l, w ≤ l → Ends l w (next gs l)) {gs : List Con} :
    ∀ {count x left : Nat}, count * (w + 1) ≤ left → Ends left (count * (w + 1)) (walk next gs count x left)
  | 0, _, left, _ => Nat.le_add_right _ _
  | count + 1, x, 0, h => by rw [Nat.succ_mul] at h; exfalso; omega
  | count + 1, x, left + 1, h => by
    rw [Nat.succ_mul] at h ⊢
    have h1 := hn (gs.map (put x)) left (by omega)
    unfold walk
    cases hr : next (gs.map (put x)) left with
    | spent => rw [hr] at h1; exact h1.elim
    | found y l => rw [hr] at h1; show _ ≤ _; have h1 : left ≤ l + w := h1; omega
    | empty l =>
      rw [hr] at h1
      have h1 : left ≤ l + w := h1
      have h2 := walk_ends hn (gs := gs) (count := count) (x := x + 1) (left := l) (by omega)
      dsimp only
      cases hs : walk next gs count (x + 1) l with
      | spent => rw [hs] at h2; exact h2.elim
      | found _ k | empty k => rw [hs] at h2; show _ ≤ _; have h2 : l ≤ k + _ := h2; omega

theorem box_ends (B : Nat) : ∀ (n : Nat) (gs : List Con) (left : Nat), enough B n ≤ left → Ends left (enough B n) (box B n gs left)
  | 0, gs, left, _ => by unfold box; split <;> exact Nat.le_refl _
  | n + 1, gs, left, h => by
    have hc : (stop B gs - start B gs) * (enough B n + 1) ≤ enough B (n + 1) := Nat.mul_le_mul_right _ (by have := stop_le B gs; omega)
    have h1 := walk_ends (box_ends B n) (gs := gs) (x := start B gs) (Nat.le_trans hc h)
    unfold box
    cases hr : walk (box B n) gs (stop B gs - start B gs) (start B gs) left with
    | spent => rw [hr] at h1; exact h1.elim
    | found _ k | empty k => rw [hr] at h1; exact Nat.le_trans h1 (Nat.add_le_add_left hc k)

theorem ring_uses (B A : Nat) : ∀ (n : Nat) (gs : List Con) (left : Nat), Uses left (ring B A n gs left)
  | 0, _, _ => Nat.le_refl _
  | n + 1, gs, left => by
    have h := walk_uses (ring_uses B A n) (gs := gs) (count := early B A n (gs.map (tight A n))) (x := start B (gs.map (tight A n))) (left := left)
    rw [ring_succ]
    cases hr : walk (ring B A n) gs (early B A n (gs.map (tight A n))) (start B (gs.map (tight A n))) left with
    | empty l => rw [hr] at h; exact (walk_uses (box_uses B n)).mono h
    | found | spent => rw [hr] at h; exact h

theorem ring_more (B A : Nat) : ∀ (n : Nat) (gs : List Con) {l l' : Nat}, l ≤ l' → Kept (ring B A n gs l) (ring B A n gs l')
  | 0, _, _, _, h => h
  | n + 1, gs, l, l', h => by
    have h1 := walk_kept (gs := gs) (count := early B A n (gs.map (tight A n))) (x := start B (gs.map (tight A n))) (ring_uses B A n) h
      (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun z _ _ _ _ => ring_more B A n _) fun _ hz hz' hn => absurd ⟨hz, hz'⟩ hn
    rw [ring_succ, ring_succ]
    exact kept_then h1 fun hk => walk_kept (box_uses B n) hk (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun z _ _ _ _ => box_more B n _)
      fun _ hz hz' hn => absurd ⟨hz, hz'⟩ hn

/-- The claims of a reply don't depend on the work that is left. -/
theorem says_kept {B n : Nat} {gs : List Con} : ∀ {r s : Boxed}, Kept r s → s ≠ .spent → r ≠ .spent → (Says B n gs s ↔ Says B n gs r)
  | .spent, _, _, _, h => absurd rfl h
  | _, .spent, _, h, _ => absurd rfl h
  | .found _ _, .found _ _, h, _, _ => by rw [h.1]; exact Iff.rfl
  | .empty _, .empty _, _, _, _ => Iff.rfl

/-- **The ring says what the box says**, with any work: a solution is the first one of the whole box in dictionary order, and "empty" is about the whole box. -/
theorem ring_says (B A n : Nat) {gs : List Con} (hc : Cleared A n gs) (left : Nat) : Says B n gs (ring B A n gs left) := by
  by_cases hs : ring B A n gs left = .spent
  · rw [hs]; trivial
  · -- with enough work for both
    have h1 := ring_kept B A n hc (Nat.le_refl (left + enough B n))
    have h2 := ring_more B A n gs (Nat.le_add_right left (enough B n))
    have h3 := box_ends B n gs (left + enough B n) (Nat.le_add_left _ _)
    have hb : box B n gs (left + enough B n) ≠ .spent := fun h => by rw [h] at h3; exact h3
    have hr : ring B A n gs (left + enough B n) ≠ .spent := fun h => by
      rw [h] at h1
      cases h4 : box B n gs (left + enough B n) with
      | spent => exact hb h4
      | found | empty => rw [h4] at h1; exact h1
    exact (says_kept h2 hr hs).mp ((says_kept h1 hr hb).mpr (box_says B n gs _))

/-! ## All boxes in turn -/

theorem next_says {n B : Nat} {gs : List Con} {c : Option Nat} (hc : Clear n gs c) (left : Nat) :
    Says B n gs (c.elim (box B n gs left) (ring B · n gs left)) := by
  cases c with
  | none => exact box_says B n gs left
  | some A => exact ring_says B A n (hc A rfl) left

/-- **The new sweep may claim what the old one may.** -/
theorem sweepNew_says {n : Nat} {gs : List Con} : ∀ {sides : List Nat} {c : Option Nat} {left : Nat}, Clear n gs c → (sweepNew n gs sides c left).Says n gs
  | [], _, _, h => h
  | B :: Bs, c, left, h => by
    have hb := next_says (B := B) h left
    unfold sweepNew
    cases hr : c.elim (box B n gs left) (ring B · n gs left) with
    | found y l => rw [hr] at hb; exact hb
    | spent => exact h
    | empty l =>
      rw [hr] at hb
      exact sweepNew_says fun B' hB => by cases hB; exact hb

/-- As `Kept`, for a sweep. -/
def KeptAll : Swept → Swept → Prop
  | .spent .., _ => True
  | .found B y l, .found C z k => B = C ∧ y = z ∧ l ≤ k
  | .missed c l, .missed d k => c = d ∧ l ≤ k
  | _, _ => False

/-- **Where the old sweep ends, the new one ends with the same reply and no more work**, for any sides in any order. -/
theorem sweepNew_kept {n : Nat} {gs : List Con} : ∀ {sides : List Nat} {c : Option Nat} {l l' : Nat}, Clear n gs c → l ≤ l' →
    KeptAll (sweep n gs sides c l) (sweepNew n gs sides c l')
  | [], _, _, _, _, h => ⟨rfl, h⟩
  | B :: Bs, c, l, l', hc, h => by
    have hk : Kept (box B n gs l) (c.elim (box B n gs l') (ring B · n gs l')) := by
      cases c with
      | none => exact box_more B n gs h
      | some A => exact ring_kept B A n (hc A rfl) h
    have hs := box_says B n gs l
    unfold sweep sweepNew
    cases h1 : box B n gs l with
    | spent => trivial
    | found y k =>
      rw [h1] at hk
      cases h2 : c.elim (box B n gs l') (ring B · n gs l') with
      | found z k' => rw [h2] at hk; exact ⟨rfl, hk⟩
      | empty | spent => rw [h2] at hk; exact hk.elim
    | empty k =>
      rw [h1] at hk hs
      cases h2 : c.elim (box B n gs l') (ring B · n gs l') with
      | found | spent => rw [h2] at hk; exact hk.elim
      | empty k' =>
        rw [h2] at hk
        exact sweepNew_kept (fun B' hB => by cases hB; exact hs) hk

/-- **Step M40's search with the new boxes.** -/
def boxesNew (sides : List Nat) (work : Nat) : Proposer := fun n gs =>
  match sweepNew n gs sides none work with
  | .found _ y left => (.numbers y, { tried := work - left })
  | .missed _ left => (.ended, { tried := work - left })
  | .spent .. => (.spent, { tried := work })

/-- **With the same allowance, no answer changes and none is lost**: unless the old search runs out of work, the proposals are equal. -/
theorem boxesNew_same {sides : List Nat} {work n : Nat} {gs : List Con} (h : (boxes sides work n gs).1 ≠ .spent) :
    (boxesNew sides work n gs).1 = (boxes sides work n gs).1 ∧ (boxesNew sides work n gs).2.tried ≤ (boxes sides work n gs).2.tried := by
  have hk := sweepNew_kept (n := n) (gs := gs) (sides := sides) (c := none) (fun _ h => nomatch h) (Nat.le_refl work)
  unfold boxes at h ⊢
  unfold boxesNew
  cases h1 : sweep n gs sides none work with
  | spent => rw [h1] at h; exact absurd rfl h
  | found B y l =>
    rw [h1] at hk
    cases h2 : sweepNew n gs sides none work with
    | found C z k => rw [h2] at hk; exact ⟨congrArg Proposal.numbers hk.2.1.symm, Nat.sub_le_sub_left hk.2.2 _⟩
    | missed | spent => rw [h2] at hk; exact hk.elim
  | missed c l =>
    rw [h1] at hk
    cases h2 : sweepNew n gs sides none work with
    | missed d k => rw [h2] at hk; exact ⟨rfl, Nat.sub_le_sub_left hk.2 _⟩
    | found | spent => rw [h2] at hk; exact hk.elim

theorem boxesNew_work (sides : List Nat) (work n : Nat) (gs : List Con) :
    (boxesNew sides work n gs).2.tried ≤ work ∧ (boxesNew sides work n gs).2.steps = 0 := by
  unfold boxesNew
  split <;> exact ⟨by first | exact Nat.sub_le _ _ | exact Nat.le_refl _, rfl⟩

/-- **Never more work**, also where the old search runs out. So `dive` has at least as much of the budget after it. -/
theorem boxesNew_less (sides : List Nat) (work n : Nat) (gs : List Con) : (boxesNew sides work n gs).2.tried ≤ (boxes sides work n gs).2.tried := by
  by_cases h : (boxes sides work n gs).1 = .spent
  · have : (boxes sides work n gs).2.tried = work := by
      unfold boxes at h ⊢
      split at h
      · cases h
      · cases h
      · rfl
    rw [this]; exact (boxesNew_work sides work n gs).1
  · exact (boxesNew_same h).2

/-! ## The plans of step M62 -/

/-- Step M62's plans, with any search in the place of its boxes. -/
def followBy (search : Nat → Proposer) (b : Budget) (left : Nat) (plan : Plan) (n : Nat) (gs : List Con) : Run :=
  match plan with
  | .boxes tried => pair (search (min tried left) n gs) .boxes .dive fun w => dive b.splits ((left - w.tried) / b.rate) n gs
  | .dive steps => pair (dive b.splits (min steps (left / b.rate)) n gs) .dive .boxes fun w => search (left - b.rate * w.steps) n gs

theorem followBy_boxes (b : Budget) (sides : List Nat) (left : Nat) (plan : Plan) (n : Nat) (gs : List Con) :
    followBy (boxes sides) b left plan n gs = follow b sides left plan n gs := by cases plan <;> rfl

/-- **The plans with the new boxes.** -/
def followNew (b : Budget) (sides : List Nat) : (left : Nat) → Plan → (n : Nat) → List Con → Run := followBy (boxesNew sides) b

def proposer (b : Budget) (sides : List Nat) (plan : Plan) : Proposer := fun n gs => let r := followNew b sides b.total plan n gs; (r.proposal, r.effort)

/-- **One budget for everything**, a first search in vain included. -/
theorem followNew_cost (b : Budget) (sides : List Nat) (left : Nat) (plan : Plan) (n : Nat) (gs : List Con) :
    b.cost (followNew b sides left plan n gs).effort ≤ left := by
  have cost (work : Nat) : b.cost (boxesNew sides work n gs).2 = (boxesNew sides work n gs).2.tried := by
    unfold Budget.cost; rw [(boxesNew_work sides work n gs).2]; rfl
  cases plan with
  | boxes tried =>
    have h1 := Nat.le_trans (boxesNew_work sides (min tried left) n gs).1 (Nat.min_le_right ..)
    refine pair_cost (by rw [cost]; exact h1) ?_
    rw [cost]
    have ⟨h3, h4⟩ := dive_work b.splits ((left - (boxesNew sides (min tried left) n gs).2.tried) / b.rate) n gs
    have h5 := Nat.mul_le_mul_left b.rate h3
    have h6 := Nat.mul_div_le (left - (boxesNew sides (min tried left) n gs).2.tried) b.rate
    show _ + (_ + b.rate * _) ≤ _
    rw [h4]
    omega
  | dive steps =>
    have ⟨h1, h2⟩ := dive_work b.splits (min steps (left / b.rate)) n gs
    have h1 := Nat.le_trans (Nat.mul_le_mul_left b.rate (Nat.le_trans h1 (Nat.min_le_right ..))) (Nat.mul_div_le left b.rate)
    have hc : b.cost (dive b.splits (min steps (left / b.rate)) n gs).2 = b.rate * (dive b.splits (min steps (left / b.rate)) n gs).2.steps := by
      unfold Budget.cost; rw [h2, Nat.zero_add]
    refine pair_cost (hc ▸ h1) ?_
    rw [hc]
    show _ + b.cost (boxesNew sides (left - b.rate * (dive b.splits (min steps (left / b.rate)) n gs).2.steps) n gs).2 ≤ _
    rw [cost]
    have h3 := (boxesNew_work sides (left - b.rate * (dive b.splits (min steps (left / b.rate)) n gs).2.steps) n gs).1
    omega

/-- **What the old prefix finds, the new one finds**: the same numbers, `dive` isn't started, and no more work. -/
theorem followNew_first {b : Budget} {sides : List Nat} {left tried n : Nat} {gs : List Con} {y : List Nat} {w : Effort}
    (h : boxes sides (min tried left) n gs = (.numbers y, w)) :
    ∃ w', followNew b sides left (.boxes tried) n gs = ⟨.numbers y, some .boxes, w', {}⟩ ∧ w'.tried ≤ w.tried := by
  have hs := boxesNew_same (sides := sides) (work := min tried left) (n := n) (gs := gs) (by rw [h]; exact fun h => nomatch h)
  rw [h] at hs
  unfold followNew followBy
  cases h1 : boxesNew sides (min tried left) n gs with
  | mk p w' => rw [h1] at hs; obtain ⟨h2, h3⟩ := hs; cases h2; exact ⟨w', by show pair (boxesNew sides (min tried left) n gs) _ _ _ = _; rw [h1]; rfl, h3⟩

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The numbers are checked on the original term**, as in step M40. -/
theorem followNew_sound {b : Budget} {sides : List Nat} {plan : Plan} (h : (recoverAny (proposer b sides plan) ρ e).isFound = true) :
    ∃ v, Total v ∧ Derives ρ e v := recoverAny_sound h

/-- **A request without a result is never answered.** -/
theorem followNew_excl {b : Budget} {sides : List Nat} {plan : Plan} (h : Cleap.Bridge.AbsRules.Excl ρ e) :
    (recoverAny (proposer b sides plan) ρ e).isFound = false := recoverAny_of_excl h

end Cleap.Bridge.M79Fresh
