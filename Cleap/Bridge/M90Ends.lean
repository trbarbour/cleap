import Cleap.Bridge.M49Turns
import Cleap.Bridge.M62Choose

/-!
# Cleap.Bridge.M90Ends: both ends of a box in one pass over the rows (step M90, an experiment)

doc/TASK-LEAN-AFTER-811.md M90; doc/reports/REPORT-M90.md. Step M21 searches a box number by number. For each unknown it asks the rows where to start and where to
stop, each question in a pass of its own (`M21Point.start`, `stop`). Steps M49 and M62 use that search. Here one pass gives both ends. **No rule of the library
and no table reads this module.**

* `fold`: both ends in one pass. `fold_same`: **the same two numbers as step M21's.**
* `cut`: the same, but it stops at a row where no number is left. `cut_same`: it gives the same numbers to try, in the same order. **The two ends themselves can
  differ then**, and the rows after that one aren't read.
* `Ends`: a way to find the ends, with its proof. `boxWith`, `sweepWith`, `boxesWith`: step M21's and M40's search with it. `boxWith_same`, `boxesWith_same`: the
  same replies, with the same work left.
* `turnsWith_same`, `chooseWith_same`: so steps M49 and M62 give the same runs. The order of the numbers, the cleared boxes and the budget are theirs.
-/

namespace Cleap.Bridge.M90Ends

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Point
open Cleap.Bridge.M40Point (Proposal Effort Proposer)

/-! ## One pass -/

/-- **Both ends in one pass.** `lo` is the largest start so far, and `hi` the smallest stop. The other unknowns of a row are looked at once. -/
def fold (B : Nat) : List Con → (lo hi : Nat) → Nat × Nat
  | [], lo, hi => (lo, hi)
  | c :: gs, lo, hi =>
    match c.cs with
    | [] => if c.k ≤ 0 then fold B gs lo hi else fold B gs lo 0
    | d :: ds =>
      let s := c.k + low B ds
      if 0 < d then fold B gs lo (min hi (-s / d + 1).toNat)
      else if d < 0 then fold B gs (max lo (LeastPoint.up s (-d))) hi
      else if 0 < s then fold B gs lo 0 else fold B gs lo hi

/-- **The same, until no number is left.** -/
def cut (B : Nat) : List Con → (lo hi : Nat) → Nat × Nat
  | [], lo, hi => (lo, hi)
  | c :: gs, lo, hi =>
    if hi ≤ lo then (lo, hi) else
    match c.cs with
    | [] => if c.k ≤ 0 then cut B gs lo hi else (lo, 0)
    | d :: ds =>
      let s := c.k + low B ds
      if 0 < d then cut B gs lo (min hi (-s / d + 1).toNat)
      else if d < 0 then cut B gs (max lo (LeastPoint.up s (-d))) hi
      else if 0 < s then (lo, 0) else cut B gs lo hi

/-- What a row does to both ends, in terms of step M21. -/
theorem fold_step {B : Nat} (c : Con) (gs : List Con) {lo hi : Nat} (h : hi ≤ B + 1) :
    fold B (c :: gs) lo hi = fold B gs (max lo (fromRow B c)) (min hi (toRow B c)) := by
  obtain ⟨g, cs, k⟩ := c
  have h0 : max lo 0 = lo := Nat.max_eq_left (Nat.zero_le _)
  have h1 : min hi (B + 1) = hi := Nat.min_eq_left h
  have h2 : min hi 0 = 0 := Nat.min_eq_right (Nat.zero_le _)
  cases cs with
  | nil =>
    unfold fromRow toRow
    show (if k ≤ 0 then fold B gs lo hi else fold B gs lo 0) = fold B gs (max lo 0) (min hi (if k ≤ 0 then B + 1 else 0))
    by_cases hk : k ≤ 0
    · rw [ite_eq_left hk, ite_eq_left hk, h0, h1]
    · rw [ite_eq_right hk, ite_eq_right hk, h0, h2]
  | cons d ds =>
    unfold fromRow toRow
    show (if 0 < d then _ else if d < 0 then _ else if 0 < k + low B ds then _ else _) =
      fold B gs (max lo (if d < 0 then _ else 0)) (min hi (if 0 < d then _ else if d = 0 ∧ 0 < k + low B ds then 0 else B + 1))
    by_cases hd : 0 < d
    · rw [ite_eq_left hd, ite_eq_left hd, ite_eq_right (show ¬ d < 0 by omega), h0]
    · rw [ite_eq_right hd, ite_eq_right hd]
      by_cases hn : d < 0
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_right (show ¬ (d = 0 ∧ _) from fun h => by omega), h1]
      · rw [ite_eq_right hn, ite_eq_right hn, h0]
        by_cases hs : 0 < k + low B ds
        · rw [ite_eq_left hs, ite_eq_left ⟨by omega, hs⟩, h2]
        · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.2), h1]

/-- **One pass gives what the two passes give.** -/
theorem fold_eq {B : Nat} : ∀ {gs : List Con} {lo hi : Nat}, hi ≤ B + 1 → fold B gs lo hi = (max lo (start B gs), min hi (stop B gs))
  | [], lo, hi, h => by
    show (lo, hi) = (max lo 0, min hi (B + 1))
    rw [Nat.max_eq_left (Nat.zero_le _), Nat.min_eq_left h]
  | c :: gs, lo, hi, h => by
    rw [fold_step c gs h, fold_eq (Nat.le_trans (Nat.min_le_left ..) h), Nat.max_assoc, Nat.min_assoc]; rfl

theorem fold_same (B : Nat) (gs : List Con) : fold B gs 0 (B + 1) = (start B gs, stop B gs) := by
  rw [fold_eq (Nat.le_refl _), Nat.max_eq_right (Nat.zero_le _), Nat.min_eq_right (stop_le B gs)]

/-- Two pairs of ends with the same numbers between them. -/
def Alike (p q : Nat × Nat) : Prop := p.2 - p.1 = q.2 - q.1 ∧ (p.1 < p.2 → p = q)

theorem Alike.of_eq {p q : Nat × Nat} (h : p = q) : Alike p q := h ▸ ⟨rfl, fun _ => rfl⟩

/-- Once no number is left, none comes back. -/
theorem fold_shut {B : Nat} {gs : List Con} {lo hi : Nat} (hb : hi ≤ B + 1) (h : hi ≤ lo) : Alike (lo, hi) (fold B gs lo hi) := by
  rw [fold_eq hb]
  have h1 : lo ≤ max lo (start B gs) := Nat.le_max_left ..
  have h2 : min hi (stop B gs) ≤ hi := Nat.min_le_left ..
  exact ⟨by show hi - lo = _ - _; omega, fun h' => absurd h' (Nat.not_lt.mpr h)⟩

theorem cut_eq {B : Nat} : ∀ {gs : List Con} {lo hi : Nat}, hi ≤ B + 1 → Alike (cut B gs lo hi) (fold B gs lo hi)
  | [], _, _, _ => .of_eq rfl
  | c :: gs, lo, hi, h => by
    unfold cut
    by_cases hc : hi ≤ lo
    · rw [ite_eq_left hc]; exact fold_shut h hc
    · rw [ite_eq_right hc]
      unfold fold
      have none : Alike (lo, 0) (fold B gs lo 0) := fold_shut (Nat.zero_le _) (Nat.zero_le _)
      split
      · split
        · exact cut_eq h
        · exact none
      · dsimp only
        split
        · exact cut_eq (Nat.le_trans (Nat.min_le_left ..) h)
        · split
          · exact cut_eq h
          · split
            · exact none
            · exact cut_eq h

/-- **The same numbers to try.** -/
theorem cut_same (B : Nat) (gs : List Con) : Alike (cut B gs 0 (B + 1)) (start B gs, stop B gs) := fold_same B gs ▸ cut_eq (Nat.le_refl _)

/-! ## The search with it -/

/-- **A way to find the ends.** It has to give the numbers between step M21's ends. -/
structure Ends where
  ends : Nat → List Con → Nat × Nat
  ok : ∀ (B : Nat) (gs : List Con), Alike (ends B gs) (start B gs, stop B gs)

/-- Step M21's, two passes. -/
def two : Ends := ⟨fun B gs => (start B gs, stop B gs), fun _ _ => .of_eq rfl⟩
def once : Ends := ⟨fun B gs => fold B gs 0 (B + 1), fun B gs => .of_eq (fold_same B gs)⟩
def early : Ends := ⟨fun B gs => cut B gs 0 (B + 1), cut_same⟩

variable (E : Ends)

/-- Step M21's box. -/
def boxWith (B : Nat) : (n : Nat) → List Con → (left : Nat) → Boxed
  | 0, gs, left => if gs.all (Con.holds · []) then .found [] left else .empty left
  | n + 1, gs, left => let p := E.ends B gs; walk (boxWith B n) gs (p.2 - p.1) p.1 left

theorem walk_congr {f g : List Con → Nat → Boxed} (h : ∀ gs left, f gs left = g gs left) (gs : List Con) (count x left : Nat) :
    walk f gs count x left = walk g gs count x left := by
  have : f = g := funext fun gs => funext (h gs)
  rw [this]

/-- **The same reply, with the same work left.** -/
theorem boxWith_same (B : Nat) : ∀ (n : Nat) (gs : List Con) (left : Nat), boxWith E B n gs left = box B n gs left
  | 0, _, _ => rfl
  | n + 1, gs, left => by
    obtain ⟨h1, h2⟩ := E.ok B gs
    unfold boxWith box
    dsimp only
    rw [walk_congr (boxWith_same B n), h1]
    by_cases h : (E.ends B gs).1 < (E.ends B gs).2
    · rw [h2 h]
    · have h0 : stop B gs - start B gs = 0 := h1.symm.trans (Nat.sub_eq_zero_of_le (Nat.not_lt.mp h))
      show walk _ gs (stop B gs - start B gs) _ left = _
      rw [h0]; rfl

/-- The boxes of the sides in turn. -/
def sweepWith (n : Nat) (gs : List Con) : (sides : List Nat) → (cleared : Option Nat) → (left : Nat) → Swept
  | [], cleared, left => .missed cleared left
  | B :: Bs, cleared, left =>
    match boxWith E B n gs left with
    | .found y l => .found B y l
    | .empty l => sweepWith n gs Bs (some B) l
    | .spent => .spent cleared B

theorem sweepWith_same (n : Nat) (gs : List Con) : ∀ (sides : List Nat) (cleared : Option Nat) (left : Nat),
    sweepWith E n gs sides cleared left = sweep n gs sides cleared left
  | [], _, _ => rfl
  | B :: Bs, cleared, left => by
    unfold sweepWith sweep
    rw [boxWith_same]
    cases box B n gs left with
    | empty l => exact sweepWith_same n gs Bs (some B) l
    | found | spent => rfl

/-- Step M40's search without splits. -/
def boxesWith (sides : List Nat) (work : Nat) : Proposer := fun n gs =>
  match sweepWith E n gs sides none work with
  | .found _ y left => (.numbers y, { tried := work - left })
  | .missed _ left => (.ended, { tried := work - left })
  | .spent .. => (.spent, { tried := work })

/-- **The same proposal and the same effort.** -/
theorem boxesWith_same (sides : List Nat) (work : Nat) : boxesWith E sides work = M40Point.boxes sides work := by
  funext n gs
  unfold boxesWith M40Point.boxes
  rw [sweepWith_same]
  cases sweep n gs sides none work <;> rfl

/-! ## Steps M49 and M62 with it -/

/-- Step M49's program. -/
def turnsWith (b : M49Turns.Budget) (sides : List Nat) (pre n : Nat) (gs : List Con) : M49Turns.Run :=
  if pre = 0 then
    let (p, w) := M49Turns.rest b 0 n gs
    ⟨p, match p with | .numbers _ => some .dive | _ => none, {}, w⟩
  else match boxesWith E sides (min pre b.total) n gs with
    | (.numbers y, w) => ⟨.numbers y, some .boxes, w, {}⟩
    | (_, w) =>
      let (p, v) := M49Turns.rest b w.tried n gs
      ⟨p, match p with | .numbers _ => some .dive | _ => none, w, v⟩

theorem turnsWith_same (b : M49Turns.Budget) (sides : List Nat) (pre n : Nat) (gs : List Con) :
    turnsWith E b sides pre n gs = M49Turns.turns b sides pre n gs := by
  unfold turnsWith M49Turns.turns
  rw [boxesWith_same]
  rfl

/-- Step M62's plans. -/
def followWith (b : M62Choose.Budget) (sides : List Nat) (left : Nat) (plan : M62Choose.Plan) (n : Nat) (gs : List Con) : M62Choose.Run :=
  match plan with
  | .boxes tried => M62Choose.pair (boxesWith E sides (min tried left) n gs) .boxes .dive fun w => M40Point.dive b.splits ((left - w.tried) / b.rate) n gs
  | .dive steps => M62Choose.pair (M40Point.dive b.splits (min steps (left / b.rate)) n gs) .dive .boxes fun w => boxesWith E sides (left - b.rate * w.steps) n gs

/-- Step M62's program. -/
def chooseWith (b : M62Choose.Budget) (sides : List Nat) (p : M62Choose.Policy) (n : Nat) (gs : List Con) : M62Choose.Run :=
  followWith E b sides (b.total - b.look) (p.plan gs) n gs

theorem chooseWith_same (b : M62Choose.Budget) (sides : List Nat) (p : M62Choose.Policy) (n : Nat) (gs : List Con) :
    chooseWith E b sides p n gs = M62Choose.choose b sides p n gs := by
  unfold chooseWith followWith M62Choose.choose M62Choose.follow
  rw [show boxesWith E = M40Point.boxes from funext fun s => funext fun w => boxesWith_same E s w]
  cases p.plan gs <;> rfl

/-! ## How many rows are read -/

/-- **`cut` with a counter**: the ends, and the rows that were read for them. Each of the other ways reads all of them, in each of its passes. -/
def counted (B : Nat) : List Con → (lo hi : Nat) → (Nat × Nat) × Nat
  | [], lo, hi => ((lo, hi), 0)
  | c :: gs, lo, hi =>
    if hi ≤ lo then ((lo, hi), 0) else
    let more (r : (Nat × Nat) × Nat) : (Nat × Nat) × Nat := (r.1, r.2 + 1)
    match c.cs with
    | [] => if c.k ≤ 0 then more (counted B gs lo hi) else ((lo, 0), 1)
    | d :: ds =>
      let s := c.k + low B ds
      if 0 < d then more (counted B gs lo (min hi (-s / d + 1).toNat))
      else if d < 0 then more (counted B gs (max lo (LeastPoint.up s (-d))) hi)
      else if 0 < s then ((lo, 0), 1) else more (counted B gs lo hi)

/-- The counter changes nothing. -/
theorem counted_ends (B : Nat) : ∀ (gs : List Con) (lo hi : Nat), (counted B gs lo hi).1 = cut B gs lo hi
  | [], _, _ => rfl
  | c :: gs, lo, hi => by
    unfold counted cut
    dsimp only
    split
    · rfl
    · split
      · split
        · exact counted_ends B gs _ _
        · rfl
      · split
        · exact counted_ends B gs _ _
        · split
          · exact counted_ends B gs _ _
          · split
            · rfl
            · exact counted_ends B gs _ _

def reads (B : Nat) (gs : List Con) : Nat := (counted B gs 0 (B + 1)).2

theorem counted_le (B : Nat) : ∀ (gs : List Con) (lo hi : Nat), (counted B gs lo hi).2 ≤ gs.length
  | [], _, _ => Nat.le_refl _
  | c :: gs, lo, hi => by
    have one : 1 ≤ (c :: gs).length := Nat.succ_le_succ (Nat.zero_le _)
    have step : ∀ lo hi, (counted B gs lo hi).2 + 1 ≤ (c :: gs).length := fun lo hi => Nat.succ_le_succ (counted_le B gs lo hi)
    unfold counted
    dsimp only
    split
    · exact Nat.zero_le _
    · split
      · split
        · exact step _ _
        · exact one
      · split
        · exact step _ _
        · split
          · exact step _ _
          · split
            · exact one
            · exact step _ _

/-- **Never more rows than the other ways read in one pass.** -/
theorem reads_le (B : Nat) (gs : List Con) : reads B gs ≤ gs.length := counted_le B gs _ _

end Cleap.Bridge.M90Ends
