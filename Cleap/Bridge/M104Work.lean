import Cleap.Bridge.M76Loop
import Cleap.Bridge.M87Run

/-!
# Cleap.Bridge.M104Work: what is known of a simplex step's work before it starts (step M104)

doc/TASK-LEAN-AFTER-867.md M104; doc/reports/REPORT-M104.md; `scripts/m104`. A step's time depends on how many entries the table has and on how long the numbers are.
Both can be read off the table before the step. Two different things are made of them, and they have different types:

* `Ceiling w`: **a guaranteed bound** for the work `w`. It carries its proof.
* `Guess`: **a prediction** in nanoseconds, from numbers that were fitted to one machine. No theorem speaks of it, and nothing makes a `Ceiling` of it.

The work that is bounded is a count, not a time: the products of machine words that schoolbook arithmetic takes (`stepWork`).

* `step_ceiling`: for one step that step M57's check allows, from the number of rows and columns and the limit alone.
* `settle_work`: **for the whole way from a table to its corner**, from the first table's shape, the limit and the allowance of steps. A step keeps the shape (`Fits.pivot`).
* `Seen`, `glance`, `scan`: what a predictor reads. `glance` reads two numbers of the table, `scan` all of them.

An experiment: no rule, table or default changes, and the finders are imported as they are.
-/

namespace Cleap.Bridge.M104Work

open Cleap.Bridge.M30Bound (Tab Eqn Corner)
open Cleap.Bridge.M57Bits

/-! ## The work of a step, as a count -/

/-- Machine words of so many binary digits. -/
def limbs (bits : Nat) : Nat := (bits + 63) / 64

def words (z : Int) : Nat := limbs (len z)

theorem limbs_mono {a b : Nat} (h : a ≤ b) : limbs a ≤ limbs b := Nat.div_le_div_right (Nat.add_le_add_right h 63)

/-- One entry: two products and one division, each as the product of the lengths. -/
def cellWork (den a b x y : Int) : Nat := words x * words a + words b * words y + words (x * a - b * y) * words den

def rowWork (den a : Int) (p : Eqn) (q : Nat) (r : Eqn) : Nat :=
  (((r.const, p.const) :: r.entries.zip p.entries).map fun (x, y) => cellWork den a (r.entries.getD q 0) x y).sum

/-- **The work of one step**: over all entries that it makes, the constants included. -/
def stepWork (t : Tab) (p : Eqn) (q : Nat) : Nat := ((others t p).map (rowWork t.den (p.entries.getD q 0) p q)).sum

/-! ## The guaranteed bound -/

/-- **A bound with its proof.** -/
structure Ceiling (work : Nat) where
  bound : Nat
  holds : work ≤ bound

/-- At most so many equations and columns. -/
structure Fits (rows cols : Nat) (t : Tab) : Prop where
  rows : t.eqns.length ≤ rows
  cols : ∀ r ∈ t.eqns, r.entries.length ≤ cols

/-- The bound for one step of a table with so many equations and columns, and numbers of at most `bits`. -/
def most (rows cols bits : Nat) : Nat := rows * ((cols + 1) * (3 * (limbs bits * limbs bits)))

theorem sum_le {α : Type} {f : α → Nat} {m : Nat} : ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ m) → (xs.map f).sum ≤ xs.length * m
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (sum_le fun y hy => h y (.tail _ hy)) (h x (.head _))

theorem cell_most {den a b x y : Int} {T : Nat} (hd : len den ≤ T) (ha : len a ≤ T) (hb : len b ≤ T) (hx : len x ≤ T) (hy : len y ≤ T) (hz : len (x * a - b * y) ≤ T) :
    cellWork den a b x y ≤ 3 * (limbs T * limbs T) := by
  have h1 : words x * words a ≤ limbs T * limbs T := Nat.mul_le_mul (limbs_mono hx) (limbs_mono ha)
  have h2 : words b * words y ≤ limbs T * limbs T := Nat.mul_le_mul (limbs_mono hb) (limbs_mono hy)
  have h3 : words (x * a - b * y) * words den ≤ limbs T * limbs T := Nat.mul_le_mul (limbs_mono hz) (limbs_mono hd)
  unfold cellWork
  omega

theorem entry_len {t : Tab} {r : Eqn} (hr : r ∈ t.eqns) {T : Nat} (h : Tab.size t ≤ T) : (∀ z ∈ numbers r, len z ≤ T) ∧ ∀ q, len (r.entries.getD q 0) ≤ T := by
  have all : ∀ z ∈ numbers r, len z ≤ T := fun z hz => longest_le.mp h z (.tail _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩))
  refine ⟨all, fun q => ?_⟩
  rw [List.getD_eq_getElem?_getD]
  cases e : r.entries[q]? with
  | none => exact Nat.zero_le _
  | some z => exact all z (.tail _ (List.mem_of_getElem? e))

/-- **One step.** The table is within `T` digits, and step M57's check allows the step with that limit. -/
theorem step_most {rows cols T : Nat} {t : Tab} {p : Eqn} {q : Nat} (hf : Fits rows cols t) (hp : p ∈ t.eqns) (h : Tab.size t ≤ T) (k : (Op.pivot t p q).need ≤ T) :
    stepWork t p q ≤ most rows cols T := by
  have hd : len t.den ≤ T := longest_le.mp h _ (.head _)
  obtain ⟨hpn, hpq⟩ := entry_len hp h
  refine Nat.le_trans (sum_le fun r hr => ?_) (Nat.mul_le_mul_right _ (Nat.le_trans (List.length_filter_le ..) hf.rows))
  have hrt := (List.mem_filter.mp hr).1
  obtain ⟨hrn, hrq⟩ := entry_len hrt h
  refine Nat.le_trans (sum_le (m := 3 * (limbs T * limbs T)) fun (x, y) hxy => ?_) (Nat.mul_le_mul_right _ ?_)
  · have ⟨hx, hy⟩ : x ∈ numbers r ∧ y ∈ numbers p := by
      rcases List.mem_cons.mp hxy with e | e
      · cases e; exact ⟨.head _, .head _⟩
      · exact ⟨.tail _ (List.of_mem_zip e).1, .tail _ (List.of_mem_zip e).2⟩
    refine cell_most hd (hpq q) (hrq q) (hrn x hx) (hpn y hy) (Nat.le_trans (need_fits (.pivot t p q) _ ?_) k)
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨(x, y), hxy, .tail _ (.tail _ (.head _))⟩⟩
  · rw [List.length_cons, List.length_zip]
    exact Nat.succ_le_succ (Nat.le_trans (Nat.min_le_left ..) (hf.cols r hrt))

/-- The bound for one step, from the shape and the limit. It is known before the step, and makes no product of the table's numbers. -/
def step_ceiling {rows cols T : Nat} {t : Tab} {p : Eqn} {q : Nat} (hf : Fits rows cols t) (hp : p ∈ t.eqns) (h : Tab.size t ≤ T) (k : (Op.pivot t p q).need ≤ T) :
    Ceiling (stepWork t p q) := ⟨most rows cols T, step_most hf hp h k⟩

/-- **A step keeps the shape.** So the entries of all later steps of a round are known at its start, but not how many steps there will be. -/
theorem Fits.pivot {rows cols : Nat} {t : Tab} (h : Fits rows cols t) {p : Eqn} (hp : p ∈ t.eqns) (q : Nat) : Fits rows cols (t.pivot p q) := by
  refine ⟨?_, fun r hr => ?_⟩
  · show (t.eqns.map _).length ≤ rows
    rw [List.length_map]; exact h.rows
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    split
    · rw [List.length_map, List.length_set]; exact h.cols p hp
    · dsimp only
      rw [List.length_map, List.length_set, List.length_zipWith]
      exact Nat.le_trans (Nat.min_le_left ..) (h.cols u hu)

theorem fits_start (n : Nat) (facts : List (M23Round.Src × M23Round.Row)) (h : ∀ f ∈ facts, f.2.1.length = n) : Fits facts.length n (M30Bound.start n facts) := by
  refine ⟨?_, fun r hr => ?_⟩
  · show (facts.map _).length ≤ _
    rw [List.length_map]; exact Nat.le_refl _
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    exact Nat.le_of_eq (h f hf)

/-! ## The way to a corner -/

/-- Step M57's gauge, which adds up the work of the steps that it allows. -/
def counted (T : Nat) : Gauge Nat := ⟨T, fun op w => match op with
  | .pivot t p q => w + stepWork t p q
  | .ratio .. => w⟩

/-- **The way from a table to its corner**, with at most `fuel` steps, whether it ends in a reply or at the limit. All that the bound needs is there before the first step. -/
theorem settle_work {rows cols T : Nat} : ∀ (fuel : Nat) {t : Tab} (w : Nat), Fits rows cols t → Tab.size t ≤ T →
    Run.notes ((counted T).settle fuel t w) ≤ w + fuel * most rows cols T := by
  intro fuel
  induction fuel with
  | zero =>
    intro t w _ _
    unfold Gauge.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact Nat.le_add_right ..
    | some r => dsimp only; cases t.enters r (· < 0) <;> exact Nat.le_add_right ..
  | succ fuel ih =>
    intro t w hf h
    unfold Gauge.settle
    dsimp only
    generalize e : t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact Nat.le_add_right ..
    | some r =>
      have hr : r ∈ t.eqns := by
        refine M87Run.picked (fun b r a h => ?_) e
        split at h
        · exact .inl h
        · split at h
          · split at h
            · cases h; exact .inr rfl
            · exact .inl h
          · cases h; exact .inr rfl
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact Nat.le_add_right ..
      | some q =>
        dsimp only
        unfold Gauge.pivot
        by_cases z : r.entries.getD q 0 = 0
        · rw [ite_eq_left z]; exact Nat.le_add_right ..
        · rw [ite_eq_right z]
          unfold Gauge.allow
          by_cases k : (Op.pivot t r q).need ≤ (counted T).digits
          · rw [ite_eq_left k]
            dsimp only
            have a := step_most hf hr h k
            have b := ih (w + stepWork t r q) (hf.pivot hr q) (Nat.le_trans (pivot_size hr) (Nat.max_le.mpr ⟨h, k⟩))
            rw [Nat.succ_mul]
            exact Nat.le_trans b (by omega)
          · rw [ite_eq_right k]; exact Nat.le_add_right ..

/-- The bound for a whole way to a corner. -/
def settle_ceiling {rows cols T : Nat} {t : Tab} (fuel : Nat) (hf : Fits rows cols t) (h : Tab.size t ≤ T) : Ceiling (Run.notes ((counted T).settle fuel t 0)) :=
  ⟨fuel * most rows cols T, Nat.zero_add (fuel * most rows cols T) ▸ settle_work fuel 0 hf h⟩

/-! ## The prediction -/

/-- What a predictor reads before a step: the entries that the step will make, the constants included, and a length in binary digits. -/
structure Seen where
  entries : Nat
  bits : Nat
  deriving DecidableEq, Repr

def entries (t : Tab) : Nat := (t.eqns.length - 1) * (t.columns.length + 1)

/-- Two numbers stand for all: the denominator and the entry of the step, which is the next denominator. -/
def glance (t : Tab) (p : Eqn) (q : Nat) : Seen := ⟨entries t, max (len t.den) (len (p.entries.getD q 0))⟩

/-- The longest number of the table, which takes a look at each. -/
def scan (t : Tab) : Seen := ⟨entries t, Tab.size t⟩

/-- What is added up over a run: the features of the prediction. -/
structure Tally where
  steps : Nat := 0
  entries : Nat := 0
  /-- Entries of steps with a number that Lean doesn't keep in the machine word itself: 32 binary digits or more. -/
  long : Nat := 0
  /-- Entries times the square of the length in words, for the same steps. -/
  square : Nat := 0
  deriving DecidableEq, Repr

def Tally.add (a : Tally) (s : Seen) : Tally :=
  let w := limbs s.bits
  if s.bits < 32 then { a with steps := a.steps + 1, entries := a.entries + s.entries }
  else ⟨a.steps + 1, a.entries + s.entries, a.long + s.entries, a.square + s.entries * (w * w)⟩

/-- Picoseconds for a run, a step, an entry, and the two features for long numbers. They come from a fit. -/
structure Rates where
  run : Nat
  step : Nat
  entry : Nat
  long : Nat
  square : Nat
  deriving DecidableEq, Repr

/-- **A prediction, and no bound.** -/
structure Guess where
  picoseconds : Nat
  deriving DecidableEq, Repr

def Rates.guess (r : Rates) (a : Tally) : Guess := ⟨r.run + r.step * a.steps + r.entry * a.entries + r.long * a.long + r.square * a.square⟩

end Cleap.Bridge.M104Work
