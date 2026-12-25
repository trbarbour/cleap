import Cleap.Bridge.M21Point
import Cleap.Bridge.M25Box

/-!
# Cleap.Bridge.M29Range: which values a query gives, with a hidden unknown that no row bounds (step M29, an experiment)

doc/TASK-LEAN-AFTER-554.md M29; doc/reports/REPORT-M29.md. The box of step M25 needs a side for every unknown. Here **one unknown is hidden**: it
is eliminated from the rows, and only the others need a side. Then a table says of each value of the result whether the query gives it.

**No rule and no table of the library reads this module.**

* `split`: the rows by their coefficient at the hidden unknown, which must be 0, 1 or -1. With 1 a row is an upper bound of the hidden number, and
  with -1 a lower bound. **Any other coefficient is refused**: a bound of `2 t` says more than its quotient, whether a number divides.
* `Parts.project`: the rows for the others. Zero is a lower bound too, since the numbers are natural.
* `project_of_holds`, `holds_of_project`: both directions. The common witness is `Parts.witness`, the largest lower bound, and it is the least
  number that works (`witness_least`). `Holds_iff`: the two together.
* `unbounded_iff`: the hidden number can grow for ever at a point exactly when no row bounds it from above.
* `certify`: the elimination, the sides of the others from supplied multipliers (step M25), and one search for each value up to the side of the
  first unknown. `certify_iff`: **the table is exact**, inside the range and beyond it. `certify_point`: its points satisfy the original rows.
* `derives_iff_table`: the same for the values that a term gives, where its result is the first unknown.
-/

namespace Cleap.Bridge.M29Range

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box

/-! ## Taking one unknown out -/

/-- The list without the place `i`. -/
def without {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | i + 1, x :: xs => x :: without i xs

/-- The numbers with `t` put in at the place `i`, after zeros where the list is shorter. -/
def insertAt : Nat → Nat → List Nat → List Nat
  | 0, t, ys => t :: ys
  | i + 1, t, [] => 0 :: insertAt i t []
  | i + 1, t, y :: ys => y :: insertAt i t ys

theorem dot_nil_right (cs : List Int) : dot cs [] = 0 := by cases cs <;> rfl

theorem dot_insertAt : ∀ (i t : Nat) (cs : List Int) (y : List Nat), dot cs (insertAt i t y) = cAt cs i * t + dot (without i cs) y
  | 0, _, [], _ | _ + 1, _, [], [] | _ + 1, _, [], _ :: _ => by
    show (0 : Int) = 0 * _ + 0
    rw [Int.zero_mul]; rfl
  | 0, _, _ :: _, _ => rfl
  | i + 1, t, c :: cs, [] => by
    have h := dot_insertAt i t cs []
    rw [dot_nil_right] at h
    show c * (0 : Int) + dot cs (insertAt i t []) = cAt cs i * t + 0
    rw [h, Int.mul_zero]; omega
  | i + 1, t, c :: cs, y :: ys => by
    have h := dot_insertAt i t cs ys
    show c * (y : Int) + dot cs (insertAt i t ys) = cAt cs i * t + (c * (y : Int) + dot (without i cs) ys)
    rw [h]; omega

theorem insertAt_without : ∀ {i : Nat} {y : List Nat}, i < y.length → insertAt i (at0 y i) (without i y) = y
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | _ + 1, x :: _, h => congrArg (x :: ·) (insertAt_without (Nat.lt_of_succ_lt_succ h))

theorem length_without {α : Type} : ∀ {i : Nat} {y : List α}, i < y.length → (without i y).length + 1 = y.length
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | _ + 1, _ :: _, h => congrArg (· + 1) (length_without (Nat.lt_of_succ_lt_succ h))

theorem length_insertAt : ∀ {i t : Nat} {y : List Nat}, i ≤ y.length → (insertAt i t y).length = y.length + 1
  | 0, _, _, _ => rfl
  | _ + 1, _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _, _ :: _, h => congrArg (· + 1) (length_insertAt (Nat.le_of_succ_le_succ h))

/-! ## The rows by their coefficient -/

/-- What a row says at `y`, without the hidden unknown. -/
def value (r : Row) (y : List Nat) : Int := dot r.1 y + r.2

/-- **The rows by the coefficient of the hidden unknown**, which is taken out of each. -/
structure Parts where
  /-- Coefficient 0: `value ≤ 0`. -/
  free : List Row
  /-- Coefficient -1: `value ≤ t`. -/
  lowers : List Row
  /-- Coefficient 1: `value + t ≤ 0`. -/
  uppers : List Row
  deriving DecidableEq, Repr

/-- What the parts say of the hidden number `t` and the others. -/
structure Parts.At (p : Parts) (t : Nat) (y : List Nat) : Prop where
  free : ∀ r ∈ p.free, value r y ≤ 0
  lower : ∀ r ∈ p.lowers, value r y ≤ t
  upper : ∀ r ∈ p.uppers, value r y + t ≤ 0

/-- A row whose coefficient at the hidden unknown is neither 0 nor 1 nor -1. Rows are counted from 0. -/
structure Unsupported where
  row : Nat
  coefficient : Int
  deriving DecidableEq, Repr

/-- The parts, with `i` for the place of the hidden unknown and `j` for the place of the first row, or the first row with another coefficient. -/
def split (i : Nat) : Nat → List Row → Except Unsupported Parts
  | _, [] => .ok ⟨[], [], []⟩
  | j, r :: rows =>
    let s : Row := (without i r.1, r.2)
    if cAt r.1 i = 0 then (split i (j + 1) rows).map fun p => { p with free := s :: p.free }
    else if cAt r.1 i = -1 then (split i (j + 1) rows).map fun p => { p with lowers := s :: p.lowers }
    else if cAt r.1 i = 1 then (split i (j + 1) rows).map fun p => { p with uppers := s :: p.uppers }
    else .error ⟨j, cAt r.1 i⟩

theorem map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β} (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

/-- **Nothing is lost**: the parts say what the rows say. -/
theorem split_iff {i t : Nat} {y : List Nat} : ∀ {rows : List Row} {j : Nat} {p : Parts}, split i j rows = .ok p →
    (Holds rows (insertAt i t y) ↔ p.At t y)
  | [], _, _, h => by cases h; exact ⟨fun _ => ⟨nofun, nofun, nofun⟩, fun _ => nofun⟩
  | r :: rows, j, p, h => by
    have hd := dot_insertAt i t r.1 y
    have key : ∀ {q : Parts}, split i (j + 1) rows = .ok q → (Holds (r :: rows) (insertAt i t y) ↔
        cAt r.1 i * t + value (without i r.1, r.2) y ≤ 0 ∧ q.At t y) := fun hq => by
      unfold Holds
      rw [List.forall_mem_cons]
      refine and_congr ?_ (split_iff hq)
      rw [hd, Int.add_assoc]; exact Iff.rfl
    unfold split at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨q, hq, rfl⟩ := map_ok h
      rw [key hq, hc, Int.zero_mul, Int.zero_add]
      exact ⟨fun ⟨a, b⟩ => ⟨List.forall_mem_cons.mpr ⟨a, b.free⟩, b.lower, b.upper⟩,
        fun b => ⟨b.free _ (.head _), fun _ hr => b.free _ (.tail _ hr), b.lower, b.upper⟩⟩
    · split at h
      · rename_i hc
        obtain ⟨q, hq, rfl⟩ := map_ok h
        rw [key hq, hc]
        exact ⟨fun ⟨a, b⟩ => ⟨b.free, List.forall_mem_cons.mpr ⟨by omega, b.lower⟩, b.upper⟩,
          fun b => ⟨by have := b.lower _ (.head _); omega, b.free, fun _ hr => b.lower _ (.tail _ hr), b.upper⟩⟩
      · split at h
        · rename_i hc
          obtain ⟨q, hq, rfl⟩ := map_ok h
          rw [key hq, hc]
          exact ⟨fun ⟨a, b⟩ => ⟨b.free, b.lower, List.forall_mem_cons.mpr ⟨by omega, b.upper⟩⟩,
            fun b => ⟨by have := b.upper _ (.head _); omega, b.free, b.lower, fun _ hr => b.upper _ (.tail _ hr)⟩⟩
        · cases h

/-! ## The rows for the others -/

/-- The sum of two lists of coefficients. The shorter one is filled up with zeros, so that nothing is cut off. -/
def plus : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: plus as bs

theorem dot_plus : ∀ (as bs : List Int) (y : List Nat), dot (plus as bs) y = dot as y + dot bs y
  | [], bs, y => by
    show dot bs y = 0 + dot bs y
    omega
  | a :: as, [], y => by
    show dot (a :: as) y = dot (a :: as) y + 0
    omega
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, x :: y => by
    show (a + b) * (x : Int) + dot (plus as bs) y = a * (x : Int) + dot as y + (b * (x : Int) + dot bs y)
    rw [dot_plus as bs y, Int.add_mul]; omega

/-- A lower and an upper bound together: the one is at most the other. -/
def meet (l u : Row) : Row := (plus l.1 u.1, l.2 + u.2)

theorem value_meet (l u : Row) (y : List Nat) : value (meet l u) y = value l y + value u y := by
  show dot (plus l.1 u.1) y + (l.2 + u.2) = dot l.1 y + l.2 + (dot u.1 y + u.2)
  rw [dot_plus]; omega

/-- **The rows without the hidden unknown**: those that don't have it, each upper bound against zero, and each lower bound against each upper. -/
def Parts.project (p : Parts) : List Row := p.free ++ p.uppers ++ p.lowers.flatMap fun l => p.uppers.map (meet l)

/-- The largest lower bound, zero among them. -/
def largest (y : List Nat) : List Row → Nat
  | [] => 0
  | r :: rows => max (value r y).toNat (largest y rows)

/-- **The common witness.** -/
def Parts.witness (p : Parts) (y : List Nat) : Nat := largest y p.lowers

theorem le_largest {y : List Nat} : ∀ {rows : List Row}, ∀ r ∈ rows, value r y ≤ largest y rows
  | r :: rows, s, hs => by
    unfold largest
    cases hs with
    | head => omega
    | tail _ hs => have := le_largest (y := y) s hs; omega

/-- Every other number that is above the lower bounds is at least the largest of them. -/
theorem largest_le {y : List Nat} {t : Nat} : ∀ {rows : List Row}, (∀ r ∈ rows, value r y ≤ t) → largest y rows ≤ t
  | [], _ => Nat.zero_le t
  | r :: rows, h => by
    have h1 := h r (.head _)
    have h2 := largest_le fun s hs => h s (.tail _ hs)
    unfold largest; omega

/-- The largest is zero or one of the bounds. -/
theorem largest_mem {y : List Nat} : ∀ (rows : List Row), largest y rows = 0 ∨ ∃ r ∈ rows, (largest y rows : Int) = value r y
  | [] => .inl rfl
  | r :: rows => by
    unfold largest
    by_cases h : largest y rows ≤ (value r y).toNat
    · by_cases h0 : (value r y).toNat = 0
      · exact .inl (by omega)
      · exact .inr ⟨r, .head _, by omega⟩
    · rcases largest_mem (y := y) rows with h0 | ⟨s, hs, he⟩
      · exact .inl (by omega)
      · exact .inr ⟨s, .tail _ hs, by omega⟩

/-- **From the rows to the projection**: a hidden number that works gives the projected rows. -/
theorem Parts.At.project {p : Parts} {t : Nat} {y : List Nat} (h : p.At t y) : Holds p.project y := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact h.free r hr
    · have : value r y + t ≤ 0 := h.upper r hr
      show value r y ≤ 0
      omega
  · obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have h1 := h.lower l hl
    have h2 := h.upper u hu
    show value (meet l u) y ≤ 0
    rw [value_meet]; omega

/-- **From the projection to the rows**: the largest lower bound, zero among them, is below every upper bound. One number serves all the rows. -/
theorem Parts.at_witness {p : Parts} {y : List Nat} (h : Holds p.project y) : p.At (p.witness y) y where
  free r hr := h r (List.mem_append_left _ (List.mem_append_left _ hr))
  lower := le_largest
  upper u hu := by
    have h0 : value u y ≤ 0 := h u (List.mem_append_left _ (List.mem_append_right _ hu))
    unfold Parts.witness
    rcases largest_mem (y := y) p.lowers with hz | ⟨l, hl, he⟩
    · rw [hz]; omega
    · have : value (meet l u) y ≤ 0 := h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨u, hu, rfl⟩⟩))
      rw [value_meet] at this
      omega

/-- It is the least number that works. -/
theorem Parts.At.witness_least {p : Parts} {t : Nat} {y : List Nat} (h : p.At t y) : p.witness y ≤ t := largest_le h.lower

/-- **The projection is exact**: it holds at `y` exactly when some hidden number completes `y` to a solution of the rows. -/
theorem project_iff {i j : Nat} {rows : List Row} {p : Parts} (h : split i j rows = .ok p) (y : List Nat) :
    Holds p.project y ↔ ∃ t, Holds rows (insertAt i t y) :=
  ⟨fun hy => ⟨_, (split_iff h).mpr (p.at_witness hy)⟩, fun ⟨_, ht⟩ => ((split_iff h).mp ht).project⟩

/-- **Where the hidden number is unbounded**: at a point of the projection, larger and larger numbers work exactly when no row bounds it from above.
So with a finite range for the others, an unbounded unknown has no upper row, and its lower rows say nothing about the others. -/
theorem unbounded_iff {i j : Nat} {rows : List Row} {p : Parts} (h : split i j rows = .ok p) {y : List Nat} (hy : Holds p.project y) :
    (∀ m, ∃ t, m ≤ t ∧ Holds rows (insertAt i t y)) ↔ p.uppers = [] := by
  constructor
  · intro hb
    cases hu : p.uppers with
    | nil => rfl
    | cons u us =>
      obtain ⟨t, h1, h2⟩ := hb ((-value u y).toNat + 1)
      have := ((split_iff h).mp h2).upper u (hu ▸ .head _)
      omega
  · intro hu m
    have hw := p.at_witness hy
    refine ⟨max m (p.witness y), Nat.le_max_left _ _, (split_iff h).mpr ⟨hw.free, fun r hr => ?_, fun r hr => ?_⟩⟩
    · have := hw.lower r hr; omega
    · rw [hu] at hr; cases hr

/-! ## A table of values -/

/-- The rows with places, as the sides of step M25 want them. -/
def consOf (rows : List Row) : List Con := rows.map fun r => ⟨0, r.1, r.2⟩

theorem consOf_holds {rows : List Row} {y : List Nat} : Sol (consOf rows) y ↔ Holds rows y := by
  constructor
  · exact fun h r hr => of_decide_eq_true (h _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  · intro h c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact decide_eq_true (h r hr)

/-- Why there is no table. **None of these says anything about a value.** -/
inductive Stop where
  /-- The hidden unknown isn't one of the `unknowns`. -/
  | place (unknowns : Nat)
  | unsupported (why : Unsupported)
  /-- The others have no finite range by these multipliers. -/
  | range (why : NoBox)
  /-- The work for this value was used up. -/
  | spent (value : Nat)
  deriving DecidableEq, Repr

/-- For each value from 0 on, a point with that first number, or none where there is none. -/
abbrev Table : Type := List (Option (List Nat))

/-- The two replies: a complete table, or the reason why there is none. -/
inductive Reply where
  | table (es : Table)
  | stopped (why : Stop)
  deriving DecidableEq, Repr

/-- For the values `v`, `v + 1`, …, `m` of them: a point of the rows with that first number, or none where the search went through all. -/
def entries (us : List Nat) (rows : List Row) (work : Nat) : Nat → Nat → Except Stop Table
  | 0, _ => .ok []
  | m + 1, v => match (scan true us (fixed v rows) work).1 with
    | .spent => .error (.spent v)
    | o => match entries us rows work m (v + 1) with
      | .error s => .error s
      | .ok rest => .ok ((match o with | .found y => some (v :: y) | _ => none) :: rest)

theorem entries_get {us : List Nat} {rows : List Row} {work : Nat} : ∀ {m v : Nat} {es : Table},
    entries us rows work m v = .ok es → es.length = m ∧ ∀ x, x < m →
      (∃ y, es[x]? = some (some ((v + x) :: y)) ∧ LE y us ∧ Holds rows ((v + x) :: y)) ∨
      (es[x]? = some none ∧ ∀ y, LE y us → ¬ Holds rows ((v + x) :: y))
  | 0, _, _, h => by cases h; exact ⟨rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
  | m + 1, v, es, h => by
    unfold entries at h
    split at h
    · cases h
    · rename_i hs
      split at h
      · cases h
      · rename_i hr
        cases h
        obtain ⟨h1, h2⟩ := entries_get hr
        refine ⟨congrArg (· + 1) h1, fun x hx => ?_⟩
        cases x with
        | succ x =>
          have := h2 x (Nat.lt_of_succ_lt_succ hx)
          rw [show v + (x + 1) = v + 1 + x by omega]
          exact this
        | zero =>
          cases hc : (scan true us (fixed v rows) work).1 with
          | spent => exact absurd hc hs
          | found y =>
            have := scan_found (w' := (scan true us (fixed v rows) work).2) (Prod.ext hc rfl)
            exact .inl ⟨y, rfl, this.1, fixed_iff.mp this.2⟩
          | cleared =>
            have := scan_cleared (w' := (scan true us (fixed v rows) work).2) (Prod.ext hc rfl)
            exact .inr ⟨rfl, fun y hy hh => this y hy (fixed_iff.mpr hh)⟩

/-- **The check.** The unknown at the place `hidden + 1` is eliminated: the first unknown is the one whose values are asked for, and can't be the
hidden one. `lss` has the multipliers for the sides of the others, over the projected rows. The table has a point of the original rows, or none, for
each value from 0 up to the side of the first unknown; it is empty where nothing satisfies the rows. -/
def certify (n : Nat) (gs : List Con) (hidden : Nat) (lss : List (List Int)) (work : Nat) : Reply :=
  if hidden + 1 < n then
    match split (hidden + 1) 0 (rowsOf gs) with
    | .error u => .stopped (.unsupported u)
    | .ok p => match sides (n - 1) (consOf p.project) lss with
      | .error w => .stopped (.range w)
      | .ok .empty | .ok (.sides []) => .table []
      | .ok (.sides (u :: us)) => match entries us p.project work (u + 1) 0 with
        | .error s => .stopped s
        | .ok es => .table (es.map (·.map fun y => insertAt (hidden + 1) (p.witness y) y))
  else .stopped (.place n)

theorem sidesFrom_length {n : Nat} {gs : List Con} : ∀ {lss : List (List Int)} {i : Nat} {us : List Nat},
    sidesFrom n gs i lss = .ok (.sides us) → us.length = lss.length
  | [], _, _, h => by cases h; rfl
  | ls :: lss, i, us, h => by
    unfold sidesFrom at h
    split at h
    · cases h
    · cases h
    · split at h
      · rename_i hs; cases h; exact congrArg (· + 1) (sidesFrom_length hs)
      · rename_i r hr; exact absurd h (hr us)

theorem sides_length {n : Nat} {gs : List Con} {lss : List (List Int)} {us : List Nat} (h : sides n gs lss = .ok (.sides us)) :
    us.length = n := by
  unfold sides at h
  split at h
  · rename_i hn; rw [sidesFrom_length h, hn]
  · cases h

theorem LE_length : ∀ {y us : List Nat}, LE y us → y.length = us.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (LE_length h)

theorem at0_insertAt (i t v : Nat) (y : List Nat) : at0 (insertAt (i + 1) t (v :: y)) 0 = v := rfl

/-- What an accepted table says, with the parts that made it. -/
theorem certify_cases {n : Nat} {gs : List Con} {hidden : Nat} {lss : List (List Int)} {work : Nat} {es : Table}
    (h : certify n gs hidden lss work = .table es) (v : Nat) :
    (∃ z, es[v]? = some (some z) ∧ z.length = n ∧ Sol gs z ∧ at0 z 0 = v) ∨
    ((∀ z, es[v]? ≠ some (some z)) ∧ ∀ y : List Nat, y.length = n → Sol gs y → at0 y 0 ≠ v) := by
  unfold certify at h
  split at h
  case isFalse => cases h
  rename_i hn
  split at h
  · cases h
  rename_i p hp
  -- a solution of the rows gives one of the projected rows, with the same first number
  have down : ∀ y : List Nat, y.length = n → Sol gs y → (without (hidden + 1) y).length = n - 1 ∧
      Sol (consOf p.project) (without (hidden + 1) y) ∧ at0 (without (hidden + 1) y) 0 = at0 y 0 := fun y hl hy => by
    have hi : hidden + 1 < y.length := by omega
    refine ⟨by have := length_without hi; omega, consOf_holds.mpr ?_, ?_⟩
    · refine (project_iff hp _).mpr ⟨at0 y (hidden + 1), ?_⟩
      rw [insertAt_without hi]; exact rowsOf_holds.mpr hy
    · match y, hi with
      | _ :: _, _ => rfl
  split at h
  · cases h
  · rename_i hs
    cases h
    exact .inr ⟨fun z hz => (nomatch hz), fun y hl hy _ => sides_empty hs (down y hl hy).1 (down y hl hy).2.1⟩
  · rename_i hs
    have := sides_length hs
    rw [List.length_nil] at this
    exact absurd hn (by omega)
  · rename_i u us hs
    have hu := sides_length hs
    rw [List.length_cons] at hu
    split at h
    · cases h
    rename_i es' he
    cases h
    obtain ⟨h1, h2⟩ := entries_get he
    rw [List.getElem?_map]
    by_cases hv : v < u + 1
    · have h2 := h2 v hv
      rw [Nat.zero_add] at h2
      rcases h2 with ⟨y, h3, h4, h5⟩ | ⟨h3, h4⟩
      · refine .inl ⟨insertAt (hidden + 1) (p.witness (v :: y)) (v :: y), by rw [h3]; rfl, ?_, ?_, rfl⟩
        · rw [length_insertAt (by rw [List.length_cons, LE_length h4]; omega), List.length_cons, LE_length h4]; omega
        · exact rowsOf_holds.mp ((split_iff hp).mpr (p.at_witness h5))
      · refine .inr ⟨fun z hz => ?_, fun y hl hy h0 => ?_⟩
        · rw [h3] at hz; cases hz
        obtain ⟨d1, d2, d3⟩ := down y hl hy
        have hc := sides_cover hs d2 d1
        revert d2 d3 hc
        cases without (hidden + 1) y with
        | nil => intro _ _ hc; cases hc
        | cons x ys =>
          intro d2 d3 hc
          have hx : x = v := d3.trans h0
          subst hx
          cases hc with
          | cons _ hc => exact h4 ys hc (consOf_holds.mp d2)
    · refine .inr ⟨fun z hz => ?_, fun y hl hy h0 => ?_⟩
      · rw [List.getElem?_eq_none (by omega)] at hz; cases hz
      · obtain ⟨d1, d2, d3⟩ := down y hl hy
        have hc := sides_cover hs d2 d1
        revert d3 hc
        cases without (hidden + 1) y with
        | nil => intro _ hc; cases hc
        | cons x ys =>
          intro d3 hc
          have hx : x = v := d3.trans h0
          cases hc with
          | cons hc _ => omega

variable {n : Nat} {gs : List Con} {hidden : Nat} {lss : List (List Int)} {work : Nat} {es : Table}

/-- **A point of the table satisfies the original rows**, the hidden number among them, and has the value as its first number. -/
theorem certify_point (h : certify n gs hidden lss work = .table es) {v : Nat} {z : List Nat} (hz : es[v]? = some (some z)) :
    z.length = n ∧ Sol gs z ∧ at0 z 0 = v := by
  rcases certify_cases h v with ⟨z', h1, h2⟩ | ⟨h1, -⟩
  · rw [hz] at h1; cases h1; exact h2
  · exact absurd hz (h1 z)

/-- **The table is exact**: some solution of the original rows has the first number `v` exactly when the table has a point at `v`. A place without a
point excludes the value, and so does being beyond the end of the table. -/
theorem certify_iff (h : certify n gs hidden lss work = .table es) (v : Nat) :
    (∃ y : List Nat, y.length = n ∧ Sol gs y ∧ at0 y 0 = v) ↔ ∃ z, es[v]? = some (some z) := by
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    rcases certify_cases h v with ⟨z, hz, -⟩ | ⟨-, hn⟩
    · exact ⟨z, hz⟩
    · exact absurd h3 (hn y h1 h2)
  · exact fun ⟨z, hz⟩ => ⟨z, certify_point h hz⟩

/-- An unsupported coefficient stops the check, whatever the multipliers and the work. -/
theorem certify_unsupported {u : Unsupported} (hn : hidden + 1 < n) (h : split (hidden + 1) 0 (rowsOf gs) = .error u) :
    certify n gs hidden lss work = .stopped (.unsupported u) := by
  unfold certify; rw [ite_eq_left hn, h]

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable (envIsTotal envIsTotal_iff)
open Cleap.Bridge.SumFibre (numIx num?_inj)
open Cleap.Bridge.AnyWitness (sumBody valueAt?_of_sol)
open Cleap.Bridge.ValueAnswer (reachOk reachOk_sound)
open Cleap.Bridge.M21Point (reachOk_of_valueAt?)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The grammar**: every public value is total, and the result is the first unknown, the innermost one, and nothing else. -/
def FirstResult (ρ : Env Γ) (e : Tm Γ a) : Bool :=
  (envIsTotal ρ && sumBody e) && decide (equation (numIx ρ) 0 e = some (1 :: List.replicate ((system (numIx ρ) 0 e).1 - 1) 0, 0))

theorem dot_first_only (m : Nat) (y : List Nat) : dot (1 :: List.replicate m 0) y = at0 y 0 := by
  cases y with
  | nil => rfl
  | cons x y =>
    have : ∀ (m : Nat) (y : List Nat), dot (List.replicate m 0) y = 0 := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro y
        cases y with
        | nil => rfl
        | cons x y =>
          show (0 : Int) * _ + dot (List.replicate m 0) y = 0
          rw [ih, Int.zero_mul]; rfl
    show (1 : Int) * (x : Int) + dot (List.replicate m 0) y = (x : Int)
    rw [this, Int.one_mul, Int.add_zero]

theorem first_result (h : FirstResult ρ e = true) : (envIsTotal ρ = true ∧ sumBody e = true) ∧
    equation (numIx ρ) 0 e = some (1 :: List.replicate ((system (numIx ρ) 0 e).1 - 1) 0, 0) :=
  let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  ⟨Bool.and_eq_true_iff.mp h1, of_decide_eq_true h2⟩

/-- Numbers for the guards that begin with the value are a member of the request for it, on the original term. -/
theorem reachOk_of_first (hf : FirstResult ρ e = true) {v : Val a} {m : Nat} (hm : v.num? = some m) {y : List Nat}
    (hl : y.length = (system (numIx ρ) 0 e).1) (hy : Sol (system (numIx ρ) 0 e).2 y) (h0 : at0 y 0 = m) :
    reachOk y.reverse ρ e v = true := by
  obtain ⟨⟨h1, h3⟩, he⟩ := first_result hf
  have hz : nums 0 ρ = [] := by cases ρ <;> rfl
  have hr : y.reverse.reverse ++ nums 0 ρ = y := by rw [List.reverse_reverse, hz, List.append_nil]
  obtain ⟨w, hw, hq⟩ := valueAt?_of_sol (us := y.reverse) (Under.zero ρ) ((envIsTotal_iff ρ).mp h1) h3
    (by rw [List.length_reverse]; exact hl) (by rw [hr]; exact hy)
  obtain ⟨m', hm', hd⟩ := hq _ _ he
  rw [hr, dot_first_only] at hd
  have : m' = m := by omega
  subst this
  rw [num?_inj hm hm']
  exact reachOk_of_valueAt? hw

/-- **The values of the term are those of the table**, in the grammar: a total number is a result exactly when the table has a point at it. -/
theorem derives_iff_table (hf : FirstResult ρ e = true)
    (h : certify (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 hidden lss work = .table es)
    {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) : Derives ρ e v ↔ ∃ z, es[m]? = some (some z) := by
  rw [← certify_iff h m]
  constructor
  · intro hd
    obtain ⟨y, m', h1, h2, -, h3, h4⟩ := equation_sol (Under.zero ρ) hv hd (first_result hf).2
    rw [hm] at h3; cases h3
    rw [dot_first_only] at h4
    exact ⟨y, h1, h2, by omega⟩
  · exact fun ⟨y, h1, h2, h3⟩ => (reachOk_sound (reachOk_of_first hf hm h1 h2 h3)).derives

end Cleap.Bridge.M29Range
