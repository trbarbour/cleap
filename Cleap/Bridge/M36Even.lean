import Cleap.Bridge.M29Range

/-!
# Cleap.Bridge.M36Even: a hidden unknown with the coefficients 0, 2 and -2 (step M36, an experiment)

doc/TASK-LEAN-AFTER-588.md M36; doc/reports/REPORT-M36.md. Step M29 takes out a hidden unknown whose coefficients are 0, 1 and -1. With 2 and -2 the
hidden part `2t` is an even number, so a lower and an upper bound need an even number between them. All is stated for a divisor `d > 0`, the same in
all rows; the brief's case is `d = 2`. **No rule and no table reads this module.**

* `splitBy`: the rows by their coefficient, or the first row that has another one.
* `Need`: what is asked of the other unknowns. That is a row, or `parity l u`: *some multiple of `d` lies between the two bounds*.
* `project_iff`: **the needs hold at `y` exactly when some hidden number completes `y` to a solution of the rows.** `witness` is the least such number.
* `no_rows`: **rows alone can't say it**, for `x ≤ 2t ≤ y`, however many there are.
* `empty_iff`: with the remainders of the others fixed, each need is a row again. That costs `d ^ n` cases for `n` unknowns.
* `derives_iff_needs`: the values of a term, where its result is the first unknown.
-/

namespace Cleap.Bridge.M36Even

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff

/-! ## Rounding up -/

/-- The least whole number `t` with `k ≤ d * t`. -/
def ceil (d k : Int) : Int := -(-k / d)

theorem ceil_le_iff {d k t : Int} (hd : 0 < d) : ceil d k ≤ t ↔ k ≤ d * t := by
  have h := Int.le_ediv_iff_mul_le (a := -t) (b := -k) hd
  rw [Int.neg_mul, Int.mul_comm t d] at h
  unfold ceil
  constructor
  · intro h1; have := h.mp (by omega); omega
  · intro h1; have := h.mpr (by omega); omega

theorem le_ceil {d : Int} (hd : 0 < d) (k : Int) : k ≤ d * ceil d k := (ceil_le_iff hd).mp (Int.le_refl _)

/-- A multiple of `d` goes through the rounding. -/
theorem ceil_add {d : Int} (hd : 0 < d) (a k : Int) : ceil d (d * a + k) = a + ceil d k := by
  apply Int.le_antisymm
  · rw [ceil_le_iff hd, Int.mul_add]; have := le_ceil hd k; omega
  · have h : ceil d k ≤ ceil d (d * a + k) - a := by
      rw [ceil_le_iff hd, Int.mul_sub]; have := le_ceil hd (d * a + k); omega
    omega

/-- **It doesn't matter which of the two bounds is rounded.** -/
theorem ceil_swap {d : Int} (hd : 0 < d) (k m : Int) : d * ceil d k + m ≤ 0 ↔ k + d * ceil d m ≤ 0 := by
  have h1 := ceil_le_iff (k := m) (t := -ceil d k) hd
  have h2 := ceil_le_iff (k := k) (t := -ceil d m) hd
  rw [Int.mul_neg] at h1 h2
  constructor
  · intro h; have := h1.mpr (by omega); have := h2.mp (by omega); omega
  · intro h; have := h2.mpr (by omega); have := h1.mp (by omega); omega

/-! ## The rows by their coefficient -/

/-- What the parts say of the hidden number `t` and the others. In `lowers` and `uppers` the coefficients were `-d` and `d`. -/
structure At (d : Nat) (p : Parts) (t : Nat) (y : List Nat) : Prop where
  free : ∀ r ∈ p.free, value r y ≤ 0
  lower : ∀ r ∈ p.lowers, value r y ≤ d * t
  upper : ∀ r ∈ p.uppers, value r y + d * t ≤ 0

/-- The parts, with `i` for the place of the hidden unknown and `j` for the place of the first row, or the first row whose coefficient isn't 0, `d` or `-d`. -/
def splitBy (d i : Nat) : Nat → List Row → Except Unsupported Parts
  | _, [] => .ok ⟨[], [], []⟩
  | j, r :: rows =>
    let s : Row := (without i r.1, r.2)
    if cAt r.1 i = 0 then (splitBy d i (j + 1) rows).map fun p => { p with free := s :: p.free }
    else if cAt r.1 i = -d then (splitBy d i (j + 1) rows).map fun p => { p with lowers := s :: p.lowers }
    else if cAt r.1 i = d then (splitBy d i (j + 1) rows).map fun p => { p with uppers := s :: p.uppers }
    else .error ⟨j, cAt r.1 i⟩

/-- **Nothing is lost**: the parts say what the rows say. -/
theorem splitBy_iff {d i t : Nat} {y : List Nat} : ∀ {rows : List Row} {j : Nat} {p : Parts}, splitBy d i j rows = .ok p →
    (Holds rows (insertAt i t y) ↔ At d p t y)
  | [], _, _, h => by cases h; exact ⟨fun _ => ⟨nofun, nofun, nofun⟩, fun _ => nofun⟩
  | r :: rows, j, p, h => by
    have hd := dot_insertAt i t r.1 y
    have key : ∀ {q : Parts}, splitBy d i (j + 1) rows = .ok q → (Holds (r :: rows) (insertAt i t y) ↔
        cAt r.1 i * t + value (without i r.1, r.2) y ≤ 0 ∧ At d q t y) := fun hq => by
      unfold Holds
      rw [List.forall_mem_cons]
      refine and_congr ?_ (splitBy_iff hq)
      rw [hd, Int.add_assoc]; exact Iff.rfl
    unfold splitBy at h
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
        rw [key hq, hc, Int.neg_mul]
        exact ⟨fun ⟨a, b⟩ => ⟨b.free, List.forall_mem_cons.mpr ⟨by omega, b.lower⟩, b.upper⟩,
          fun b => ⟨by have := b.lower _ (.head _); omega, b.free, fun _ hr => b.lower _ (.tail _ hr), b.upper⟩⟩
      · split at h
        · rename_i hc
          obtain ⟨q, hq, rfl⟩ := map_ok h
          rw [key hq, hc]
          exact ⟨fun ⟨a, b⟩ => ⟨b.free, b.lower, List.forall_mem_cons.mpr ⟨by omega, b.upper⟩⟩,
            fun b => ⟨by have := b.upper _ (.head _); omega, b.free, b.lower, fun _ hr => b.upper _ (.tail _ hr)⟩⟩
        · cases h

/-! ## What is asked of the others -/

/-- **What the others need**: a row, or a multiple of the divisor from the lower bound `l` to the upper bound `u`, where the row of `u` is `u + d t ≤ 0`. -/
inductive Need where
  | row (r : Row)
  | parity (l u : Row)
  deriving DecidableEq, Repr

/-- The lower bound rounded up to a multiple of `d` is still under the upper one. -/
def Need.Holds (d : Nat) (y : List Nat) : Need → Prop
  | .row r => value r y ≤ 0
  | .parity l u => d * ceil d (value l y) + value u y ≤ 0

instance (d : Nat) (y : List Nat) : (q : Need) → Decidable (q.Holds d y)
  | .row _ => inferInstanceAs (Decidable (_ ≤ _))
  | .parity .. => inferInstanceAs (Decidable (_ ≤ _))

/-- **What `parity` means.** -/
theorem parity_iff {d : Nat} (hd : 0 < d) {l u : Row} {y : List Nat} :
    (Need.parity l u).Holds d y ↔ ∃ t : Int, value l y ≤ d * t ∧ value u y + d * t ≤ 0 := by
  have hd' : (0 : Int) < d := Int.ofNat_lt.mpr hd
  refine ⟨fun h => ⟨_, le_ceil hd' _, by have : (d : Int) * ceil d (value l y) + value u y ≤ 0 := h; omega⟩, fun ⟨t, h1, h2⟩ => ?_⟩
  have := Int.mul_le_mul_of_nonneg_left ((ceil_le_iff hd').mpr h1) (Int.le_of_lt hd')
  exact Int.le_trans (Int.add_le_add_right this _) (Int.add_comm .. ▸ h2)

/-- All coefficients are multiples of `d`. -/
def even (d : Nat) (r : Row) : Bool := r.1.all fun c => c % d == 0

theorem even_dot {d : Nat} : ∀ {cs : List Int} (_ : (cs.all fun c => c % (d : Int) == 0) = true) (y : List Nat), ∃ a : Int, dot cs y = d * a
  | [], _, _ => ⟨0, (Int.mul_zero _).symm⟩
  | _ :: _, _, [] => ⟨0, (Int.mul_zero _).symm⟩
  | c :: cs, h, x :: y => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a, ha⟩ := even_dot h2 y
    refine ⟨c / d * x + a, ?_⟩
    have hc : (d : Int) * (c / d) = c := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (beq_iff_eq.mp h1))
    show c * x + dot cs y = _
    rw [ha, Int.mul_add, ← Int.mul_assoc, hc]

/-- **A lower and an upper bound together.** Where one of the two is a multiple of `d` but for its constant, rounding that constant is enough, and the
result is a row. Only two bounds that both have other coefficients need `parity`. -/
def join (d : Nat) (l u : Row) : Need :=
  if even d l then .row (plus l.1 u.1, d * ceil d l.2 + u.2)
  else if even d u then .row (plus l.1 u.1, l.2 + d * ceil d u.2)
  else .parity l u

theorem join_iff {d : Nat} (hd : 0 < d) (l u : Row) (y : List Nat) : (join d l u).Holds d y ↔ (Need.parity l u).Holds d y := by
  have hd' : (0 : Int) < d := Int.ofNat_lt.mpr hd
  unfold join
  split
  · rename_i h
    obtain ⟨a, ha⟩ := even_dot h y
    show dot (plus l.1 u.1) y + (d * ceil d l.2 + u.2) ≤ 0 ↔ (d : Int) * ceil d (dot l.1 y + l.2) + (dot u.1 y + u.2) ≤ 0
    rw [dot_plus, ha, ceil_add hd', Int.mul_add]
    constructor <;> intro h <;> omega
  · split
    · rename_i h
      obtain ⟨a, ha⟩ := even_dot h y
      show dot (plus l.1 u.1) y + (l.2 + d * ceil d u.2) ≤ 0 ↔ (d : Int) * ceil d (dot l.1 y + l.2) + (dot u.1 y + u.2) ≤ 0
      rw [ceil_swap hd', dot_plus, ha, ceil_add hd', Int.mul_add]
      constructor <;> intro h <;> omega
    · exact Iff.rfl

/-- **The needs of the others**: the rows without the hidden unknown, each upper bound against zero, and each lower bound against each upper. -/
def needs (d : Nat) (p : Parts) : List Need :=
  (p.free ++ p.uppers).map .row ++ p.lowers.flatMap fun l => p.uppers.map (join d l)

def AllHold (d : Nat) (qs : List Need) (y : List Nat) : Prop := ∀ q ∈ qs, q.Holds d y

instance (d : Nat) (qs : List Need) (y : List Nat) : Decidable (AllHold d qs y) := inferInstanceAs (Decidable (∀ q ∈ qs, q.Holds d y))

/-! ## The witness -/

/-- The largest of the lower bounds, each divided by `d` and rounded up, zero among them. -/
def largest (d : Nat) (y : List Nat) : List Row → Nat
  | [] => 0
  | r :: rows => max (ceil d (value r y)).toNat (largest d y rows)

/-- **The common witness.** -/
def witness (d : Nat) (p : Parts) (y : List Nat) : Nat := largest d y p.lowers

theorem ceil_le_largest {d : Nat} {y : List Nat} : ∀ {rows : List Row}, ∀ r ∈ rows, ceil d (value r y) ≤ largest d y rows
  | r :: rows, s, hs => by
    unfold largest
    cases hs with
    | head => omega
    | tail _ hs => have := ceil_le_largest (d := d) (y := y) s hs; omega

theorem largest_le {d : Nat} {y : List Nat} {t : Nat} : ∀ {rows : List Row}, (∀ r ∈ rows, ceil d (value r y) ≤ t) → largest d y rows ≤ t
  | [], _ => Nat.zero_le t
  | r :: rows, h => by
    have h1 := h r (.head _)
    have h2 := largest_le fun s hs => h s (.tail _ hs)
    unfold largest; omega

theorem largest_mem {d : Nat} {y : List Nat} : ∀ (rows : List Row), largest d y rows = 0 ∨ ∃ r ∈ rows, (largest d y rows : Int) = ceil d (value r y)
  | [] => .inl rfl
  | r :: rows => by
    unfold largest
    by_cases h : largest d y rows ≤ (ceil d (value r y)).toNat
    · by_cases h0 : (ceil d (value r y)).toNat = 0
      · exact .inl (by omega)
      · exact .inr ⟨r, .head _, by omega⟩
    · rcases largest_mem (d := d) (y := y) rows with h0 | ⟨s, hs, he⟩
      · exact .inl (by omega)
      · exact .inr ⟨s, .tail _ hs, by omega⟩

/-! ## The equivalence -/

/-- **From the rows to the needs.** -/
theorem At.needs {d : Nat} (hd : 0 < d) {p : Parts} {t : Nat} {y : List Nat} (h : At d p t y) : AllHold d (needs d p) y := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hr with hr | hr
    · exact h.free r hr
    · have h1 := h.upper r hr
      have h2 : (0 : Int) ≤ d * t := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      show value r y ≤ 0
      omega
  · obtain ⟨l, hl, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact (join_iff hd l u y).mpr ((parity_iff hd).mpr ⟨t, h.lower l hl, h.upper u hu⟩)

/-- **From the needs to the rows**: one number serves all of them. -/
theorem at_witness {d : Nat} (hd : 0 < d) {p : Parts} {y : List Nat} (h : AllHold d (needs d p) y) : At d p (witness d p y) y where
  free r hr := h (.row r) (List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_append_left _ hr, rfl⟩))
  lower r hr := (ceil_le_iff (Int.ofNat_lt.mpr hd)).mp (ceil_le_largest r hr)
  upper u hu := by
    unfold witness
    rcases largest_mem (d := d) (y := y) p.lowers with hz | ⟨l, hl, he⟩
    · have : value u y ≤ 0 := h (.row u) (List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_append_right _ hu, rfl⟩))
      rw [hz, Int.natCast_zero, Int.mul_zero]; omega
    · have : (d : Int) * ceil d (value l y) + value u y ≤ 0 :=
        (join_iff hd l u y).mp (h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨u, hu, rfl⟩⟩)))
      rw [he]; omega

/-- It is the least number that works. -/
theorem At.witness_least {d : Nat} (hd : 0 < d) {p : Parts} {t : Nat} {y : List Nat} (h : At d p t y) : witness d p y ≤ t :=
  largest_le fun r hr => (ceil_le_iff (Int.ofNat_lt.mpr hd)).mpr (h.lower r hr)

/-- **The projection is exact**: the needs hold at `y` exactly when some hidden number completes `y` to a solution of the rows. -/
theorem project_iff {d i j : Nat} (hd : 0 < d) {rows : List Row} {p : Parts} (h : splitBy d i j rows = .ok p) (y : List Nat) :
    AllHold d (needs d p) y ↔ ∃ t, Holds rows (insertAt i t y) :=
  ⟨fun hy => ⟨_, (splitBy_iff h).mpr (at_witness hd hy)⟩, fun ⟨_, ht⟩ => ((splitBy_iff h).mp ht).needs hd⟩

/-! ## Rows alone can't say it -/

/-- What rows allow at two points, they allow half way between them. -/
theorem halfway (r : Row) : value r [0, 0] + value r [2, 2] = 2 * value r [1, 1] := by
  obtain ⟨cs, k⟩ := r
  match cs with
  | [] => show (0 : Int) + k + (0 + k) = 2 * (0 + k); omega
  | [a] => show a * 0 + 0 + k + (a * 2 + 0 + k) = 2 * (a * 1 + 0 + k); omega
  | a :: b :: _ => show a * 0 + (b * 0 + dot _ []) + k + (a * 2 + (b * 2 + dot _ []) + k) = 2 * (a * 1 + (b * 1 + dot _ []) + k); omega

/-- **No list of rows says `x ≤ 2t ≤ y` for the others.** It holds at (0, 0) and at (2, 2), and not at (1, 1), and rows can't tell these apart. -/
theorem no_rows : ¬ ∃ rows : List Row, ∀ x y : Nat, Holds rows [x, y] ↔ ∃ t : Nat, x ≤ 2 * t ∧ 2 * t ≤ y := fun ⟨rows, h⟩ => by
  have h0 := (h 0 0).mpr ⟨0, by omega, by omega⟩
  have h2 := (h 2 2).mpr ⟨1, by omega, by omega⟩
  obtain ⟨t, h3, h4⟩ := (h 1 1).mp fun r hr => by
    have a : value r [0, 0] ≤ 0 := h0 r hr
    have b : value r [2, 2] ≤ 0 := h2 r hr
    have := halfway r
    show value r [1, 1] ≤ 0
    omega
  omega

/-! ## Rows again, for fixed remainders -/

/-- The numbers with the remainders `c` and the quotients `z`. -/
def stretch (d : Nat) : (c z : List Nat) → List Nat
  | c :: cs, z :: zs => (d * z + c) :: stretch d cs zs
  | _, _ => []

theorem dot_stretch {d : Nat} : ∀ (cs : List Int) {c z : List Nat}, c.length = z.length →
    dot cs (stretch d c z) = dot (cs.map (d * ·)) z + dot cs c
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | a :: cs, c :: cl, z :: zl, h => by
    show a * ((d * z + c : Nat) : Int) + dot cs (stretch d cl zl) = d * a * z + dot (cs.map (d * ·)) zl + (a * c + dot cs cl)
    rw [dot_stretch cs (Nat.succ.inj h), Int.natCast_add, Int.natCast_mul, Int.mul_add, ← Int.mul_assoc, Int.mul_comm a d]
    omega

theorem dot_scale {d : Nat} : ∀ (cs : List Int) (z : List Nat), dot (cs.map ((d : Int) * ·)) z = d * dot cs z
  | [], _ => (Int.mul_zero _).symm
  | _ :: _, [] => (Int.mul_zero _).symm
  | a :: cs, x :: z => by
    show d * a * (x : Int) + dot (cs.map (d * ·)) z = d * (a * x + dot cs z)
    rw [dot_scale cs z, Int.mul_add, Int.mul_assoc]

/-- A need as a row about the quotients. -/
def Need.fixed (d : Nat) (c : List Nat) : Need → Row
  | .row r => (r.1.map (d * ·), value r c)
  | .parity l u => (plus (l.1.map (d * ·)) (u.1.map (d * ·)), d * ceil d (value l c) + value u c)

/-- **With the remainders fixed, a need is one row.** -/
theorem fixed_iff {d : Nat} (hd : 0 < d) {c z : List Nat} (hl : c.length = z.length) (q : Need) :
    q.Holds d (stretch d c z) ↔ value (q.fixed d c) z ≤ 0 := by
  cases q with
  | row r =>
    show dot r.1 (stretch d c z) + r.2 ≤ 0 ↔ dot (r.1.map (d * ·)) z + (dot r.1 c + r.2) ≤ 0
    rw [dot_stretch _ hl, Int.add_assoc]
  | parity l u =>
    show (d : Int) * ceil d (dot l.1 (stretch d c z) + l.2) + (dot u.1 (stretch d c z) + u.2) ≤ 0 ↔
      dot (plus (l.1.map (d * ·)) (u.1.map (d * ·))) z + (d * ceil d (dot l.1 c + l.2) + (dot u.1 c + u.2)) ≤ 0
    rw [dot_stretch _ hl, dot_stretch _ hl, dot_plus, dot_scale l.1, Int.add_assoc, ceil_add (Int.ofNat_lt.mpr hd), Int.mul_add]
    constructor <;> intro h <;> omega

/-- The lists of `n` remainders. -/
def classes (d : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range d).flatMap fun c => (classes d n).map (c :: ·)

theorem mem_classes {d : Nat} : ∀ {n : Nat} {c : List Nat}, c ∈ classes d n ↔ c.length = n ∧ ∀ x ∈ c, x < d
  | 0, c => by
    constructor
    · intro h; cases List.mem_singleton.mp h; exact ⟨rfl, nofun⟩
    · rintro ⟨h, -⟩; cases List.eq_nil_of_length_eq_zero h; exact .head _
  | n + 1, c => by
    constructor
    · intro h
      obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
      obtain ⟨c', hc, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := mem_classes.mp hc
      exact ⟨congrArg (· + 1) h1, List.forall_mem_cons.mpr ⟨List.mem_range.mp hx, h2⟩⟩
    · rintro ⟨h1, h2⟩
      cases c with
      | nil => cases h1
      | cons x c =>
        exact List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (h2 x (.head _)),
          List.mem_map.mpr ⟨c, mem_classes.mpr ⟨Nat.succ.inj h1, fun y hy => h2 y (.tail _ hy)⟩, rfl⟩⟩

/-- **What it costs**: `d ^ n` cases, each with as many rows as there are needs. -/
theorem classes_length (d : Nat) : ∀ n : Nat, (classes d n).length = d ^ n
  | 0 => rfl
  | n + 1 => by
    have key : ∀ xs : List Nat, (xs.flatMap fun c => (classes d n).map (c :: ·)).length = xs.length * d ^ n := fun xs => by
      induction xs with
      | nil => exact (Nat.zero_mul _).symm
      | cons x xs ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, classes_length d n, List.length_cons, Nat.succ_mul, Nat.add_comm]
    show ((List.range d).flatMap _).length = _
    rw [key, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem stretch_self {d : Nat} : ∀ y : List Nat, stretch d (y.map (· % d)) (y.map (· / d)) = y
  | [] => rfl
  | x :: y => by
    show (d * (x / d) + x % d) :: stretch d (y.map (· % d)) (y.map (· / d)) = x :: y
    rw [Nat.div_add_mod, stretch_self y]

theorem stretch_length {d : Nat} : ∀ {c z : List Nat}, c.length = z.length → (stretch d c z).length = z.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (stretch_length (Nat.succ.inj h))

/-- **The needs as rows, case by case**: they have a solution in `n` numbers exactly when the rows of one of the `d ^ n` cases have one. So each finder for
rows can go on from here. -/
theorem empty_iff {d : Nat} (hd : 0 < d) (qs : List Need) (n : Nat) :
    (∃ y : List Nat, y.length = n ∧ AllHold d qs y) ↔ ∃ c ∈ classes d n, ∃ z : List Nat, z.length = n ∧ Holds (qs.map (·.fixed d c)) z := by
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨y.map (· % d), mem_classes.mpr ⟨by rw [List.length_map, hy], fun x hx => ?_⟩, y.map (· / d), by rw [List.length_map, hy], fun r hr => ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx; exact Nat.mod_lt _ hd
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      refine (fixed_iff hd (by rw [List.length_map, List.length_map]) q).mp ?_
      rw [stretch_self]; exact h q hq
  · rintro ⟨c, hc, z, hz, h⟩
    have hl : c.length = z.length := (mem_classes.mp hc).1.trans hz.symm
    exact ⟨stretch d c z, (stretch_length hl).trans hz, fun q hq => (fixed_iff hd hl q).mpr (h _ (List.mem_map.mpr ⟨q, hq, rfl⟩))⟩

/-! ## The driver -/

/-- Why nothing was taken out. **None of these says anything about the rows.** -/
inductive Stop where
  | divisorZero
  /-- The hidden unknown isn't one of the `unknowns`. -/
  | place (unknowns : Nat)
  | unsupported (why : Unsupported)
  deriving DecidableEq, Repr

/-- **The unknown at `i` taken out** of the rows of `n` unknowns, where its coefficients are 0, `d` and `-d`. -/
def takeOut (d n i : Nat) (rows : List Row) : Except Stop Parts :=
  if d = 0 then .error .divisorZero
  else if n ≤ i then .error (.place n)
  else match splitBy d i 0 rows with
    | .error why => .error (.unsupported why)
    | .ok p => .ok p

theorem takeOut_ok {d n i : Nat} {rows : List Row} {p : Parts} (h : takeOut d n i rows = .ok p) : 0 < d ∧ i < n ∧ splitBy d i 0 rows = .ok p := by
  unfold takeOut at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hs; cases h; exact ⟨by omega, by omega, hs⟩

/-- **The driver is exact.** -/
theorem takeOut_iff {d n i : Nat} {rows : List Row} {p : Parts} (h : takeOut d n i rows = .ok p) (y : List Nat) :
    AllHold d (needs d p) y ↔ ∃ t, Holds rows (insertAt i t y) := project_iff (takeOut_ok h).1 (takeOut_ok h).2.2 y

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

section Term

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The values of the term, from the needs**, in step M29's grammar, where the first unknown is the result. The hidden one is another, at `i + 1`. -/
theorem derives_iff_needs (hf : FirstResult ρ e = true) {d i : Nat} {p : Parts}
    (h : takeOut d (system (numIx ρ) 0 e).1 (i + 1) (rowsOf (system (numIx ρ) 0 e).2) = .ok p) {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) :
    Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 2 = (system (numIx ρ) 0 e).1 ∧ AllHold d (needs d p) (m :: ys) := by
  have hi := (takeOut_ok h).2.1
  constructor
  · intro hd
    obtain ⟨y, m', h1, h2, -, h3, h4⟩ := equation_sol (Under.zero ρ) hv hd (first_result hf).2
    rw [hm] at h3; cases h3
    rw [dot_first_only] at h4
    cases y with
    | nil => rw [← h1] at hi; exact absurd hi (Nat.not_lt_zero _)
    | cons x ys =>
      have hx : x = m := by have : at0 (x :: ys) 0 = x := rfl; omega
      subst hx
      have hi' : i < ys.length := by rw [← h1, List.length_cons] at hi; omega
      refine ⟨without i ys, by have := length_without hi'; rw [← h1, List.length_cons]; omega, (takeOut_iff h _).mpr ⟨at0 ys i, ?_⟩⟩
      have := insertAt_without hi'
      show Holds _ (x :: insertAt i (at0 ys i) (without i ys))
      rw [this]; exact rowsOf_holds.mpr h2
  · rintro ⟨ys, hl, hn⟩
    obtain ⟨t, ht⟩ := (takeOut_iff h _).mp hn
    have hlen : (insertAt (i + 1) t (m :: ys)).length = (system (numIx ρ) 0 e).1 := by
      rw [length_insertAt (by rw [List.length_cons]; omega), List.length_cons]; omega
    exact (reachOk_sound (reachOk_of_first hf hm hlen (rowsOf_holds.mp ht) rfl)).derives

end Term

end Cleap.Bridge.M36Even
