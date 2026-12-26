import Cleap.Bridge.M30Bound
import Cleap.Bridge.M44Scale

/-!
# Cleap.Bridge.M60Redundant: a condition on a remainder that says nothing new (step M60, an experiment)

doc/TASK-LEAN-AFTER-692.md M60; doc/reports/REPORT-M60.md. When a hidden unknown is taken out, step M36 and step M44 leave rows for the others, and
conditions `parity l u`: a multiple of `d` lies between two bounds. Such a condition is dropped here where it follows from the rows that are left. The
evidence is step M23's: derivations, checked again. **No rule and no table reads this module.**

* `width_enough`: an interval of the width `d - 1` has a multiple. `width_sharp`: no smaller width is enough.
* `multiple_enough`: so has one with a given multiple in it, `d` times a sum of the others. `a ≤ 2t ≤ 3a` needs this: its width is 0 at `a = 0`.
* `gap_iff`: **the exact test.** The condition fails at `y` just when some natural number `q` satisfies two more rows with `y`. So it follows from the rows
  exactly when the rows with these two have no solution (`redundant_iff`). That is one question for the known finders, and a solution of it shows that
  the condition is needed.
* `Reason`, `Reason.check`: evidence of these three kinds. `check_sound`.
* `slim`: the needs without the conditions that have accepted evidence. `slim_iff`: they say the same. **Only rows are premises**, and no row is dropped, so
  two conditions can't justify each other.
* `slim_exact`, `slim_witness`: about the original rows, with one hidden number for all bounds. `derives_iff_slim`: the values of a term.
* `settle`: a search for evidence with step M30's finder. It isn't trusted.
-/

namespace Cleap.Bridge.M60Redundant

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Derivation Refused)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop Reply
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale

/-! ## A natural number is enough -/

/-- **The restriction to natural numbers.** The hidden number isn't negative. The condition itself speaks of whole numbers, and the row `value u y ≤ 0`, which
the needs have for each upper bound, makes up the difference. -/
theorem parity_natural {d : Nat} (hd : 0 < d) {l u : Row} {y : List Nat} :
    (Need.parity l u).Holds d y ∧ value u y ≤ 0 ↔ ∃ t : Nat, value l y ≤ d * t ∧ value u y + d * t ≤ 0 := by
  have hd' : (0 : Int) < d := Int.ofNat_lt.mpr hd
  constructor
  · rintro ⟨h, hu⟩
    have h : (d : Int) * ceil d (value l y) + value u y ≤ 0 := h
    have hl := le_ceil hd' (value l y)
    by_cases h0 : 0 ≤ ceil d (value l y)
    · refine ⟨(ceil d (value l y)).toNat, ?_⟩
      rw [Int.toNat_of_nonneg h0]; exact ⟨hl, by omega⟩
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd') (Int.le_of_lt (Int.not_le.mp h0))
      refine ⟨0, ?_⟩
      rw [Int.natCast_zero, Int.mul_zero]; exact ⟨by omega, by omega⟩
  · rintro ⟨t, h1, h2⟩
    have : (0 : Int) ≤ d * t := Int.mul_nonneg (Int.le_of_lt hd') (Int.natCast_nonneg t)
    exact ⟨(parity_iff hd).mpr ⟨t, h1, h2⟩, by omega⟩

/-! ## Two sufficient tests -/

/-- Rounding up adds less than `d`. -/
theorem ceil_lt {d : Int} (hd : 0 < d) (k : Int) : d * ceil d k < k + d := by
  have h := mt (ceil_le_iff (k := k) (t := ceil d k - 1) hd).mpr (by omega)
  rw [Int.mul_sub, Int.mul_one] at h
  omega

/-- **The width test**: from `l` to the upper bound there are at least `d` whole numbers, so one of them is a multiple of `d`. -/
theorem width_enough {d : Nat} (hd : 0 < d) {l u : Row} {y : List Nat} (h : value l y + value u y + (d - 1) ≤ 0) : (Need.parity l u).Holds d y := by
  have := ceil_lt (Int.ofNat_lt.mpr hd) (value l y)
  show (d : Int) * ceil d (value l y) + value u y ≤ 0
  omega

/-- **No smaller width is enough**: for each `w` below `d - 1` there is an interval of the width `w` without a multiple of `d`. -/
theorem width_sharp {d w : Nat} (hw : w + 1 < d) : ∃ l u : Row, value l [] + value u [] + w = 0 ∧ ¬ (Need.parity l u).Holds d [] := by
  refine ⟨([], 1), ([], -(1 + w)), by show (0 : Int) + 1 + (0 + -(1 + w)) + w = 0; omega, fun h => ?_⟩
  obtain ⟨t, h1, h2⟩ := (parity_iff (by omega)).mp h
  have h1 : (0 : Int) + 1 ≤ d * t := h1
  have h2 : (0 : Int) + -(1 + w) + d * t ≤ 0 := h2
  have hd : (0 : Int) < d := by omega
  by_cases ht : t ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd) ht; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (Int.le_of_lt hd); omega

/-- **The test with a given multiple**, `d` times the value of `m`. -/
theorem multiple_enough {d : Nat} (hd : 0 < d) {l u m : Row} {y : List Nat} (h1 : value l y ≤ d * value m y) (h2 : value u y + d * value m y ≤ 0) :
    (Need.parity l u).Holds d y := (parity_iff hd).mpr ⟨_, h1, h2⟩

/-! ## The exact test -/

/-- **The condition fails just when some multiple of `d` is above the upper bound and less than `d` above the lower one**, and with `U ≤ 0` that is `d` times a natural
number. -/
theorem escape_iff {d : Nat} (hd : 0 < d) {L U : Int} (hU : U ≤ 0) : (∃ q : Nat, d * q ≤ L + (d - 1) ∧ 1 ≤ U + d * q) ↔ ¬ d * ceil d L + U ≤ 0 := by
  have hd' : (0 : Int) < d := Int.ofNat_lt.mpr hd
  have hl := le_ceil hd' L
  have hc := ceil_lt hd' L
  constructor
  · rintro ⟨q, h1, h2⟩ h
    have : (q : Int) ≤ ceil d L := Int.not_lt.mp fun hq => by
      have := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hq) (Int.le_of_lt hd')
      rw [Int.mul_add, Int.mul_one] at this; omega
    have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hd')
    omega
  · intro h
    have h0 : 0 ≤ ceil d L := Int.not_lt.mp fun hq => by
      have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd') (Int.le_of_lt hq); omega
    exact ⟨(ceil d L).toNat, by rw [Int.toNat_of_nonneg h0]; omega, by rw [Int.toNat_of_nonneg h0]; omega⟩

/-- A row that says `0 < value r y`. -/
def fails (r : Row) : Row := (r.1.map (-·), 1 - r.2)

theorem value_fails (r : Row) (y : List Nat) : value (fails r) y = 1 - value r y := by
  show dot (r.1.map (-·)) y + (1 - r.2) = 1 - (dot r.1 y + r.2)
  rw [dot_neg]; omega

/-- **The rows with two more**, about a number `q` before the others: `d q ≤ l + (d - 1)` and `1 ≤ u + d q`. -/
def gapRows (d : Nat) (rows : List Row) (l u : Row) : List Row :=
  ((d : Int) :: l.1.map (-·), -l.2 - (d - 1)) :: (-(d : Int) :: u.1.map (-·), 1 - u.2) :: rows.map fun r => (0 :: r.1, r.2)

theorem gapRows_holds {d : Nat} {rows : List Row} {l u : Row} {q : Nat} {y : List Nat} :
    Holds (gapRows d rows l u) (q :: y) ↔ Holds rows y ∧ d * q ≤ value l y + (d - 1) ∧ 1 ≤ value u y + d * q := by
  have h1 : dot ((d : Int) :: l.1.map (-·)) (q :: y) + (-l.2 - (d - 1)) ≤ 0 ↔ (d : Int) * q ≤ value l y + (d - 1) := by
    show (d : Int) * q + dot (l.1.map (-·)) y + (-l.2 - (d - 1)) ≤ 0 ↔ (d : Int) * q ≤ dot l.1 y + l.2 + (d - 1)
    rw [dot_neg]; constructor <;> intro h <;> omega
  have h2 : dot (-(d : Int) :: u.1.map (-·)) (q :: y) + (1 - u.2) ≤ 0 ↔ 1 ≤ value u y + d * q := by
    show -(d : Int) * q + dot (u.1.map (-·)) y + (1 - u.2) ≤ 0 ↔ 1 ≤ dot u.1 y + u.2 + d * q
    rw [dot_neg, Int.neg_mul]; constructor <;> intro h <;> omega
  have h3 : ∀ r : Row, dot (0 :: r.1) (q :: y) + r.2 = dot r.1 y + r.2 := fun r => by
    show (0 : Int) * q + dot r.1 y + r.2 = _
    rw [Int.zero_mul, Int.zero_add]
  constructor
  · intro h
    refine ⟨fun r hr => ?_, h1.mp (h _ (.head _)), h2.mp (h _ (.tail _ (.head _)))⟩
    rw [← h3]; exact h _ (.tail _ (.tail _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  · rintro ⟨h, a, b⟩ r hr
    cases hr with
    | head => exact h1.mpr a
    | tail _ hr => cases hr with
      | head => exact h2.mpr b
      | tail _ hr =>
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        show dot (0 :: s.1) (q :: y) + s.2 ≤ 0
        rw [h3]; exact h s hs

/-- **Where the rows hold, the condition fails exactly when some `q` satisfies the two rows more.** The row of the upper bound must be among the rows. -/
theorem gap_iff {d : Nat} (hd : 0 < d) {rows : List Row} {l u : Row} (hu : u ∈ rows) (y : List Nat) :
    (∃ q, Holds (gapRows d rows l u) (q :: y)) ↔ Holds rows y ∧ ¬ (Need.parity l u).Holds d y := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨h, a, b⟩ := gapRows_holds.mp h
    exact ⟨h, (escape_iff hd (h u hu)).mp ⟨q, a, b⟩⟩
  · rintro ⟨h, hn⟩
    obtain ⟨q, a, b⟩ := (escape_iff hd (h u hu)).mpr hn
    exact ⟨q, gapRows_holds.mpr ⟨h, a, b⟩⟩

/-- The condition follows from the rows. -/
def Redundant (d : Nat) (rows : List Row) (l u : Row) : Prop := ∀ y, Holds rows y → (Need.parity l u).Holds d y

/-- **The test is exact**: the condition says nothing new just when these rows have no solution. -/
theorem redundant_iff {d : Nat} (hd : 0 < d) {rows : List Row} {l u : Row} (hu : u ∈ rows) :
    Redundant d rows l u ↔ ¬ ∃ q y, Holds (gapRows d rows l u) (q :: y) := by
  constructor
  · rintro h ⟨q, y, hq⟩
    have := (gap_iff hd hu y).mp ⟨q, hq⟩
    exact this.2 (h y this.1)
  · exact fun h y hy => Decidable.not_not.mp fun hn => h (let ⟨q, hq⟩ := (gap_iff hd hu y).mpr ⟨hy, hn⟩; ⟨q, y, hq⟩)

/-! ## Evidence -/

/-- `value l y + value u y + (d - 1)`, as a row. -/
def widthRow (d : Nat) (l u : Row) : Row := (plus l.1 u.1, l.2 + u.2 + (d - 1))

/-- `value l y - d · value m y`, as a row. -/
def belowRow (d : Nat) (l m : Row) : Row := (plus l.1 (m.1.map (-(d : Int) * ·)), l.2 - d * m.2)

/-- `value u y + d · value m y`, as a row. -/
def aboveRow (d : Nat) (u m : Row) : Row := (plus u.1 (m.1.map ((d : Int) * ·)), u.2 + d * m.2)

theorem dot_times (c : Int) : ∀ (cs : List Int) (y : List Nat), dot (cs.map (c * ·)) y = c * dot cs y
  | [], _ => (Int.mul_zero _).symm
  | _ :: _, [] => (Int.mul_zero _).symm
  | a :: cs, x :: y => by
    show c * a * (x : Int) + dot (cs.map (c * ·)) y = c * (a * x + dot cs y)
    rw [dot_times c cs y, Int.mul_add, Int.mul_assoc]

theorem value_widthRow (d : Nat) (l u : Row) (y : List Nat) : value (widthRow d l u) y = value l y + value u y + (d - 1) := by
  show dot (plus l.1 u.1) y + (l.2 + u.2 + (d - 1)) = dot l.1 y + l.2 + (dot u.1 y + u.2) + (d - 1)
  rw [dot_plus]; omega

theorem value_belowRow (d : Nat) (l m : Row) (y : List Nat) : value (belowRow d l m) y = value l y - d * value m y := by
  show dot (plus l.1 (m.1.map (-(d : Int) * ·))) y + (l.2 - d * m.2) = dot l.1 y + l.2 - d * (dot m.1 y + m.2)
  rw [dot_plus, dot_times, Int.mul_add, Int.neg_mul]; omega

theorem value_aboveRow (d : Nat) (u m : Row) (y : List Nat) : value (aboveRow d u m) y = value u y + d * value m y := by
  show dot (plus u.1 (m.1.map ((d : Int) * ·))) y + (u.2 + d * m.2) = dot u.1 y + u.2 + d * (dot m.1 y + m.2)
  rw [dot_plus, dot_times, Int.mul_add]; omega

/-- The rows, and one that says that `r` fails. A derivation about them shows that `r` follows. -/
def against (rows : List Row) (r : Row) : List Row := fails r :: rows

/-- **What an accepted derivation says**: the row follows from the others, for natural numbers. -/
theorem follows {n : Nat} {rows : List Row} {r : Row} {D : Derivation} (h : M23Round.check n (consOf (against rows r)) D = none) {y : List Nat}
    (hy : Holds rows y) : value r y ≤ 0 := Int.not_lt.mp fun h0 => by
  refine M23Round.check_sound (y := y) h (consOf_holds.mpr fun s hs => ?_)
  cases hs with
  | head => show value (fails r) y ≤ 0; rw [value_fails]; omega
  | tail _ hs => exact hy s hs

/-- **Why a condition says nothing new**, with step M23's derivations. In each of them row 0, and for `gap` row 1 too, is what was put before the rows. -/
inductive Reason where
  /-- The interval always has the width `d - 1`. -/
  | width (D : Derivation)
  /-- `d` times the value of `m` always lies in the interval. -/
  | multiple (m : Row) (below above : Derivation)
  /-- The rows of the exact test have no solution. It has one unknown more, the first one. -/
  | gap (D : Derivation)
  deriving DecidableEq, Repr

/-- Why evidence is refused. -/
inductive Fault where
  | divisorZero
  /-- The row of the upper bound isn't among the rows, so natural numbers aren't enough for the exact test. -/
  | noUpper
  | width (why : Refused)
  | below (why : Refused)
  | above (why : Refused)
  | gap (why : Refused)
  deriving DecidableEq, Repr

/-- **The check of the evidence**, for rows of `n` unknowns: nothing where it is accepted. -/
def Reason.check (d n : Nat) (rows : List Row) (l u : Row) (w : Reason) : Option Fault :=
  if d = 0 then some .divisorZero else match w with
  | .width D => (M23Round.check n (consOf (against rows (widthRow d l u))) D).map .width
  | .multiple m D E => match M23Round.check n (consOf (against rows (belowRow d l m))) D with
    | some why => some (.below why)
    | none => (M23Round.check n (consOf (against rows (aboveRow d u m))) E).map .above
  | .gap D => if u ∈ rows then (M23Round.check (n + 1) (consOf (gapRows d rows l u)) D).map .gap else some .noUpper

/-- **Accepted evidence is right.** -/
theorem check_sound {d n : Nat} {rows : List Row} {l u : Row} {w : Reason} (h : w.check d n rows l u = none) : Redundant d rows l u := by
  unfold Reason.check at h
  split at h
  · cases h
  · rename_i hd
    have hd := Nat.pos_of_ne_zero hd
    split at h
    · intro y hy
      have := follows (Option.map_eq_none_iff.mp h) hy
      rw [value_widthRow] at this
      exact width_enough hd this
    · split at h
      · cases h
      · rename_i h1
        intro y hy
        have h1 := follows h1 hy
        have h2 := follows (Option.map_eq_none_iff.mp h) hy
        rw [value_belowRow] at h1
        rw [value_aboveRow] at h2
        exact multiple_enough hd (Int.le_of_sub_nonpos h1) h2
    · split at h
      · rename_i hu
        exact (redundant_iff hd hu).mpr fun ⟨q, y, hq⟩ => M23Round.check_sound (Option.map_eq_none_iff.mp h) (consOf_holds.mpr hq)
      · cases h

/-- **Numbers for which the rows hold and the condition fails rule all evidence out.** So the condition is needed beside these rows. -/
theorem no_reason {d n : Nat} {rows : List Row} {l u : Row} {y : List Nat} (hy : Holds rows y) (hn : ¬ (Need.parity l u).Holds d y) (w : Reason) :
    (w.check d n rows l u).isSome = true := by
  cases h : w.check d n rows l u with
  | some _ => rfl
  | none => exact absurd (check_sound h y hy) hn

/-! ## The needs without what says nothing new -/

/-- The rows among the needs. -/
def rowsIn : List Need → List Row
  | [] => []
  | .row r :: qs => r :: rowsIn qs
  | .parity .. :: qs => rowsIn qs

theorem mem_rowsIn {r : Row} : ∀ {qs : List Need}, r ∈ rowsIn qs ↔ .row r ∈ qs
  | [] => ⟨nofun, nofun⟩
  | .row s :: qs => by
    show r ∈ s :: rowsIn qs ↔ _
    rw [List.mem_cons, List.mem_cons, mem_rowsIn, Need.row.injEq]
  | .parity l u :: qs => by
    show r ∈ rowsIn qs ↔ _
    rw [List.mem_cons, mem_rowsIn]
    exact ⟨.inr, fun h => h.elim nofun id⟩

/-- Whether a need stays. A row always does. -/
def stays (d n : Nat) (rows : List Row) (why : Row → Row → Option Reason) : Need → Bool
  | .row _ => true
  | .parity l u => match why l u with
    | none => true
    | some w => (w.check d n rows l u).isSome

/-- **The needs without the conditions that have accepted evidence**, in their order. The evidence comes from `why`, which may say anything: where it has none, or
where it is refused, the condition stays. The premises are the rows, which all stay. -/
def slim (d n : Nat) (why : Row → Row → Option Reason) (qs : List Need) : List Need := qs.filter (stays d n (rowsIn qs) why)

/-- **No row is dropped.** -/
theorem row_slim {d n : Nat} {why : Row → Row → Option Reason} {qs : List Need} {r : Row} : .row r ∈ slim d n why qs ↔ .row r ∈ qs := by
  unfold slim
  rw [List.mem_filter]; exact ⟨And.left, fun h => ⟨h, rfl⟩⟩

/-- **The needs that stay say what all of them say**, whatever `why` is. -/
theorem slim_iff {d n : Nat} {why : Row → Row → Option Reason} {qs : List Need} {y : List Nat} : AllHold d (slim d n why qs) y ↔ AllHold d qs y := by
  constructor
  · intro h q hq
    by_cases hs : stays d n (rowsIn qs) why q = true
    · exact h q (List.mem_filter.mpr ⟨hq, hs⟩)
    · cases q with
      | row r => exact absurd rfl hs
      | parity l u =>
        unfold stays at hs
        dsimp only at hs
        split at hs
        · exact absurd rfl hs
        · rename_i w _
          have hw : w.check d n (rowsIn qs) l u = none := by
            cases hc : w.check d n (rowsIn qs) l u with
            | none => rfl
            | some _ => rw [hc] at hs; exact absurd rfl hs
          exact check_sound hw y fun r hr => h (.row r) (row_slim.mpr (mem_rowsIn.mp hr))
  · exact fun h q hq => h q (List.mem_filter.mp hq).1

/-- **About the original rows**: with one unknown taken out, the needs that stay hold exactly for the others that some hidden number completes. -/
theorem slim_exact {n k i : Nat} {rows : List Row} {left : Left} (h : takeOutAny n i rows = .ok left) (why : Row → Row → Option Reason) (y : List Nat) :
    AllHold left.magnitude (slim left.magnitude k why left.needs) y ↔ ∃ t, Holds rows (insertAt i t y) :=
  slim_iff.trans (takeOutAny_iff h y)

/-- **One hidden number for all bounds**: step M44's number still completes the others, and it is still the least. -/
theorem slim_witness {n k i : Nat} {rows : List Row} {left : Left} (h : takeOutAny n i rows = .ok left) {why : Row → Row → Option Reason} {y : List Nat}
    (hy : AllHold left.magnitude (slim left.magnitude k why left.needs) y) :
    Holds rows (insertAt i (left.witness y) y) ∧ ∀ t, Holds rows (insertAt i t y) → left.witness y ≤ t :=
  takeOutAny_witness h (slim_iff.mp hy)

/-! ## A search for evidence -/

instance (rows : List Row) (y : List Nat) : Decidable (Holds rows y) := inferInstanceAs (Decidable (∀ r ∈ rows, _ ≤ _))

structure Limits where
  /-- The largest coefficient in the rows that the finder gets. It makes a list as long as the largest one. -/
  size : Nat := 1000
  one : M30Bound.Limits := {}

/-- Why there is no answer. **It says nothing about the condition.** -/
inductive Halt where
  | divisorZero
  | noUpper
  | tooLarge (coefficient : Nat)
  | finder (why : M30Bound.Stop)
  deriving DecidableEq, Repr

/-- **The reply about one condition**: evidence that is accepted, or numbers that show that it is needed, or neither. -/
inductive Reply (d n : Nat) (rows : List Row) (l u : Row) where
  | redundant (w : Reason) (ok : w.check d n rows l u = none)
  | needed (y : List Nat) (holds : Holds rows y) (fails : ¬ (Need.parity l u).Holds d y)
  | stopped (why : Halt)

/-- The largest coefficient, without signs. -/
def largestIn (rows : List Row) : Nat := rows.foldl (fun m r => r.1.foldl (fun m c => max m c.natAbs) m) 0

/-- Step M30's finder, unless a coefficient is too large. -/
def ask (lim : Limits) (n : Nat) (rows : List Row) : Except Halt (Derivation ⊕ List Nat) :=
  if lim.size < largestIn rows then .error (.tooLarge (largestIn rows))
  else match (M30Bound.find lim.one n (consOf rows)).1 with
    | .excluded D _ => .ok (.inl D)
    | .point y .. => .ok (.inr y)
    | .stopped why => .error (.finder why)

def tryWidth (lim : Limits) (d n : Nat) (rows : List Row) (l u : Row) : Option Reason :=
  match ask lim n (against rows (widthRow d l u)) with
  | .ok (.inl D) => some (.width D)
  | _ => none

def tryMultiple (lim : Limits) (d n : Nat) (rows : List Row) (l u m : Row) : Option Reason :=
  match ask lim n (against rows (belowRow d l m)), ask lim n (against rows (aboveRow d u m)) with
  | .ok (.inl D), .ok (.inl E) => some (.multiple m D E)
  | _, _ => none

/-- Each coefficient of the lower bound divided by `d` and rounded up: the multiple isn't below that bound. -/
def overLower (d : Nat) (l : Row) : Row := (l.1.map (ceil d ·), ceil d l.2)

/-- The same from the upper bound, which the multiple isn't above. -/
def underUpper (d : Nat) (u : Row) : Row := (u.1.map (-ceil d ·), -ceil d u.2)

/-- **The search**: the exact test first, and the two others where the finder has no answer to it. -/
def settle (lim : Limits) (d n : Nat) (rows : List Row) (l u : Row) : Reply d n rows l u :=
  let use := fun (w : Option Reason) (otherwise : Unit → Reply d n rows l u) => match w with
    | none => otherwise ()
    | some w => if h : w.check d n rows l u = none then .redundant w h else otherwise ()
  if d = 0 then .stopped .divisorZero
  else if u ∉ rows then .stopped .noUpper
  else match ask lim (n + 1) (gapRows d rows l u) with
    | .ok (.inl D) => use (some (.gap D)) fun _ => .stopped (.finder (.refused none))
    | .ok (.inr z) => if h : Holds rows z.tail ∧ ¬ (Need.parity l u).Holds d z.tail then .needed z.tail h.1 h.2 else .stopped (.finder (.refused none))
    | .error why =>
      use (tryWidth lim d n rows l u) fun _ => use (tryMultiple lim d n rows l u (overLower d l)) fun _ =>
        use (tryMultiple lim d n rows l u (underUpper d u)) fun _ => .stopped why

/-- The evidence that the search finds. -/
def found (lim : Limits) (d n : Nat) (rows : List Row) (l u : Row) : Option Reason :=
  match settle lim d n rows l u with
  | .redundant w _ => some w
  | _ => none

/-- What is left for the others, without the conditions for which evidence was found. -/
def slimLeft (lim : Limits) (n : Nat) (left : Left) : List Need :=
  slim left.magnitude n (found lim left.magnitude n (rowsIn left.needs)) left.needs

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

/-- **The values of the term**, from the needs that stay, in step M29's grammar, where the first unknown is the result. The hidden one is another, at `i + 1`. -/
theorem derives_iff_slim {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (hf : FirstResult ρ e = true) {i k : Nat} {left : Left}
    (h : takeOutAny (system (numIx ρ) 0 e).1 (i + 1) (rowsOf (system (numIx ρ) 0 e).2) = .ok left) (why : Row → Row → Option Reason)
    {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) :
    Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 2 = (system (numIx ρ) 0 e).1 ∧ AllHold left.magnitude (slim left.magnitude k why left.needs) (m :: ys) :=
  (derives_iff_left hf h hv hm).trans (exists_congr fun _ => and_congr_right fun _ => slim_iff.symm)

end Cleap.Bridge.M60Redundant
