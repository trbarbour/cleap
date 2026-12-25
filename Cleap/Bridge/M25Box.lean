import Cleap.Bridge.M15Sum

/-!
# Cleap.Bridge.M25Box: when a finite box excludes a value (step M25, an experiment)

doc/TASK-LEAN-PARALLEL-501.md M25; doc/reports/REPORT-M25.md. A search that misses in a box says nothing about the numbers
outside it. Here the box is no choice of the searcher: **each side is deduced from the rows**, by a sum of rows with supplied
multipliers, so that every solution in natural numbers is inside. Then a search of the whole box that finds nothing is an
exclusion.

**No rule and no table reads this module.** It is an experiment, and the library has no import of it.

* `edge`: one side of the box, from one list of multipliers. A side is a number, or the sum says that nothing satisfies the
  rows (`Edge.empty`, the bound below zero), or it is refused with the reason (`Blocked`).
* `sides`: a side for each unknown, or the first refusal. `sides_cover`: every solution is in the box.
* `scan`: every list of numbers in a box, in dictionary order, with a counter of work. Three outcomes, apart by type: `found`,
  `cleared`, `spent`. `scan_cleared`, `scan_found`, `scan_enough` say what each means; **`spent` means nothing about the rows**.
* `judge`: both together. `judge_excludes`: an exclusion comes from `empty` or from `cleared`, and from no other verdict.
* `BoxCert ρ e v`: an accepted certificate for one requested value, and `guards_excl` for a system without a value.
* `unbounded_blocks`: where the rows have a solution in fractions and a direction in which some unknown grows for ever, no
  certificate of this kind exists.
-/

namespace Cleap.Bridge.M25Box

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M15Sum (firstNeg firstNeg_none)
open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

/-! ## One side of the box -/

/-- What a sum of rows says of one unknown. -/
inductive Edge where
  /-- The unknown is at most `u`. -/
  | upTo (u : Nat)
  /-- The sum bounds it below zero: nothing satisfies the rows. That is the sum of step M15 (`edge_empty`). -/
  | empty
  deriving DecidableEq, Repr

/-- Why a list of multipliers gives no side. Unknowns are counted from 0, in the order of the rows. -/
inductive Blocked where
  /-- Not one multiplier of at least zero for each row, or a row over another number of unknowns. -/
  | malformed
  /-- Another coefficient of the sum is negative, so that unknown can make room for this one. -/
  | leftover (unknown : Nat) (coefficient : Int)
  /-- The sum doesn't have the unknown. -/
  | unbounded
  deriving DecidableEq, Repr

/-- **One side**: the sum `A · y + K ≤ 0` of the rows. With no coefficient negative, `A i * y i ≤ -K`; and `y i` is a whole number,
so the quotient is rounded down. -/
def edge (n : Nat) (gs : List Con) (i : Nat) (ls : List Int) : Except Blocked Edge :=
  match combine n gs ls with
  | none => .error .malformed
  | some (A, K) => match firstNeg A 0 with
    | some (j, c) => .error (.leftover j c)
    | none =>
      if 0 < K then .ok .empty
      else if 0 < cAt A i then .ok (.upTo ((-K) / cAt A i).toNat)
      else .error .unbounded

theorem dot_nonneg : ∀ {A : List Int} {y : List Nat}, (∀ c ∈ A, 0 ≤ c) → 0 ≤ dot A y
  | [], _, _ | _ :: _, [], _ => Int.le_refl 0
  | c :: A, x :: y, h => by
    have h1 : 0 ≤ c * (x : Int) := Int.mul_nonneg (h c (.head _)) (Int.natCast_nonneg x)
    have h2 := dot_nonneg (y := y) fun d hd => h d (.tail _ hd)
    show 0 ≤ c * (x : Int) + dot A y
    omega

/-- One term of a sum without negative coefficients is no more than the sum. -/
theorem term_le_dot : ∀ {A : List Int} {y : List Nat} (i : Nat), (∀ c ∈ A, 0 ≤ c) → cAt A i * (at0 y i : Int) ≤ dot A y
  | [], _, i, _ => by
    show cAt [] i * _ ≤ (0 : Int)
    rw [cAt_ge (Nat.zero_le i), Int.zero_mul]; exact Int.le_refl 0
  | c :: A, [], i, _ => by
    have h0 : at0 [] i = 0 := by cases i <;> rfl
    rw [h0]; show _ * (0 : Int) ≤ (0 : Int)
    rw [Int.mul_zero]; exact Int.le_refl 0
  | c :: A, x :: y, 0, h => by
    have := dot_nonneg (y := y) fun d hd => h d (.tail _ hd)
    show c * (x : Int) ≤ c * (x : Int) + dot A y
    omega
  | c :: A, x :: y, i + 1, h => by
    have h1 : 0 ≤ c * (x : Int) := Int.mul_nonneg (h c (.head _)) (Int.natCast_nonneg x)
    have h2 := term_le_dot (y := y) i fun d hd => h d (.tail _ hd)
    show cAt A i * (at0 y i : Int) ≤ c * (x : Int) + dot A y
    omega

theorem combine_sol {n : Nat} {gs : List Con} {ls A : List Int} {K : Int} {y : List Nat} (h : combine n gs ls = some (A, K))
    (hy : Sol gs y) : dot A y + K ≤ 0 := by
  have := combine_le (d := 1) h fun c hc => by rw [Int.one_mul]; exact of_decide_eq_true (hy c hc)
  rwa [Int.one_mul] at this

/-- **The side holds for every solution in natural numbers.** -/
theorem edge_upTo {n : Nat} {gs : List Con} {i u : Nat} {ls : List Int} {y : List Nat} (h : edge n gs i ls = .ok (.upTo u))
    (hy : Sol gs y) : at0 y i ≤ u := by
  unfold edge at h
  split at h
  · cases h
  · rename_i A K hc
    split at h
    · cases h
    · rename_i hn
      split at h
      · cases h
      · split at h
        · rename_i hK hA
          cases h
          have h1 := term_le_dot (y := y) i (firstNeg_none.mp hn)
          have h2 := combine_sol hc hy
          have h3 : (at0 y i : Int) * cAt A i ≤ -K := by rw [Int.mul_comm]; omega
          have h4 : (at0 y i : Int) ≤ (-K) / cAt A i := Int.le_ediv_of_mul_le hA h3
          omega
        · cases h

/-- **A bound below zero is a sum of step M15**, read at zero. -/
theorem edge_empty {n : Nat} {gs : List Con} {i : Nat} {ls : List Int} (h : edge n gs i ls = .ok .empty) :
    sumOk gs (List.replicate n 0) ls = true := by
  unfold edge at h
  split at h
  · cases h
  · rename_i A K hc
    split at h
    · cases h
    · rename_i hn
      split at h
      · rename_i hK
        unfold sumOk
        rw [List.length_replicate, hc]
        have hp : nonneg A = true := List.all_eq_true.mpr fun c hc => decide_eq_true (firstNeg_none.mp hn c hc)
        show (nonneg A && decide (0 < dot A (List.replicate n 0) + K)) = true
        rw [hp, dot_at_zeros, Int.zero_add, decide_eq_true hK]; rfl
      · split at h <;> cases h

/-! ## The box -/

/-- What a list of certificates, one for each unknown, comes to. -/
inductive Box where
  | sides (us : List Nat)
  | empty
  deriving DecidableEq, Repr

/-- Why there is no box. -/
inductive NoBox where
  /-- One list of multipliers for each unknown is needed. -/
  | count (needed supplied : Nat)
  | side (unknown : Nat) (why : Blocked)
  deriving DecidableEq, Repr

/-- The sides from the unknown `i` on. -/
def sidesFrom (n : Nat) (gs : List Con) : Nat → List (List Int) → Except NoBox Box
  | _, [] => .ok (.sides [])
  | i, ls :: lss => match edge n gs i ls with
    | .error w => .error (.side i w)
    | .ok .empty => .ok .empty
    | .ok (.upTo u) => match sidesFrom n gs (i + 1) lss with
      | .ok (.sides us) => .ok (.sides (u :: us))
      | r => r

/-- **The box of a certificate.** The certificate has multipliers only and names no bound. Without unknowns the box has one point, the
empty list. -/
def sides (n : Nat) (gs : List Con) (lss : List (List Int)) : Except NoBox Box :=
  if lss.length = n then sidesFrom n gs 0 lss else .error (.count n lss.length)

theorem at0_cons_drop : ∀ {y : List Nat} {i : Nat}, i < y.length → y.drop i = at0 y i :: y.drop (i + 1)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: y, _ + 1, h => at0_cons_drop (y := y) (Nat.lt_of_succ_lt_succ h)

theorem sidesFrom_cover {n : Nat} {gs : List Con} {y : List Nat} (hy : Sol gs y) (hl : y.length = n) :
    ∀ {lss : List (List Int)} {i : Nat} {us : List Nat}, i + lss.length = n → sidesFrom n gs i lss = .ok (.sides us) →
      LE (y.drop i) us
  | [], _, us, hn, h => by
    cases h
    rw [List.drop_eq_nil_of_le (by rw [hl]; exact Nat.le_of_eq hn.symm)]; exact .nil
  | ls :: lss, i, us, hn, h => by
    unfold sidesFrom at h
    rw [List.length_cons] at hn
    split at h
    · cases h
    · cases h
    · rename_i u he
      split at h
      · rename_i us' hs
        cases h
        rw [at0_cons_drop (by omega)]
        exact .cons (edge_upTo he hy) (sidesFrom_cover hy hl (by omega) hs)
      · rename_i r hr
        exact absurd h (hr us)

/-- **Every solution is in the box.** -/
theorem sides_cover {n : Nat} {gs : List Con} {lss : List (List Int)} {us y : List Nat} (h : sides n gs lss = .ok (.sides us))
    (hy : Sol gs y) (hl : y.length = n) : LE y us := by
  unfold sides at h
  split at h
  · rename_i hn; exact sidesFrom_cover (i := 0) hy hl (by omega) h
  · cases h

theorem sidesFrom_empty {n : Nat} {gs : List Con} {y : List Nat} (hy : Sol gs y) (hl : y.length = n) :
    ∀ {lss : List (List Int)} {i : Nat}, sidesFrom n gs i lss ≠ .ok .empty
  | [], _, h => nomatch h
  | ls :: lss, i, h => by
    unfold sidesFrom at h
    split at h
    · cases h
    · rename_i he
      exact sumOk_sound (edge_empty he) hy (hl ▸ LE.zeros y)
    · split at h
      · cases h
      · exact sidesFrom_empty hy hl h

theorem sides_empty {n : Nat} {gs : List Con} {lss : List (List Int)} {y : List Nat} (h : sides n gs lss = .ok .empty)
    (hl : y.length = n) : ¬ Sol gs y := fun hy => by
  unfold sides at h
  split at h
  · exact sidesFrom_empty hy hl h
  · cases h

/-! ## Going through a box -/

/-- A row without its place: the coefficients and the constant. -/
abbrev Row : Type := List Int × Int

def Holds (rows : List Row) (y : List Nat) : Prop := ∀ r ∈ rows, dot r.1 y + r.2 ≤ 0

/-- **The three outcomes.** -/
inductive Outcome where
  | found (y : List Nat)
  /-- The whole box was gone through. -/
  | cleared
  /-- The work was used up first. -/
  | spent
  deriving DecidableEq, Repr

/-- The least that the unknowns can add to a row, each from 0 to its side. -/
def least : List Int → List Nat → Int
  | c :: cs, u :: us => (if c < 0 then c * u else 0) + least cs us
  | _, _ => 0

/-- Some row fails in the whole box. -/
def dead (us : List Nat) (rows : List Row) : Bool := rows.any fun r => decide (0 < least r.1 us + r.2)

/-- The rows for the other unknowns, with the first one `t`. -/
def fixed (t : Nat) (rows : List Row) : List Row := rows.map fun r => (r.1.tail, r.1.headD 0 * t + r.2)

/-- `f` at `t`, `t + 1`, …, `m` of them, until one isn't cleared. Beside the outcome is the work that is left. -/
def each (f : Nat → Nat → Outcome × Nat) : Nat → Nat → Nat → Outcome × Nat
  | 0, _, w => (.cleared, w)
  | m + 1, t, w => match f t w with
    | (.cleared, w') => each f m (t + 1) w'
    | (.found y, w') => (.found (t :: y), w')
    | (.spent, w') => (.spent, w')

/-- **The search**: the first unknown from 0 up to its side, and for each number the others. One unit of work is one beginning of a list looked at,
the empty one among them. With `cut`, a beginning is left as soon as some row fails for everything below it; without, only
complete lists are tested. -/
def scan (cut : Bool) : List Nat → List Row → Nat → Outcome × Nat
  | _, _, 0 => (.spent, 0)
  | [], rows, w + 1 => if dead [] rows then (.cleared, w) else (.found [], w)
  | u :: us, rows, w + 1 =>
    if cut && dead (u :: us) rows then (.cleared, w)
    else each (fun t => scan cut us (fixed t rows)) (u + 1) 0 w

theorem least_le : ∀ {cs : List Int} {y us : List Nat}, LE y us → least cs us ≤ dot cs y
  | [], _, _, _ | _ :: _, _, _, .nil => Int.le_refl 0
  | c :: cs, x :: y, u :: us, .cons hx hl => by
    have ih := least_le (cs := cs) hl
    have hc : (if c < 0 then c * (u : Int) else 0) ≤ c * (x : Int) := by
      split
      · exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (Int.natCast_nonneg x)
    show (if c < 0 then c * (u : Int) else 0) + least cs us ≤ c * (x : Int) + dot cs y
    omega

theorem dead_sound {us y : List Nat} {rows : List Row} (h : dead us rows = true) (hl : LE y us) : ¬ Holds rows y := fun hy => by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  have h1 := of_decide_eq_true h
  have h2 := least_le (cs := r.1) hl
  have h3 := hy r hr
  omega

theorem dot_first (t : Nat) (y : List Nat) (r : Row) : dot r.1.tail y + (r.1.headD 0 * t + r.2) = dot r.1 (t :: y) + r.2 := by
  obtain ⟨cs, k⟩ := r
  cases cs with
  | nil => show dot [] y + (0 * (t : Int) + k) = (0 : Int) + k; rw [Int.zero_mul]; show (0 : Int) + (0 + k) = _; omega
  | cons c cs => show dot cs y + (c * (t : Int) + k) = c * (t : Int) + dot cs y + k; omega

theorem fixed_iff {t : Nat} {rows : List Row} {y : List Nat} : Holds (fixed t rows) y ↔ Holds rows (t :: y) := by
  constructor
  · intro h r hr
    have := h _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rwa [dot_first] at this
  · intro h r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    have := h q hq
    rwa [← dot_first] at this

theorem each_cleared {f : Nat → Nat → Outcome × Nat} {P : Nat → Prop} (hf : ∀ t w w', f t w = (.cleared, w') → P t) :
    ∀ {m s w w' : Nat}, each f m s w = (.cleared, w') → ∀ t, s ≤ t → t < s + m → P t
  | 0, _, _, _, _, _, h1, h2 => absurd h2 (Nat.not_lt.mpr h1)
  | m + 1, s, w, w', h, t, h1, h2 => by
    unfold each at h
    split at h
    · rename_i w1 hw
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hf _ _ _ hw
      · exact each_cleared hf h t h1 (by omega)
    · cases h
    · cases h

theorem each_found {f : Nat → Nat → Outcome × Nat} : ∀ {m s w w' : Nat} {y : List Nat}, each f m s w = (.found y, w') →
    ∃ t z w1, s ≤ t ∧ t < s + m ∧ f t w1 = (.found z, w') ∧ y = t :: z
  | 0, _, _, _, _, h => nomatch h
  | m + 1, s, w, w', y, h => by
    unfold each at h
    split at h
    · obtain ⟨t, z, w1, h1, h2, h3⟩ := each_found h
      exact ⟨t, z, w1, by omega, by omega, h3⟩
    · rename_i hf; cases h; exact ⟨s, _, _, Nat.le_refl _, by omega, hf, rfl⟩
    · cases h

/-- **A cleared box has no solution.** -/
theorem scan_cleared {cut : Bool} : ∀ {us : List Nat} {rows : List Row} {w w' : Nat}, scan cut us rows w = (.cleared, w') →
    ∀ y, LE y us → ¬ Holds rows y
  | [], _, 0, _, h | _ :: _, _, 0, _, h => nomatch h
  | [], rows, w + 1, w', h => fun y hl => by
    unfold scan at h
    split at h
    · rename_i hd; exact dead_sound hd hl
    · cases h
  | u :: us, rows, w + 1, w', h => fun y hl hy => by
    unfold scan at h
    split at h
    · rename_i hd; exact dead_sound (Bool.and_eq_true_iff.mp hd).2 hl hy
    · cases hl with
      | cons hx hl =>
        rename_i x ys
        have := each_cleared (P := fun t => ∀ z, LE z us → ¬ Holds (fixed t rows) z) (fun _ _ _ h => scan_cleared h) h x
          (Nat.zero_le _) (by omega)
        exact this ys hl (fixed_iff.mpr hy)

/-- **What is found is in the box and satisfies the rows.** -/
theorem scan_found {cut : Bool} : ∀ {us : List Nat} {rows : List Row} {w w' : Nat} {y : List Nat},
    scan cut us rows w = (.found y, w') → LE y us ∧ Holds rows y
  | [], _, 0, _, _, h | _ :: _, _, 0, _, _, h => nomatch h
  | [], rows, w + 1, w', y, h => by
    unfold scan at h
    split at h
    · cases h
    · rename_i hd
      cases h
      refine ⟨.nil, fun r hr => Int.not_lt.mp fun hk => hd ?_⟩
      refine List.any_eq_true.mpr ⟨r, hr, decide_eq_true ?_⟩
      have h1 : least r.1 [] = 0 := by cases r.1 <;> rfl
      have h2 : dot r.1 [] = 0 := by cases r.1 <;> rfl
      omega
  | u :: us, rows, w + 1, w', y, h => by
    unfold scan at h
    split at h
    · cases h
    · obtain ⟨t, z, w1, -, h2, h3, rfl⟩ := each_found h
      obtain ⟨h4, h5⟩ := scan_found h3
      exact ⟨.cons (by omega) h4, fixed_iff.mp h5⟩

/-! ### How much work is enough -/

/-- **How many lists of whole numbers are in the box.** It counts candidates. It says nothing of how many solutions in fractions the rows
have: those may be infinitely many (`M25Tests.halves_many`). -/
def volume : List Nat → Nat
  | [] => 1
  | u :: us => (u + 1) * volume us

/-- The beginnings of the lists in the box, the complete lists among them: the work of a search without cuts that finds nothing. -/
def full : List Nat → Nat
  | [] => 1
  | u :: us => 1 + (u + 1) * full us

theorem each_enough {f : Nat → Nat → Outcome × Nat} {c : Nat} (hf : ∀ t w, c ≤ w → (f t w).1 ≠ .spent ∧ w ≤ (f t w).2 + c) :
    ∀ (m s w : Nat), m * c ≤ w → (each f m s w).1 ≠ .spent ∧ w ≤ (each f m s w).2 + m * c
  | 0, _, w, _ => ⟨fun h => (nomatch h), Nat.le_add_right _ _⟩
  | m + 1, s, w, h => by
    rw [Nat.succ_mul] at h ⊢
    have h1 := hf s w (by omega)
    unfold each
    split
    · rename_i w1 hw
      rw [hw] at h1
      have h2 : w ≤ w1 + c := h1.2
      have h3 := each_enough hf m (s + 1) w1 (by omega)
      exact ⟨h3.1, by omega⟩
    · rename_i w1 hw
      rw [hw] at h1
      have h2 : w ≤ w1 + c := h1.2
      exact ⟨fun h => (nomatch h), by show w ≤ w1 + _; omega⟩
    · rename_i hw
      rw [hw] at h1
      exact absurd rfl h1.1

theorem scan_enough' {cut : Bool} : ∀ (us : List Nat) (rows : List Row) (w : Nat), full us ≤ w →
    (scan cut us rows w).1 ≠ .spent ∧ w ≤ (scan cut us rows w).2 + full us
  | [], _, 0, h => absurd h (by decide)
  | u :: us, _, 0, h => absurd h (by unfold full; omega)
  | [], rows, w + 1, _ => by
    unfold scan full
    split <;> exact ⟨fun h => (nomatch h), Nat.le_refl _⟩
  | u :: us, rows, w + 1, h => by
    unfold full at h ⊢
    unfold scan
    split
    · refine ⟨fun h => (nomatch h), ?_⟩
      show w + 1 ≤ w + _
      omega
    · have h1 := each_enough (f := fun t => scan cut us (fixed t rows)) (fun t w hw => scan_enough' us (fixed t rows) w hw)
        (u + 1) 0 w (by omega)
      exact ⟨h1.1, by omega⟩

/-- **With `full` units of work the search is never stopped**: every box is decided, by a point or by clearing it. -/
theorem scan_enough {cut : Bool} {us : List Nat} {rows : List Row} {w : Nat} (h : full us ≤ w) :
    (scan cut us rows w).1 ≠ .spent := (scan_enough' us rows w h).1

/-! ## The verdict -/

/-- What a certificate and a limit of work come to. -/
inductive Verdict where
  /-- No box, with the reason. -/
  | refused (why : NoBox)
  /-- Some side is below zero. -/
  | empty
  /-- The box was gone through and has no solution. -/
  | cleared (sides : List Nat)
  /-- These numbers satisfy the rows. That isn't yet a derivation of the term. -/
  | found (sides y : List Nat)
  /-- The work was used up. Nothing is known. -/
  | spent (sides : List Nat)
  deriving DecidableEq, Repr

def rowsOf (gs : List Con) : List Row := gs.map fun c => (c.cs, c.k)

theorem rowsOf_holds {gs : List Con} {y : List Nat} : Holds (rowsOf gs) y ↔ Sol gs y := by
  constructor
  · exact fun h c hc => decide_eq_true (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro h r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact of_decide_eq_true (h c hc)

/-- **The check**: the box from the multipliers, then the search of it with at most `work` units. -/
def judge (cut : Bool) (n : Nat) (gs : List Con) (lss : List (List Int)) (work : Nat) : Verdict :=
  match sides n gs lss with
  | .error w => .refused w
  | .ok .empty => .empty
  | .ok (.sides us) => match (scan cut us (rowsOf gs) work).1 with
    | .found y => .found us y
    | .cleared => .cleared us
    | .spent => .spent us

/-- The two verdicts that exclude. -/
def Verdict.excludes : Verdict → Bool
  | .empty | .cleared _ => true
  | _ => false

/-- **Soundness**: such a verdict means that no natural numbers satisfy the rows, inside the box or outside. -/
theorem judge_excludes {cut : Bool} {n : Nat} {gs : List Con} {lss : List (List Int)} {work : Nat}
    (h : (judge cut n gs lss work).excludes = true) {y : List Nat} (hl : y.length = n) : ¬ Sol gs y := fun hy => by
  unfold judge at h
  split at h
  · cases h
  · rename_i hs; exact sides_empty hs hl hy
  · rename_i us hs
    split at h
    · cases h
    · rename_i hc
      exact scan_cleared (w' := (scan cut us (rowsOf gs) work).2) (Prod.ext hc rfl) y (sides_cover hs hy hl) (rowsOf_holds.mpr hy)
    · cases h

/-- **A system with a solution is never excluded**, whatever the certificate and the work. -/
theorem judge_of_sol {cut : Bool} {n : Nat} {gs : List Con} {y : List Nat} (hy : Sol gs y) (hl : y.length = n)
    (lss : List (List Int)) (work : Nat) : (judge cut n gs lss work).excludes = false :=
  Bool.eq_false_iff.mpr fun h => judge_excludes h hl hy

/-- What is found satisfies the rows. -/
theorem judge_found {cut : Bool} {n : Nat} {gs : List Con} {lss : List (List Int)} {work : Nat} {us y : List Nat}
    (h : judge cut n gs lss work = .found us y) : LE y us ∧ Sol gs y := by
  unfold judge at h
  split at h
  · cases h
  · cases h
  · split at h
    · rename_i hc
      cases h
      have := scan_found (w' := (scan cut us (rowsOf gs) work).2) (Prod.ext hc rfl)
      exact ⟨this.1, rowsOf_holds.mp this.2⟩
    · cases h
    · cases h

/-- **Where the multipliers give a box, enough work decides the rows.** -/
theorem judge_decides {cut : Bool} {n : Nat} {gs : List Con} {lss : List (List Int)} {work : Nat} {us : List Nat}
    (h : sides n gs lss = .ok (.sides us)) (hw : full us ≤ work) :
    judge cut n gs lss work = .cleared us ∨ ∃ y, judge cut n gs lss work = .found us y := by
  unfold judge
  rw [h]
  have := scan_enough (cut := cut) (rows := rowsOf gs) hw
  dsimp only
  split
  · rename_i y _; exact .inr ⟨y, rfl⟩
  · exact .inl rfl
  · rename_i hs; exact absurd hs this

/-! ## Where no box exists -/

/-- **An unknown without a bound has no side**, whatever the multipliers: `z` over `d` is a solution in fractions, and going along `r`
keeps every row while the unknown `i` grows. -/
theorem edge_blocked {n : Nat} {gs : List Con} {z r : List Nat} {d : Int} {i : Nat} (hd : 0 < d)
    (hz : ∀ c ∈ gs, dot c.cs z + d * c.k ≤ 0) (hr : ∀ c ∈ gs, dot c.cs r ≤ 0) (hi : 0 < at0 r i) (ls : List Int) (e : Edge) :
    edge n gs i ls ≠ .ok e := fun h => by
  unfold edge at h
  split at h
  · cases h
  · rename_i A K hc
    split at h
    · cases h
    · rename_i hn
      have hn := firstNeg_none.mp hn
      split at h
      · rename_i hK
        have h1 := combine_le hc hz
        have h2 := dot_nonneg (y := z) hn
        have h3 : 0 < d * K := Int.mul_pos hd hK
        omega
      · split at h
        · rename_i hA
          have h1 := combine_le (d := 0) hc fun c hc => by rw [Int.zero_mul, Int.add_zero]; exact hr c hc
          rw [Int.zero_mul, Int.add_zero] at h1
          have h2 := term_le_dot (y := r) i hn
          have h3 : 0 < cAt A i * (at0 r i : Int) := Int.mul_pos hA (by omega)
          omega
        · cases h

theorem sidesFrom_blocked {n : Nat} {gs : List Con} {z r : List Nat} {d : Int} {i : Nat} (hd : 0 < d) (hl : z.length = n)
    (hz : ∀ c ∈ gs, dot c.cs z + d * c.k ≤ 0) (hr : ∀ c ∈ gs, dot c.cs r ≤ 0) (hi : 0 < at0 r i) :
    ∀ {lss : List (List Int)} {j : Nat} {b : Box}, j ≤ i → i < j + lss.length → sidesFrom n gs j lss ≠ .ok b
  | [], j, _, h1, h2, _ => absurd h2 (Nat.not_lt.mpr h1)
  | ls :: lss, j, b, h1, h2, h => by
    unfold sidesFrom at h
    rw [List.length_cons] at h2
    split at h
    · cases h
    · rename_i he
      have := no_sum_of_fraction hd hz hl ls
      rw [edge_empty he] at this; cases this
    · rename_i u he
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact edge_blocked hd hz hr hi ls _ he
      · have hb := fun b => sidesFrom_blocked (lss := lss) (b := b) hd hl hz hr hi h1 (by omega)
        split at h
        · rename_i hs; exact hb _ hs
        · exact hb _ h

/-- **An unbounded unknown blocks the method**: every certificate is refused, so that a search of any size stays a search. The rows may
still have no solution. -/
theorem unbounded_blocks {cut : Bool} {n : Nat} {gs : List Con} {z r : List Nat} {d : Int} {i : Nat} (hd : 0 < d)
    (hl : z.length = n) (hz : ∀ c ∈ gs, dot c.cs z + d * c.k ≤ 0) (hr : ∀ c ∈ gs, dot c.cs r ≤ 0) (hi : 0 < at0 r i)
    (hn : i < n) (lss : List (List Int)) (work : Nat) : ∃ why, judge cut n gs lss work = .refused why := by
  have hs : ∀ b, sides n gs lss ≠ .ok b := by
    intro b h
    unfold sides at h
    split at h
    · exact sidesFrom_blocked (i := i) hd hl hz hr hi (Nat.zero_le i) (by omega) h
    · cases h
  unfold judge
  split
  · exact ⟨_, rfl⟩
  · rename_i h; exact absurd h (hs _)
  · rename_i h; exact absurd h (hs _)

/-! ## Requests -/

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-- **The check for one requested value**: the rows are built here from the request, the guards and then the two rows of the value. As in step
M15, a value whose equation isn't read is refused. -/
def valueBoxOk (cut : Bool) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (lss : List (List Int)) (work : Nat) : Bool :=
  let s := valueSystem ρ e v
  !(valueCons ρ e v).isEmpty && (judge cut s.1 s.2 lss work).excludes

/-- **An accepted certificate excludes the requested value**, where that is total. It says nothing of another value. -/
theorem valueBoxOk_excl {cut : Bool} {lss : List (List Int)} {work : Nat} (h : valueBoxOk cut ρ e v lss work = true)
    (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨_, hl, hy⟩ := valueSystem_sol hv hd
  judge_excludes (Bool.and_eq_true_iff.mp h).2 hl hy

/-- **A value that the term gives is never excluded.** -/
theorem valueBoxOk_of_derives {cut : Bool} (hv : Total v) (hd : Derives ρ e v) (lss : List (List Int)) (work : Nat) :
    valueBoxOk cut ρ e v lss work = false := Bool.eq_false_iff.mpr fun h => valueBoxOk_excl h hv hd

/-- **The guards alone**: a verdict about them excludes every value. No equation of a value may be among the rows, and none is. -/
theorem guards_excl {cut : Bool} {lss : List (List Int)} {work : Nat}
    (h : (judge cut (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 lss work).excludes = true) :
    Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨_, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  judge_excludes h hl hy

/-- **A checked certificate about one request.** The request is in its type. It stores the multipliers and the work, and no side, no volume
and no outcome: the check computes those. -/
structure BoxCert (ρ : Env Γ) (e : Tm Γ a) (v : Val a) where
  multipliers : List (List Int)
  work : Nat
  ok : valueBoxOk true ρ e v multipliers work = true

theorem BoxCert.excl (c : BoxCert ρ e v) (hv : Total v) : ¬ Derives ρ e v := valueBoxOk_excl c.ok hv

end Cleap.Bridge.M25Box
