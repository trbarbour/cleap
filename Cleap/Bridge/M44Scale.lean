import Cleap.Bridge.M36Even

/-!
# Cleap.Bridge.M44Scale: a hidden unknown with any coefficients (step M44, an experiment)

doc/TASK-LEAN-AFTER-625.md M44; doc/reports/REPORT-M44.md. Step M36 takes out a hidden unknown whose coefficients are 0, `d` and `-d` for one `d`. Here the
rows are first multiplied by positive numbers, so that any column becomes one of those. **No rule and no table reads this module**, and step M36's
projection is used as it is.

* `common`: the least common multiple of the coefficients that aren't zero, without their signs. In a column of zeros it is 1.
* `scale`: a whole row, its constant with it, times a positive number. `scaled_iff`: the rows still say the same of each point.
* `splits`: after that, step M36's `splitBy` **never refuses**. So the only refusal of `takeOutAny` is a place that isn't there.
* `takeOutAny_iff`: what is left for the others holds exactly when some hidden number completes them to a solution of the **original** rows.
  `takeOutAny_witness`: the number found is one, and the least.
* `no_rows_mixed`: rows alone can't say what is left for `x ≤ 2t`, `3t ≤ y`. So this ends with one column: the next one would need conditions on
  remainders taken out.
* `derives_iff_left`: the values of a term, where its result is the first unknown.
-/

namespace Cleap.Bridge.M44Scale

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop
open Cleap.Bridge.M36Even hiding Stop

/-! ## A row times a positive number -/

def scale (f : Nat) (r : Row) : Row := (r.1.map ((f : Int) * ·), f * r.2)

theorem value_scale (f : Nat) (r : Row) (y : List Nat) : value (scale f r) y = f * value r y := by
  show dot (r.1.map ((f : Int) * ·)) y + f * r.2 = f * (dot r.1 y + r.2)
  rw [dot_scale, Int.mul_add]

theorem scale_iff {f : Nat} (hf : 0 < f) (r : Row) (y : List Nat) : value (scale f r) y ≤ 0 ↔ value r y ≤ 0 := by
  have hf' : (0 : Int) < f := Int.ofNat_lt.mpr hf
  rw [value_scale]
  constructor
  · intro h
    exact Int.not_lt.mp fun h' => Int.not_le.mpr (Int.mul_pos hf' h') h
  · intro h
    have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hf')
    rwa [Int.mul_zero] at this

theorem cAt_scale (f : Nat) : ∀ (cs : List Int) (i : Nat), cAt (cs.map ((f : Int) * ·)) i = f * cAt cs i
  | [], _ => (Int.mul_zero _).symm
  | _ :: _, 0 => rfl
  | _ :: cs, i + 1 => cAt_scale f cs i

/-! ## The common magnitude -/

/-- The least common multiple of the coefficients at `i`, without signs and zeros. -/
def common (i : Nat) : List Row → Nat
  | [] => 1
  | r :: rows => if cAt r.1 i = 0 then common i rows else Nat.lcm (cAt r.1 i).natAbs (common i rows)

theorem common_pos (i : Nat) : ∀ rows : List Row, 0 < common i rows
  | [] => Nat.one_pos
  | r :: rows => by
    unfold common
    split
    · exact common_pos i rows
    · rename_i h; exact Nat.lcm_pos (Int.natAbs_pos.mpr h) (common_pos i rows)

theorem dvd_common {i : Nat} : ∀ {rows : List Row}, ∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ common i rows
  | s :: rows, r, hr, h0 => by
    unfold common
    cases hr with
    | head => rw [ite_eq_right h0]; exact Nat.dvd_lcm_left _ _
    | tail _ hr =>
      have := dvd_common r hr h0
      split
      · exact this
      · exact Nat.dvd_trans this (Nat.dvd_lcm_right _ _)

/-- **No smaller magnitude is possible**: whatever all these coefficients divide is a multiple of it. -/
theorem common_least {i m : Nat} : ∀ {rows : List Row}, (∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ m) → common i rows ∣ m
  | [], _ => Nat.one_dvd _
  | r :: rows, h => by
    have ih := common_least fun s hs => h s (.tail _ hs)
    unfold common
    split
    · exact ih
    · rename_i h0; exact Nat.lcm_dvd (h r (.head _) h0) ih

/-- The number that a row is multiplied by. A row without the unknown stays as it is. -/
def factor (d : Nat) (c : Int) : Nat := if c = 0 then 1 else d / c.natAbs

theorem factor_pos {d : Nat} (hd : 0 < d) {c : Int} (h : c ≠ 0 → c.natAbs ∣ d) : 0 < factor d c := by
  unfold factor
  split
  · exact Nat.one_pos
  · rename_i h0; exact Nat.div_pos (Nat.le_of_dvd hd (h h0)) (Int.natAbs_pos.mpr h0)

/-- **The coefficient becomes 0, `d` or `-d`.** -/
theorem factor_mul {d : Nat} {c : Int} (h : c ≠ 0 → c.natAbs ∣ d) : (factor d c : Int) * c = 0 ∨ (factor d c : Int) * c = -d ∨ (factor d c : Int) * c = d := by
  unfold factor
  split
  · rename_i h0; exact .inl (by rw [h0, Int.mul_zero])
  · rename_i h0
    have key : ((d / c.natAbs : Nat) : Int) * (c.natAbs : Int) = d := by rw [← Int.natCast_mul, Nat.div_mul_cancel (h h0)]
    rcases Int.natAbs_eq c with hc | hc
    · exact .inr (.inr (by rw [← key]; exact congrArg _ hc))
    · refine .inr (.inl ?_)
      rw [← key, ← Int.mul_neg]; exact congrArg _ hc

/-! ## The rows with one magnitude -/

def scaleRow (d i : Nat) (r : Row) : Row := scale (factor d (cAt r.1 i)) r

/-- All rows, each times its own number. -/
def scaled (d i : Nat) (rows : List Row) : List Row := rows.map (scaleRow d i)

/-- **The scaled rows say the same**, at every point. -/
theorem scaled_iff {d i : Nat} (hd : 0 < d) {rows : List Row} (h : ∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ d) (y : List Nat) :
    Holds (scaled d i rows) y ↔ Holds rows y := by
  constructor
  · exact fun hy r hr => (scale_iff (factor_pos hd (h r hr)) r y).mp (hy _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  · intro hy s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact (scale_iff (factor_pos hd (h r hr)) r y).mpr (hy r hr)

/-- `splitBy` accepts each list of rows whose coefficients are 0, `d` and `-d`. -/
theorem splitBy_total {d i : Nat} : ∀ {rows : List Row} {j : Nat}, (∀ r ∈ rows, cAt r.1 i = 0 ∨ cAt r.1 i = -d ∨ cAt r.1 i = d) →
    ∃ p, splitBy d i j rows = .ok p
  | [], _, _ => ⟨_, rfl⟩
  | r :: rows, j, h => by
    obtain ⟨p, hp⟩ := splitBy_total (j := j + 1) fun s hs => h s (.tail _ hs)
    unfold splitBy
    dsimp only
    rw [hp]
    split
    · exact ⟨_, rfl⟩
    · rename_i h0
      split
      · exact ⟨_, rfl⟩
      · rename_i h1
        rcases h r (.head _) with e | e | e
        · exact absurd e h0
        · exact absurd e h1
        · rw [ite_eq_left e]; exact ⟨_, rfl⟩

/-- **After scaling, step M36 never refuses.** -/
theorem splits {d i j : Nat} {rows : List Row} (h : ∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ d) : ∃ p, splitBy d i j (scaled d i rows) = .ok p :=
  splitBy_total fun s hs => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    show cAt (r.1.map _) i = 0 ∨ _
    unfold scaleRow scale
    rw [cAt_scale]; exact factor_mul (h r hr)

/-! ## The driver -/

/-- What is left when an unknown is taken out: the magnitude and the scaled rows by their coefficient. -/
structure Left where
  magnitude : Nat
  parts : Parts
  deriving DecidableEq, Repr

/-- What the others need. -/
def Left.needs (l : Left) : List Need := M36Even.needs l.magnitude l.parts

/-- The hidden number for the others. -/
def Left.witness (l : Left) (y : List Nat) : Nat := M36Even.witness l.magnitude l.parts y

/-- What is left holds at `y`. -/
def Left.Holds (l : Left) (y : List Nat) : Prop := AllHold l.magnitude l.needs y

instance (l : Left) (y : List Nat) : Decidable (l.Holds y) := inferInstanceAs (Decidable (AllHold ..))

/-- **The unknown at `i` taken out** of the rows of `n` unknowns, whatever its coefficients are. The refusals are step M36's. -/
def takeOutAny (n i : Nat) (rows : List Row) : Except M36Even.Stop Left :=
  let d := common i rows
  (takeOut d n i (scaled d i rows)).map (⟨d, ·⟩)

theorem takeOutAny_ok {n i : Nat} {rows : List Row} {l : Left} (h : takeOutAny n i rows = .ok l) :
    l.magnitude = common i rows ∧ i < n ∧ splitBy (common i rows) i 0 (scaled (common i rows) i rows) = .ok l.parts := by
  obtain ⟨p, hp, rfl⟩ := map_ok h
  exact ⟨rfl, (takeOut_ok hp).2⟩

/-- **A place that isn't there is the only reason to refuse.** -/
theorem takeOutAny_total {n i : Nat} (hi : i < n) (rows : List Row) : ∃ l, takeOutAny n i rows = .ok l := by
  obtain ⟨p, hp⟩ := splits (j := 0) (dvd_common (i := i) (rows := rows))
  refine ⟨⟨common i rows, p⟩, ?_⟩
  unfold takeOutAny takeOut
  dsimp only
  rw [ite_eq_right (Nat.ne_of_gt (common_pos i rows)), ite_eq_right (Nat.not_le.mpr hi), hp]
  rfl

/-- **The projection is exact, about the original rows.** -/
theorem takeOutAny_iff {n i : Nat} {rows : List Row} {l : Left} (h : takeOutAny n i rows = .ok l) (y : List Nat) :
    l.Holds y ↔ ∃ t, Holds rows (insertAt i t y) := by
  obtain ⟨hd, -, hs⟩ := takeOutAny_ok h
  unfold Left.Holds Left.needs
  rw [hd, project_iff (common_pos i rows) hs]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, (scaled_iff (common_pos i rows) dvd_common _).mp ht⟩, fun ⟨t, ht⟩ => ⟨t, (scaled_iff (common_pos i rows) dvd_common _).mpr ht⟩⟩

/-- **The hidden number that is found** completes the others to a solution of the original rows, and it is the least one that does. -/
theorem takeOutAny_witness {n i : Nat} {rows : List Row} {l : Left} (h : takeOutAny n i rows = .ok l) {y : List Nat} (hy : l.Holds y) :
    Holds rows (insertAt i (l.witness y) y) ∧ ∀ t, Holds rows (insertAt i t y) → l.witness y ≤ t := by
  obtain ⟨hd, -, hs⟩ := takeOutAny_ok h
  have hp := common_pos i rows
  unfold Left.Holds Left.needs at hy
  unfold Left.witness
  rw [hd] at hy ⊢
  exact ⟨(scaled_iff hp dvd_common _).mp ((splitBy_iff hs).mpr (at_witness hp hy)),
    fun t ht => ((splitBy_iff hs).mp ((scaled_iff hp dvd_common _).mpr ht)).witness_least hp⟩

/-! ## A column of zeros -/

theorem common_absent {i : Nat} : ∀ {rows : List Row}, (∀ r ∈ rows, cAt r.1 i = 0) → common i rows = 1
  | [], _ => rfl
  | r :: rows, h => by
    unfold common
    rw [ite_eq_left (h r (.head _))]; exact common_absent fun s hs => h s (.tail _ hs)

theorem scale_one (r : Row) : scale 1 r = r := by
  obtain ⟨cs, k⟩ := r
  have : cs.map (((1 : Nat) : Int) * ·) = cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons, ih]; exact congrArg (· :: cs) (Int.one_mul c)
  unfold scale
  rw [this]; exact congrArg (Prod.mk cs) (Int.one_mul k)

/-- **A hidden unknown in no row**: the rows stay as they are, without its zeros, and it is found as 0. -/
theorem takeOutAny_absent {n i : Nat} (hi : i < n) {rows : List Row} (h : ∀ r ∈ rows, cAt r.1 i = 0) :
    takeOutAny n i rows = .ok ⟨1, ⟨rows.map fun r => (without i r.1, r.2), [], []⟩⟩ := by
  have hs : scaled 1 i rows = rows := by
    unfold scaled
    refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
    unfold scaleRow factor
    rw [ite_eq_left (h r hr)]; exact scale_one r
  have key : ∀ (rows : List Row) (j : Nat), (∀ r ∈ rows, cAt r.1 i = 0) → splitBy 1 i j rows = .ok ⟨rows.map fun r => (without i r.1, r.2), [], []⟩ := by
    intro rows
    induction rows with
    | nil => exact fun _ _ => rfl
    | cons r rows ih =>
      intro j h
      unfold splitBy
      dsimp only
      rw [ite_eq_left (h r (.head _)), ih _ fun s hs => h s (.tail _ hs)]; rfl
  unfold takeOutAny takeOut
  dsimp only
  rw [common_absent h, hs, ite_eq_right Nat.one_ne_zero, ite_eq_right (Nat.not_le.mpr hi), key rows 0 h]
  rfl

/-! ## Rows alone can't say it -/

/-- What a row allows at two points, it allows half way between them. -/
theorem halfway_mixed (r : Row) : value r [0, 1] + value r [2, 3] = 2 * value r [1, 2] := by
  obtain ⟨cs, k⟩ := r
  match cs with
  | [] => show (0 : Int) + k + (0 + k) = 2 * (0 + k); omega
  | [a] => show a * 0 + 0 + k + (a * 2 + 0 + k) = 2 * (a * 1 + 0 + k); omega
  | a :: b :: _ => show a * 0 + (b * 1 + dot _ []) + k + (a * 2 + (b * 3 + dot _ []) + k) = 2 * (a * 1 + (b * 2 + dot _ []) + k); omega

/-- **No list of rows says what is left for `x ≤ 2t`, `3t ≤ y`.** It holds at (0, 1) and at (2, 3), and not half way between, at (1, 2). -/
theorem no_rows_mixed : ¬ ∃ rows : List Row, ∀ x y : Nat, Holds rows [x, y] ↔ ∃ t : Nat, x ≤ 2 * t ∧ 3 * t ≤ y := fun ⟨rows, h⟩ => by
  have h0 := (h 0 1).mpr ⟨0, by omega, by omega⟩
  have h2 := (h 2 3).mpr ⟨1, by omega, by omega⟩
  obtain ⟨t, h3, h4⟩ := (h 1 2).mp fun r hr => by
    have a : value r [0, 1] ≤ 0 := h0 r hr
    have b : value r [2, 3] ≤ 0 := h2 r hr
    have := halfway_mixed r
    show value r [1, 2] ≤ 0
    omega
  omega

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

section Term

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The values of the term**, in step M29's grammar, where the first unknown is the result. The hidden one is another, at `i + 1`, with any coefficients. -/
theorem derives_iff_left (hf : FirstResult ρ e = true) {i : Nat} {l : Left}
    (h : takeOutAny (system (numIx ρ) 0 e).1 (i + 1) (rowsOf (system (numIx ρ) 0 e).2) = .ok l) {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) :
    Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 2 = (system (numIx ρ) 0 e).1 ∧ l.Holds (m :: ys) := by
  have hi := (takeOutAny_ok h).2.1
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
      refine ⟨without i ys, by have := length_without hi'; rw [← h1, List.length_cons]; omega, (takeOutAny_iff h _).mpr ⟨at0 ys i, ?_⟩⟩
      show Holds _ (x :: insertAt i (at0 ys i) (without i ys))
      rw [insertAt_without hi']; exact rowsOf_holds.mpr h2
  · rintro ⟨ys, hl, hn⟩
    obtain ⟨t, ht⟩ := (takeOutAny_iff h _).mp hn
    have hlen : (insertAt (i + 1) t (m :: ys)).length = (system (numIx ρ) 0 e).1 := by
      rw [length_insertAt (by rw [List.length_cons]; omega), List.length_cons]; omega
    exact (reachOk_sound (reachOk_of_first hf hm hlen (rowsOf_holds.mp ht) rfl)).derives

end Term

end Cleap.Bridge.M44Scale
