import Cleap.Bridge.M45Lazy

/-!
# Cleap.Bridge.M55Shared: one exclusion for all remainders (step M55, an experiment)

doc/TASK-LEAN-AFTER-654.md M55; doc/reports/REPORT-M55.md. Step M45 excludes a system with conditions on remainders by one derivation for each of `d ^ n`
cases. Often these derivations differ only in their constants. Here **one** certificate serves all cases, and no case is made to check it. No rule and no
table reads this module.

* `up`: a constant rounded up to what all remainders share. `up_le`: the bound that holds whatever the remainders are.
* `Combo`: fixed multipliers. `constant_bound`: the constant of the sum is at least an affine term in the remainders. `boxLow`: the least value of that term
  over all remainders. `combo_case`, `combo_sound`: **if the bound is above zero and no coefficient is negative, every case is excluded.** `boxLow_eq`: with
  such coefficients the least value is at the remainders 0.
* `loose`: what a need says without the remainders, as a row. `loose_holds`: the need implies it.
* `Shared`: one derivation of step M23 about the loose rows, with sums and divisions. `shared_sound`. `Below`: why the same steps then work in each case,
  and what a division loses.
* `no_shared`: **where the loose rows have a solution there is no such derivation**, though each case may have its own.
* `settle`: first one derivation for all, then step M45's search through the cases. `settle_sound`, `term_shared`.
-/

namespace Cleap.Bridge.M55Shared

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Reply Stop
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M45Lazy hiding Reply Stop

/-! ## Rounding that doesn't need the remainders -/

/-- The greatest common divisor of `d` and the coefficients. -/
def grain (d : Nat) : List Int → Nat
  | [] => d
  | c :: cs => Nat.gcd c.natAbs (grain d cs)

theorem grain_dvd (d : Nat) : ∀ cs : List Int, grain d cs ∣ d
  | [] => Nat.dvd_refl d
  | _ :: cs => Nat.dvd_trans (Nat.gcd_dvd_right _ _) (grain_dvd d cs)

theorem grain_pos {d : Nat} (hd : 0 < d) (cs : List Int) : 0 < grain d cs := Nat.pos_of_dvd_of_pos (grain_dvd d cs) hd

theorem dvd_dot {g : Int} : ∀ {cs : List Int}, (∀ c ∈ cs, g ∣ c) → ∀ y : List Nat, ∃ a : Int, dot cs y = g * a
  | [], _, _ => ⟨0, (Int.mul_zero _).symm⟩
  | _ :: _, _, [] => ⟨0, (Int.mul_zero _).symm⟩
  | c :: cs, h, x :: y => by
    obtain ⟨a, ha⟩ := dvd_dot (fun b hb => h b (.tail _ hb)) y
    obtain ⟨b, hb⟩ := h c (.head _)
    refine ⟨b * x + a, ?_⟩
    show c * x + dot cs y = _
    rw [ha, hb, Int.mul_add, Int.mul_assoc]

/-- The library's lemma of this kind uses choice. -/
theorem cast_dvd {a b : Nat} : a ∣ b → (a : Int) ∣ b := fun ⟨k, h⟩ => ⟨k, by rw [h]; exact Int.natCast_mul a k⟩

theorem grain_dvd_mem (d : Nat) : ∀ {cs : List Int}, ∀ c ∈ cs, (grain d cs : Int) ∣ c
  | b :: cs, c, h => by
    cases h with
    | head => exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    | tail _ h => exact Int.dvd_trans (cast_dvd (Nat.gcd_dvd_right _ _)) (grain_dvd_mem d c h)

/-- The constant of a bound, rounded up to a multiple of the `grain`. -/
def up (d : Nat) (r : Row) : Int := grain d r.1 * ceil (grain d r.1) r.2

/-- **The bound**: at every point, whatever its remainders are, rounding the whole value up to a multiple of `d` gives at least this. -/
theorem up_le {d : Nat} (hd : 0 < d) (r : Row) (y : List Nat) : dot r.1 y + up d r ≤ d * ceil d (value r y) := by
  have hg : (0 : Int) < grain d r.1 := Int.ofNat_lt.mpr (grain_pos hd r.1)
  obtain ⟨a, ha⟩ := dvd_dot (grain_dvd_mem d) (cs := r.1) y
  obtain ⟨b, hb⟩ := cast_dvd (grain_dvd d r.1)
  have h : value r y ≤ d * ceil d (value r y) := le_ceil (Int.ofNat_lt.mpr hd) _
  have hv : value r y = dot r.1 y + r.2 := rfl
  unfold up
  -- both sides are multiples of the grain
  have key : ceil (grain d r.1) r.2 ≤ b * ceil d (value r y) - a := (ceil_le_iff hg).mpr (by
    rw [Int.mul_sub, ← Int.mul_assoc, ← hb, ← ha]; omega)
  have := Int.mul_le_mul_of_nonneg_left key (Int.le_of_lt hg)
  rw [Int.mul_sub, ← Int.mul_assoc, ← hb, ← ha] at this
  omega

/-- **What a need says without the remainders**, as a row. -/
def loose (d : Nat) : Need → Row
  | .row r => (r.1, up d r)
  | .parity l u => (plus l.1 u.1, up d l + up d u)

/-- **The need implies it**, at every point. -/
theorem loose_holds {d : Nat} (hd : 0 < d) {q : Need} {y : List Nat} (h : q.Holds d y) : value (loose d q) y ≤ 0 := by
  have hd' : (0 : Int) < d := Int.ofNat_lt.mpr hd
  have zero : ∀ r : Row, value r y ≤ 0 → (d : Int) * ceil d (value r y) ≤ 0 := fun r h => by
    have := Int.mul_le_mul_of_nonneg_left ((ceil_le_iff (t := 0) hd').mpr (by rw [Int.mul_zero]; exact h)) (Int.le_of_lt hd')
    rwa [Int.mul_zero] at this
  cases q with
  | row r => exact Int.le_trans (up_le hd r y) (zero r h)
  | parity l u =>
    show dot (plus l.1 u.1) y + (up d l + up d u) ≤ 0
    have h1 := up_le hd l y
    have h2 := up_le hd u y
    -- the lower bound is a multiple of `d` already, so the upper one can be rounded as well
    have h3 : (d : Int) * ceil d (value l y) + d * ceil d (value u y) ≤ 0 := by
      have h : (d : Int) * ceil d (value l y) + value u y ≤ 0 := h
      have : ceil d (value u y) ≤ -ceil d (value l y) := (ceil_le_iff hd').mpr (by rw [Int.mul_neg]; omega)
      have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hd')
      rw [Int.mul_neg] at this; omega
    rw [dot_plus]; omega

/-- **The same bound for the constants of the cases**, where the remainders `c` are fixed: the row of step M45 has these coefficients too. -/
theorem small_bound {d : Nat} (hd : 0 < d) (c : List Nat) (q : Need) :
    (small d c q).1 = (loose d q).1 ∧ value (loose d q) c ≤ d * (small d c q).2 := by
  cases q with
  | row r => exact ⟨rfl, up_le hd r c⟩
  | parity l u =>
    refine ⟨rfl, ?_⟩
    show dot (plus l.1 u.1) c + (up d l + up d u) ≤ d * (ceil d (value l c) + ceil d (value u c))
    have h1 := up_le hd l c
    have h2 := up_le hd u c
    rw [dot_plus, Int.mul_add]; omega

/-! ## Fixed multipliers -/

/-- One multiplier for each need. Being natural, none is negative. -/
abbrev Combo : Type := List Nat

/-- The rows added up with their multipliers. What is beyond the shorter list is left out, which is no harm: a sum may leave rows out. -/
def combine : Combo → List Row → Row
  | m :: ms, r :: rs => let t := combine ms rs; (plus (r.1.map ((m : Int) * ·)) t.1, m * r.2 + t.2)
  | _, _ => ([], 0)

theorem value_combine : ∀ (ms : Combo) (rs : List Row) (y : List Nat), (∀ r ∈ rs, value r y ≤ 0) → value (combine ms rs) y ≤ 0
  | [], _, _, _ | _ :: _, [], _, _ => Int.le_refl _
  | m :: ms, r :: rs, y, h => by
    have ih : dot _ y + _ ≤ 0 := value_combine ms rs y fun s hs => h s (.tail _ hs)
    have hm := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) (h r (.head _))
    show dot (plus _ _) y + (m * r.2 + _) ≤ 0
    rw [dot_plus, dot_scale]
    have : (m : Int) * value r y = m * dot r.1 y + m * r.2 := Int.mul_add _ _ _
    omega

/-- **The constant of the sum in the case `c`** is at least an affine term in the remainders, and the coefficients are the same in each case. -/
theorem constant_bound {d : Nat} (hd : 0 < d) (c : List Nat) : ∀ (ms : Combo) (qs : List Need),
    (combine ms (qs.map (small d c))).1 = (combine ms (qs.map (loose d))).1 ∧
    value (combine ms (qs.map (loose d))) c ≤ d * (combine ms (qs.map (small d c))).2
  | [], _ | _ :: _, [] => ⟨rfl, by show (0 : Int) + 0 ≤ d * 0; omega⟩
  | m :: ms, q :: qs => by
    obtain ⟨h1, h2⟩ := constant_bound hd c ms qs
    obtain ⟨h3, h4⟩ := small_bound hd c q
    refine ⟨by show plus _ _ = plus _ _; rw [h1, h3], ?_⟩
    show dot (plus _ _) c + (m * _ + _) ≤ d * (m * _ + _)
    have h4 := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg m)
    have h2 : dot _ c + _ ≤ _ := h2
    have h5 : (m : Int) * value (loose d q) c = m * dot (loose d q).1 c + m * (loose d q).2 := Int.mul_add _ _ _
    rw [dot_plus, dot_scale, Int.mul_add, Int.mul_left_comm (d : Int) m]
    omega

/-- The least value of `a * x` for the numbers `x` below `d`. -/
def dip (d : Nat) (a : Int) : Int := min 0 (a * ((d - 1 : Nat) : Int))

/-- **The least value of an affine term over all remainders**: a remainder goes to `d - 1` where its coefficient is negative, and to 0 elsewhere. -/
def boxLow (d : Nat) (r : Row) : Int := (r.1.map (dip d)).sum + r.2

theorem boxLow_le {d : Nat} {r : Row} {c : List Nat} (h : ∀ x ∈ c, x < d) : boxLow d r ≤ value r c := by
  have key : ∀ (cs : List Int) (c : List Nat), (∀ x ∈ c, x < d) → (cs.map (dip d)).sum ≤ dot cs c := by
    intro cs
    induction cs with
    | nil => exact fun _ _ => Int.le_refl _
    | cons a cs ih =>
      intro c h
      rw [List.map_cons, List.sum_cons]
      cases c with
      | nil =>
        have := ih [] nofun
        rw [dot_nil_right] at this
        have : dip d a ≤ 0 := by unfold dip; omega
        show _ ≤ (0 : Int)
        omega
      | cons x c =>
        have h1 := ih c fun x hx => h x (.tail _ hx)
        have hx : (x : Int) ≤ (d - 1 : Nat) := by have := h x (.head _); omega
        show _ ≤ a * x + dot cs c
        have : dip d a ≤ a * x := by
          unfold dip
          by_cases ha : 0 ≤ a
          · have := Int.mul_nonneg ha (Int.natCast_nonneg x); omega
          · have := Int.mul_le_mul_of_nonpos_left (a := a) (by omega) hx; omega
        omega
  exact Int.add_le_add_right (key r.1 c h) r.2

/-- **The bound isn't too low**: some remainders reach it. -/
theorem boxLow_reached {d : Nat} (hd : 0 < d) (r : Row) : ∃ c : List Nat, c.length = r.1.length ∧ (∀ x ∈ c, x < d) ∧ value r c = boxLow d r := by
  have key : ∀ cs : List Int, ∃ c : List Nat, c.length = cs.length ∧ (∀ x ∈ c, x < d) ∧ dot cs c = (cs.map (dip d)).sum := by
    intro cs
    induction cs with
    | nil => exact ⟨[], rfl, nofun, rfl⟩
    | cons a cs ih =>
      obtain ⟨c, h1, h2, h3⟩ := ih
      by_cases ha : 0 ≤ a
      · refine ⟨0 :: c, congrArg (· + 1) h1, List.forall_mem_cons.mpr ⟨hd, h2⟩, ?_⟩
        have := Int.mul_nonneg ha (Int.natCast_nonneg (d - 1))
        rw [List.map_cons, List.sum_cons, ← h3, dip]
        show a * (0 : Int) + dot cs c = _
        rw [Int.mul_zero]; omega
      · refine ⟨(d - 1) :: c, congrArg (· + 1) h1, List.forall_mem_cons.mpr ⟨by omega, h2⟩, ?_⟩
        have := Int.mul_nonpos_of_nonpos_of_nonneg (a := a) (by omega) (Int.natCast_nonneg (d - 1))
        rw [List.map_cons, List.sum_cons, ← h3, dip]
        show a * ((d - 1 : Nat) : Int) + dot cs c = _
        omega
  obtain ⟨c, h1, h2, h3⟩ := key r.1
  exact ⟨c, h1, h2, congrArg (· + r.2) h3⟩

/-- Why multipliers are refused. **None of these says anything about the needs.** -/
inductive Weak where
  | divisorZero
  /-- The unknown at this place has a negative coefficient in the sum, so a large number for it can satisfy the sum. -/
  | leftover (unknown : Nat) (coefficient : Int)
  /-- The bound for the constant isn't above zero. -/
  | bound (low : Int)
  deriving DecidableEq, Repr

/-- **The check of fixed multipliers.** No case is made. -/
def weigh (d : Nat) (qs : List Need) (ms : Combo) : Option Weak :=
  let r := combine ms (qs.map (loose d))
  if d = 0 then some .divisorZero
  else match Cleap.Bridge.M15Sum.firstNeg r.1 0 with
    | some (i, c) => some (.leftover i c)
    | none => if 0 < boxLow d r then none else some (.bound (boxLow d r))

theorem dot_nonneg : ∀ {cs : List Int}, (∀ c ∈ cs, 0 ≤ c) → ∀ y : List Nat, 0 ≤ dot cs y
  | [], _, _ | _ :: _, _, [] => Int.le_refl _
  | c :: _cs, h, x :: y => Int.add_nonneg (Int.mul_nonneg (h c (.head _)) (Int.natCast_nonneg x)) (dot_nonneg (fun b hb => h b (.tail _ hb)) y)

/-- **With no negative coefficient the least value is at the remainders 0**, and it is the constant. So a sum that serves all cases is one that doesn't
need their remainders. -/
theorem boxLow_eq {d : Nat} {r : Row} (h : ∀ c ∈ r.1, 0 ≤ c) : boxLow d r = r.2 := by
  have key : ∀ as : List Int, (∀ c ∈ as, 0 ≤ c) → (as.map (dip d)).sum = 0 := by
    intro as
    induction as with
    | nil => intro _; rfl
    | cons a cs ih =>
      intro h
      have := Int.mul_nonneg (h a (.head _)) (Int.natCast_nonneg (d - 1))
      rw [List.map_cons, List.sum_cons, ih fun c hc => h c (.tail _ hc), dip]; omega
  unfold boxLow
  rw [key r.1 h]; omega

theorem weigh_none {d : Nat} {qs : List Need} {ms : Combo} (h : weigh d qs ms = none) :
    0 < d ∧ (∀ c ∈ (combine ms (qs.map (loose d))).1, 0 ≤ c) ∧ 0 < boxLow d (combine ms (qs.map (loose d))) := by
  unfold weigh at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hf
      split at h
      · rename_i hb; exact ⟨by omega, Cleap.Bridge.M15Sum.firstNeg_none.mp hf, hb⟩
      · cases h

/-- **One sum for every case**: with the same multipliers the rows of each case add up to a row that nothing satisfies. -/
theorem combo_case {d n : Nat} {qs : List Need} {ms : Combo} (h : weigh d qs ms = none) {c : List Nat} (hc : c ∈ classes d n) :
    let r := combine ms (qs.map (small d c))
    (∀ a ∈ r.1, 0 ≤ a) ∧ 0 < r.2 := by
  obtain ⟨hd, h1, h2⟩ := weigh_none h
  obtain ⟨h3, h4⟩ := constant_bound hd c ms qs
  refine ⟨h3 ▸ h1, Int.not_le.mp fun h5 => ?_⟩
  have h6 := boxLow_le (r := combine ms (qs.map (loose d))) (mem_classes.mp hc).2
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) h5
  omega

/-- **So no case has a solution.** -/
theorem combo_cases {d n : Nat} {qs : List Need} {ms : Combo} (h : weigh d qs ms = none) {c : List Nat} (hc : c ∈ classes d n) (z : List Nat) :
    ¬ Sol (caseRows d qs c) z := fun hz => by
  obtain ⟨h1, h2⟩ := combo_case h hc
  have h3 : dot _ z + _ ≤ 0 := value_combine ms (qs.map (small d c)) z (consOf_holds.mp hz)
  have := dot_nonneg h1 z
  omega

/-- **Accepted multipliers exclude**: the needs have no solution, for any number of unknowns. By step M36's `empty_iff`, that is what all cases say. -/
theorem combo_sound {d : Nat} {qs : List Need} {ms : Combo} (h : weigh d qs ms = none) (y : List Nat) : ¬ AllHold d qs y := fun hy => by
  obtain ⟨c, hc, z, -, hz⟩ := (empty_iff (weigh_none h).1 qs y.length).mp ⟨y, rfl, hy⟩
  refine combo_cases h hc z (consOf_holds.mpr fun r hr => ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact (small_iff (weigh_none h).1 c z q).mpr (hz _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-! ## One derivation, with divisions -/

/-- The loose rows, for steps M23 and M30. -/
def looseRows (d : Nat) (qs : List Need) : List Con := consOf (qs.map (loose d))

/-- **The check of one derivation for all cases.** It is step M23's, on the loose rows. -/
def shared (d n : Nat) (qs : List Need) (D : Derivation) : Bool := decide (0 < d) && (M23Round.check n (looseRows d qs) D).isNone

theorem looseRows_sol {d : Nat} (hd : 0 < d) {qs : List Need} {y : List Nat} (h : AllHold d qs y) : Sol (looseRows d qs) y :=
  consOf_holds.mpr fun r hr => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact loose_holds hd (h q hq)

/-- **An accepted derivation excludes every point**, whatever its remainders are. -/
theorem shared_sound {d n : Nat} {qs : List Need} {D : Derivation} (h : shared d n qs D = true) (y : List Nat) : ¬ AllHold d qs y := fun hy => by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact M23Round.check_sound (Option.isNone_iff_eq_none.mp h2) (looseRows_sol (of_decide_eq_true h1) hy)

/-- **Each case is excluded**, so this evidence stands for step M45's `d ^ n` entries. -/
theorem shared_cases {d n : Nat} {qs : List Need} {D : Derivation} (h : shared d n qs D = true) {c z : List Nat} (hl : c.length = z.length) :
    ¬ Sol (caseRows d qs c) z := fun hz =>
  shared_sound h _ ((caseRows_iff (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) hl qs).mp hz)

/-- **Where the loose rows have a solution, no derivation serves all cases.** Each case may still have its own. -/
theorem no_shared {d n : Nat} {qs : List Need} {y : List Nat} (h : Sol (looseRows d qs) y) (D : Derivation) : shared d n qs D = false := by
  cases hs : shared d n qs D with
  | false => rfl
  | true => exact absurd h (M23Round.check_sound (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hs).2))

/-! ## What a division loses -/

/-- **What is known of a line in the case `c`**: `r` is the line about the loose rows, and `k` the constant of the same line about the rows of the case. The
coefficients are the same. -/
def Below (d : Nat) (c : List Nat) (r : Row) (k : Int) : Prop := value r c ≤ d * k

/-- The rows to start from. -/
theorem below_row {d : Nat} (hd : 0 < d) (c : List Nat) (q : Need) : Below d c (loose d q) (small d c q).2 := (small_bound hd c q).2

/-- **A sum keeps the bound**, and loses nothing. -/
theorem below_plus {d : Nat} {c : List Nat} {r t : Row} {k j : Int} {m : Int} (hm : 0 ≤ m) (hr : Below d c r k) (ht : Below d c t j) :
    Below d c (plus (r.1.map (m * ·)) t.1, m * r.2 + t.2) (m * k + j) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  have h1 := Int.mul_le_mul_of_nonneg_left hr hm
  have h2 : dot t.1 c + t.2 ≤ d * j := ht
  have h3 : (m : Int) * value r c = m * dot r.1 c + m * r.2 := Int.mul_add _ _ _
  show dot (plus _ _) c + (m * r.2 + t.2) ≤ d * (m * k + j)
  rw [dot_plus, dot_scale, Int.mul_add, Int.mul_left_comm (d : Int) m]
  omega

/-- **A division keeps the bound too.** But the constant of the case is rounded up for its own remainders, and that of the loose row once for all of them. This
is the place where something can be lost: where the end of a derivation needs the first rounding, the loose rows don't have it. -/
theorem below_div {d e : Nat} {c : List Nat} {r : Row} {k : Int} (he : 0 < e) (hr : Below d c r k) (h : ∀ a ∈ r.1, a % (e : Int) = 0) :
    Below d c (M23Round.divide e r) (M23Round.ceil k e) := by
  have hdot := (Diff.dot_div c fun a ha => Int.dvd_of_emod_eq_zero (h a ha)).symm
  have hk : (e : Int) * -M23Round.ceil k e + k ≤ 0 := (M23Round.div_iff he _ k).mpr (by omega)
  have hr : dot r.1 c + r.2 ≤ d * k := hr
  have h1 : (e : Int) * (dot (r.1.map (· / (e : Int))) c - d * M23Round.ceil k e) + r.2 ≤ 0 := by
    rw [Int.mul_sub, hdot, Int.mul_left_comm]
    have := Int.mul_le_mul_of_nonneg_left (show k ≤ e * M23Round.ceil k e by rw [Int.mul_neg] at hk; omega) (Int.natCast_nonneg d)
    omega
  have := (M23Round.div_iff he _ r.2).mp h1
  show dot (r.1.map (· / (e : Int))) c + M23Round.ceil r.2 e ≤ d * M23Round.ceil k e
  omega

/-- **At the end** the constant of the case is above zero, if that of the loose row is. -/
theorem below_end {d : Nat} {c : List Nat} {r : Row} {k : Int} (hr : Below d c r k) (h : ∀ a ∈ r.1, 0 ≤ a) (h0 : 0 < r.2) : 0 < k :=
  Int.not_le.mp fun hk => by
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) hk
    have := dot_nonneg h c
    have hr : dot r.1 c + r.2 ≤ d * k := hr
    omega

/-! ## The search -/

/-- The answers, each with what was checked, or step M45's reason why there is none. -/
inductive Reply (d n : Nat) (qs : List Need) where
  | point (y : List Nat) (length : y.length = n) (holds : AllHold d qs y)
  /-- One derivation for all cases. -/
  | shared (D : Derivation) (ok : shared d n qs D = true)
  /-- One for each case, by step M45. -/
  | cases (es : List Entry) (ok : check d n qs es = none)
  | stopped (why : Halt)

/-- What was done, for the loose rows and for the cases. It is no evidence. -/
structure Effort where
  pivots : Nat
  after : Work
  deriving DecidableEq, Repr

/-- Step M45's search, after `pivots` steps for the loose rows. -/
def explicit (lim : Limits) (d n : Nat) (qs : List Need) (pivots : Nat) : Reply d n qs × Effort :=
  match cover lim d n qs with
  | (.point y h1 h2, w) => (.point y h1 h2, ⟨pivots, w⟩)
  | (.excluded es ok, w) => (.cases es ok, ⟨pivots, w⟩)
  | (.stopped why, w) => (.stopped why, ⟨pivots, w⟩)

/-- **First one derivation for all cases, then the cases.** Step M30's finder gets the loose rows. A point of these is tried on the needs, and if it fails
there it says nothing. -/
def settle (lim : Limits) (d n : Nat) (qs : List Need) : Reply d n qs × Effort :=
  if d = 0 ∨ lim.size < coefficient d qs then explicit lim d n qs 0
  else
    let (r, w) := M30Bound.find lim.one n (looseRows d qs)
    match r with
    | .excluded D _ => if h : shared d n qs D = true then (.shared D h, ⟨w.pivots, ⟨0, 0⟩⟩) else explicit lim d n qs w.pivots
    | .point y .. => if h : y.length = n ∧ AllHold d qs y then (.point y h.1 h.2, ⟨w.pivots, ⟨0, 0⟩⟩) else explicit lim d n qs w.pivots
    | .stopped _ => explicit lim d n qs w.pivots

def Reply.excludes {d n : Nat} {qs : List Need} : Reply d n qs → Bool
  | .shared .. | .cases .. => true
  | _ => false

/-- **Both kinds of exclusion say the same.** -/
theorem settle_sound {d n : Nat} {qs : List Need} {r : Reply d n qs} (h : r.excludes = true) : ¬ ∃ y : List Nat, y.length = n ∧ AllHold d qs y := by
  cases r with
  | shared D ok => exact fun ⟨y, _, hy⟩ => shared_sound ok y hy
  | cases es ok => exact check_sound ok
  | point | stopped => cases h

/-! ## The original rows and the original term -/

/-- **One derivation excludes the rows** out of which the unknown at `i` was taken. -/
theorem rows_shared {d n i : Nat} {rows : List Row} {p : Parts} (hp : takeOut d n i rows = .ok p) {D : Derivation} {m : Nat}
    (h : shared d m (needs d p) D = true) : ¬ ∃ y : List Nat, y.length = n ∧ Holds rows y := fun ⟨y, hl, hy⟩ => by
  have hi : i < y.length := by rw [hl]; exact (takeOut_ok hp).2.1
  exact shared_sound h (without i y) ((takeOut_iff hp _).mpr ⟨at0 y i, by rw [insertAt_without hi]; exact hy⟩)

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)

/-- **It is an exclusion of the original term**: the term has no total value. -/
theorem term_shared {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {d i m : Nat} {p : Parts}
    (hp : takeOut d (system (numIx ρ) 0 e).1 i (rowsOf (system (numIx ρ) 0 e).2) = .ok p) {D : Derivation} (h : shared d m (needs d p) D = true) :
    Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  rows_shared hp h ⟨y, hl, rowsOf_holds.mpr hy⟩

end Cleap.Bridge.M55Shared
