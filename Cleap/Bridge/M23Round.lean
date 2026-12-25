import Cleap.Bridge.M15Sum

/-!
# Cleap.Bridge.M23Round: derivations with integer rounding (step M23, an experiment)

doc/TASK-LEAN-PARALLEL-501.md M23; doc/reports/REPORT-M23.md. A list of multipliers proves that some rows have no solution in fractions. So it can't
show that `2x = 7` has none in whole numbers. Here a row may also be divided by a common divisor of its coefficients, and its constant is
then rounded up: from `2x - 7 ≤ 0` follows `x - 3 ≤ 0`, and from `7 - 2x ≤ 0` follows `4 - x ≤ 0`.
**No rule and no table reads this module.**

* `div_iff`: the arithmetic of one division, for every whole number.
* `Derivation`: a list of lines. Each says which row it derives, and how: by adding up rows with multipliers, or by a division. It may use the
  rows of the request, the lines before it, and `0 ≤ y` for each unknown. The last part names the row that can't hold.
* `check`: accepts a derivation, or says what is wrong with it and where. It works each line out again.
* `check_sound`: for an accepted derivation no natural numbers satisfy the rows.
* `value_excl`: with the rows of a requested value, built here from the request, that value isn't derived. `guards_excl`: with the rows of the
  guards alone, no value is. `guards_of_value`: a derivation about a request that names no row of its equation is of the second kind.
* `subst_iff`: the requested number may be put in for the unknown it equates. This is a sum with one of the equation's two rows, and which one
  depends on the sign of the coefficient.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M23Round

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M13Sum (dot_lin2)
open Cleap.Bridge.M15Sum (firstNeg firstNeg_none)
open Cleap.Bridge.SumFibre (numIx)

/-! ## One division -/

/-- `k / d` rounded up. Step M11 has the arithmetic, for edges from one divided guard. -/
def ceil (k : Int) (d : Nat) : Int := Diff.ceilDiv k d

/-- **The rule of rounding**: `d · t + k ≤ 0` says the same of a whole number `t` as `t + ⌈k / d⌉ ≤ 0`. -/
theorem div_iff {d : Nat} (hd : 0 < d) (t k : Int) : (d : Int) * t + k ≤ 0 ↔ t + ceil k d ≤ 0 := by
  have h := Diff.le_mul_iff (Int.natCast_pos.mpr hd) k (-t)
  rw [Int.mul_neg] at h
  exact Int.add_le_zero_iff_le_neg'.trans (h.trans Int.add_le_zero_iff_le_neg'.symm)

/-! ## Rows -/

/-- `Σ c · y + k ≤ 0`: the coefficients and the constant. -/
abbrev Row : Type := List Int × Int

/-- A row about `n` unknowns that holds at the numbers `y`. -/
def Holds (n : Nat) (y : List Nat) (r : Row) : Prop := r.1.length = n ∧ dot r.1 y + r.2 ≤ 0

/-- The row divided by `d`. Its meaning is that of the row only where `d` divides every coefficient. -/
def divide (d : Nat) (r : Row) : Row := (r.1.map (· / (d : Int)), ceil r.2 d)

/-- **A division keeps the solutions**, in both directions. -/
theorem divide_iff {n d : Nat} {y : List Nat} {r : Row} (hd : 0 < d) (h : ∀ c ∈ r.1, c % (d : Int) = 0) :
    Holds n y (divide d r) ↔ Holds n y r := by
  unfold Holds divide
  rw [List.length_map, Diff.dot_div y fun c hc => Int.dvd_of_emod_eq_zero (h c hc), div_iff hd]

/-- `m` times a row, and another. -/
def plus (m : Int) (r t : Row) : Row := (lin2 m r.1 1 t.1, m * r.2 + t.2)

theorem plus_length {n : Nat} {m : Int} {r t : Row} (hr : r.1.length = n) (ht : t.1.length = n) : (plus m r t).1.length = n := by
  unfold plus lin2; rw [List.length_zipWith, hr, ht, Nat.min_self]

theorem plus_eval {m : Int} {r t : Row} {y : List Nat} (h : r.1.length = t.1.length) :
    dot (plus m r t).1 y + (plus m r t).2 = m * (dot r.1 y + r.2) + (dot t.1 y + t.2) := by
  unfold plus; rw [dot_lin2 h, Int.mul_add]; omega

theorem plus_holds {n : Nat} {m : Int} {r t : Row} {y : List Nat} (hm : 0 ≤ m) (hr : Holds n y r) (ht : Holds n y t) :
    Holds n y (plus m r t) := by
  refine ⟨plus_length hr.1 ht.1, ?_⟩
  rw [plus_eval (hr.1.trans ht.1.symm)]
  have := Int.mul_nonpos_of_nonneg_of_nonpos hm hr.2
  have := ht.2
  omega

theorem dot_minus_unit : ∀ (n j : Nat) (y : List Nat), dot (unit n j (-1)) y ≤ 0
  | 0, _, _ => Int.le_refl _
  | _ + 1, 0, [] | _ + 1, _ + 1, [] => Int.le_refl _
  | n + 1, 0, x :: xs => by
    show -1 * (x : Int) + dot (List.replicate n 0) xs ≤ 0
    rw [dot_zeros]; omega
  | n + 1, j + 1, x :: xs => by
    show 0 * (x : Int) + dot (unit n j (-1)) xs ≤ 0
    have := dot_minus_unit n j xs
    omega

theorem unit_length : ∀ (n j : Nat) (l : Int), (unit n j l).length = n
  | 0, _, _ => rfl
  | _ + 1, 0, _ => congrArg (· + 1) List.length_replicate
  | n + 1, j + 1, l => congrArg (· + 1) (unit_length n j l)

/-! ## Derivations -/

/-- **Where a row comes from.** All are counted from 0. -/
inductive Src where
  /-- A row of the request: the guards in their order, then the value is at most the number, and at least. -/
  | row (i : Nat)
  /-- An earlier line. -/
  | line (i : Nat)
  /-- `0 ≤ y`, for the unknown at a position, the innermost first. -/
  | unknown (j : Nat)
  deriving DecidableEq, Repr

inductive Rule where
  /-- Rows added up, each with its multiplier. The check wants them to be 0 or more. -/
  | sum (parts : List (Int × Src))
  /-- A row divided by a number, with its constant rounded up. -/
  | div (d : Nat) (of : Src)
  deriving DecidableEq, Repr

/-- A row, and how it follows. The row could be left out, since the check works it out again. It is there to be read. -/
structure Line where
  how : Rule
  says : Row
  deriving DecidableEq, Repr

/-- The lines, and the row that no natural numbers satisfy. -/
structure Derivation where
  lines : List Line
  last : Src
  deriving DecidableEq, Repr

/-- **Why a line or the end is refused.** -/
inductive Why where
  | noRow (i : Nat)
  /-- The row isn't over the unknowns of the system. -/
  | width (i length : Nat)
  | noUnknown (j : Nat)
  /-- The line that is named isn't before this one. -/
  | notEarlier (i : Nat)
  | negative (multiplier : Int)
  | byZero
  /-- The divisor doesn't divide this coefficient. -/
  | remainder (unknown : Nat) (coefficient : Int)
  /-- What follows is another row than the one that the line says. -/
  | differs (derived : Row)
  /-- The last row can be satisfied: an unknown has a negative coefficient, so a large number does it. -/
  | leftover (unknown : Nat) (coefficient : Int)
  /-- The last row holds where every unknown is 0. -/
  | holds (constant : Int)
  deriving DecidableEq, Repr

/-- The place, a line or the end, and the reason. -/
inductive Refused where
  | line (i : Nat) (why : Why)
  | last (why : Why)
  deriving DecidableEq, Repr

/-! ## The check -/

/-- The row that a source names, for a line with `before` lines before it. -/
def find (n : Nat) (gs : List Con) (ls : List Line) (before : Nat) : Src → Except Why Row
  | .row i => match gs[i]? with
    | some c => if c.cs.length = n then .ok (c.cs, c.k) else .error (.width i c.cs.length)
    | none => .error (.noRow i)
  | .line i => match ls[i]? with
    | some l => if i < before then .ok l.says else .error (.notEarlier i)
    | none => .error (.notEarlier i)
  | .unknown j => if j < n then .ok (unit n j (-1), 0) else .error (.noUnknown j)

/-- The rows added up. -/
def total (n : Nat) (look : Src → Except Why Row) : List (Int × Src) → Except Why Row
  | [] => .ok (List.replicate n 0, 0)
  | (m, s) :: ps =>
    if m < 0 then .error (.negative m) else
    match look s, total n look ps with
    | .ok r, .ok t => .ok (plus m r t)
    | .error w, _ | .ok _, .error w => .error w

/-- The first coefficient that `d` doesn't divide, with its position. -/
def firstLeft (d : Nat) : List Int → Nat → Option (Nat × Int)
  | [], _ => none
  | c :: cs, i => if c % (d : Int) = 0 then firstLeft d cs (i + 1) else some (i, c)

/-- What a rule gives. -/
def derive (n : Nat) (look : Src → Except Why Row) : Rule → Except Why Row
  | .sum ps => total n look ps
  | .div d s =>
    if d = 0 then .error .byZero else
    match look s with
    | .error w => .error w
    | .ok r => match firstLeft d r.1 0 with
      | some (i, c) => .error (.remainder i c)
      | none => .ok (divide d r)

/-- One line: nothing where it follows. -/
def wrong (n : Nat) (look : Src → Except Why Row) (l : Line) : Option Why :=
  match derive n look l.how with
  | .error w => some w
  | .ok r => if r = l.says then none else some (.differs r)

/-- The lines from number `i` on. -/
def firstWrong (n : Nat) (gs : List Con) (all : List Line) : Nat → List Line → Option Refused
  | _, [] => none
  | i, l :: ls => match wrong n (find n gs all i) l with
    | some w => some (.line i w)
    | none => firstWrong n gs all (i + 1) ls

/-- **A row that no natural numbers satisfy**: no coefficient is negative, and the constant is positive. No division is needed for this. -/
def ends (r : Row) : Option Why := match firstNeg r.1 0 with
  | some (i, c) => some (.leftover i c)
  | none => if 0 < r.2 then none else some (.holds r.2)

/-- **The check**, for `n` unknowns and the rows `gs`: nothing where the derivation is accepted. -/
def check (n : Nat) (gs : List Con) (D : Derivation) : Option Refused :=
  match firstWrong n gs D.lines 0 D.lines with
  | some r => some r
  | none => match find n gs D.lines D.lines.length D.last with
    | .error w => some (.last w)
    | .ok r => (ends r).map .last

/-! ## Soundness -/

variable {n : Nat} {gs : List Con} {y : List Nat}

theorem total_sound {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → Holds n y r) :
    ∀ {ps : List (Int × Src)} {r : Row}, total n look ps = .ok r → Holds n y r
  | [], _, e => by
    cases e
    refine ⟨List.length_replicate, ?_⟩
    show dot (List.replicate n 0) y + 0 ≤ 0
    rw [dot_zeros]; exact Int.le_refl _
  | (m, s) :: ps, r, e => by
    dsimp only [total] at e
    split at e
    · cases e
    · rename_i hm
      split at e
      · rename_i r' t hr ht
        cases e
        exact plus_holds (Int.not_lt.mp hm) (h _ _ hr) (total_sound h ht)
      · cases e
      · cases e

theorem firstLeft_none {d : Nat} : ∀ {cs : List Int} {i : Nat}, firstLeft d cs i = none → ∀ c ∈ cs, c % (d : Int) = 0
  | [], _, _ => fun _ h => nomatch h
  | c :: cs, i, h => by
    unfold firstLeft at h
    split at h
    · rename_i hc
      intro b hb
      cases hb with
      | head => exact hc
      | tail _ hb => exact firstLeft_none h b hb
    · cases h

/-- **A rule keeps every solution.** -/
theorem derive_sound {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → Holds n y r) :
    ∀ {R : Rule} {r : Row}, derive n look R = .ok r → Holds n y r
  | .sum _, _, e => total_sound h e
  | .div d s, r, e => by
    dsimp only [derive] at e
    split at e
    · cases e
    · rename_i hd
      split at e
      · cases e
      · rename_i r' hr
        split at e
        · cases e
        · rename_i hl
          cases e
          exact (divide_iff (Nat.pos_of_ne_zero hd) (firstLeft_none hl)).mpr (h _ _ hr)

theorem wrong_none {look : Src → Except Why Row} {l : Line} (h : wrong n look l = none) : derive n look l.how = .ok l.says := by
  unfold wrong at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · rename_i e; rw [hr, e]
    · cases h

theorem firstWrong_none {all : List Line} : ∀ {ls : List Line} {i : Nat}, firstWrong n gs all i ls = none →
    ∀ (k : Nat) (l : Line), ls[k]? = some l → wrong n (find n gs all (i + k)) l = none
  | [], _, _, _, _, e => nomatch e
  | l :: ls, i, h, k, l', e => by
    unfold firstWrong at h
    split at h
    · cases h
    · rename_i hl
      cases k with
      | zero => cases e; exact hl
      | succ k =>
        have := firstWrong_none h k l' e
        rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- Where the lines before are right, every source is. -/
theorem find_sound {ls : List Line} {before : Nat} (hy : Sol gs y)
    (h : ∀ (i : Nat) (l : Line), i < before → ls[i]? = some l → Holds n y l.says) (s : Src) (r : Row)
    (e : find n gs ls before s = .ok r) : Holds n y r := by
  cases s with
  | row i =>
    dsimp only [find] at e
    split at e
    · rename_i c hc
      split at e
      · rename_i hl
        cases e
        exact ⟨hl, of_decide_eq_true (hy c (List.mem_of_getElem? hc))⟩
      · cases e
    · cases e
  | line i =>
    dsimp only [find] at e
    split at e
    · rename_i l hl
      split at e
      · rename_i hi; cases e; exact h i l hi hl
      · cases e
    · cases e
  | unknown j =>
    dsimp only [find] at e
    split at e
    · cases e
      refine ⟨unit_length .., ?_⟩
      have := dot_minus_unit n j y
      show dot (unit n j (-1)) y + 0 ≤ 0
      omega
    · cases e

theorem lines_sound {ls : List Line} (hy : Sol gs y) (h : firstWrong n gs ls 0 ls = none) :
    ∀ (b i : Nat) (l : Line), i < b → ls[i]? = some l → Holds n y l.says
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | b + 1, i, l, hi, e => by
    have hl := wrong_none (firstWrong_none h i l e)
    rw [Nat.zero_add] at hl
    exact derive_sound (find_sound hy fun j l' hj e' => lines_sound hy h b j l' (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)) e') hl

theorem ends_sound {r : Row} (h : ends r = none) : ¬ Holds n y r := fun hr => by
  unfold ends at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · rename_i hk
      have hp : nonneg r.1 = true := List.all_eq_true.mpr fun c hc => decide_eq_true (firstNeg_none.mp hf c hc)
      have := dot_mono hp (LE.zeros y)
      rw [M13Sum.dot_at_zeros] at this
      have := hr.2
      omega
    · cases h

/-- **Soundness**: an accepted derivation leaves no natural numbers for the rows. -/
theorem check_sound {D : Derivation} (h : check n gs D = none) : ¬ Sol gs y := fun hy => by
  unfold check at h
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
    · rename_i r hr
      exact ends_sound (Option.map_eq_none_iff.mp h) (find_sound hy (fun i l hi => lines_sound hy hl _ i l hi) _ _ hr)

/-- **One solution rules every derivation out.** -/
theorem check_of_sol (hy : Sol gs y) (D : Derivation) : (check n gs D).isSome = true := by
  cases h : check n gs D with
  | some _ => rfl
  | none => exact absurd hy (check_sound h)

/-! ## The rows of a request, and of the guards alone -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {D : Derivation}

/-- The derivation against the rows of one requested value, which are built here again. -/
def checkValue (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (D : Derivation) : Option Refused :=
  check (valueSystem ρ e v).1 (valueSystem ρ e v).2 D

/-- The derivation against the guards alone. -/
def checkGuards (ρ : Env Γ) (e : Tm Γ a) (D : Derivation) : Option Refused :=
  check (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 D

/-- **An accepted derivation about a requested value excludes it**, where it is total. It says nothing about another value. -/
theorem value_excl (h : checkValue ρ e v D = none) (hv : Total v) : ¬ Derives ρ e v := fun hd => by
  obtain ⟨y, -, hy⟩ := valueSystem_sol hv hd
  exact check_sound h hy

/-- **One about the guards alone excludes every value.** -/
theorem guards_excl (h : checkGuards ρ e D = none) : Cleap.Bridge.AbsRules.Excl ρ e := by
  intro v hv hd
  obtain ⟨y, -, hy⟩ := system_sol (Under.zero ρ) hv hd
  exact check_sound h hy

/-- **A value with a derivation is never excluded.** -/
theorem checkValue_of_derives (hv : Total v) (hd : Derives ρ e v) (D : Derivation) : (checkValue ρ e v D).isSome = true := by
  cases h : checkValue ρ e v D with
  | some _ => rfl
  | none => exact absurd hd (value_excl h hv)

end Request

/-! ## Which rows a derivation names -/

def Src.below (m : Nat) : Src → Bool
  | .row i => decide (i < m)
  | _ => true

def Rule.below (m : Nat) : Rule → Bool
  | .sum ps => ps.all fun p => p.2.below m
  | .div _ s => s.below m

/-- Every row that it names is one of the first `m`. -/
def Derivation.below (m : Nat) (D : Derivation) : Bool := (D.lines.all fun l => l.how.below m) && D.last.below m

theorem find_append {ex : List Con} {ls : List Line} {b : Nat} {s : Src} (h : s.below gs.length = true) :
    find n (gs ++ ex) ls b s = find n gs ls b s := by
  cases s with
  | row i =>
    dsimp only [find]
    rw [List.getElem?_append_left (of_decide_eq_true h)]
  | line _ => rfl
  | unknown _ => rfl

theorem total_congr {f g : Src → Except Why Row} {m : Nat} (h : ∀ s, s.below m = true → f s = g s) :
    ∀ {ps : List (Int × Src)}, (ps.all fun p => p.2.below m) = true → total n f ps = total n g ps
  | [], _ => rfl
  | (_, s) :: ps, hp => by
    have hp := Bool.and_eq_true_iff.mp hp
    unfold total
    rw [h s hp.1, total_congr h (ps := ps) hp.2]

theorem derive_congr {f g : Src → Except Why Row} {m : Nat} (h : ∀ s, s.below m = true → f s = g s) :
    ∀ {R : Rule}, R.below m = true → derive n f R = derive n g R
  | .sum _, hR => total_congr h hR
  | .div _ s, hR => by dsimp only [derive]; rw [h s hR]

theorem firstWrong_append {ex : List Con} {all : List Line} : ∀ {ls : List Line} {i : Nat},
    (ls.all fun l => l.how.below gs.length) = true → firstWrong n (gs ++ ex) all i ls = firstWrong n gs all i ls
  | [], _, _ => rfl
  | l :: ls, i, h => by
    have h := Bool.and_eq_true_iff.mp h
    unfold firstWrong wrong
    rw [derive_congr (fun s hs => find_append hs) h.1, firstWrong_append h.2]

/-- **Rows that a derivation doesn't name make no difference to it.** -/
theorem check_append {ex : List Con} {D : Derivation} (h : D.below gs.length = true) : check n (gs ++ ex) D = check n gs D := by
  have h := Bool.and_eq_true_iff.mp h
  unfold check
  rw [firstWrong_append h.1, find_append h.2]

/-- **No value at all**, from a derivation about one value that names no row of its equation. -/
theorem guards_of_value {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {D : Derivation}
    (hb : D.below (system (numIx ρ) 0 e).2.length = true) (h : checkValue ρ e v D = none) : Cleap.Bridge.AbsRules.Excl ρ e :=
  guards_excl ((check_append hb).symm.trans h)

/-! ## The requested number in the place of its unknown -/

/-- The part that takes `t` times an equation away or adds it: its two rows are `up` and `down`, one the negative of the other. -/
def equal (t : Int) (up down : Src) : Int × Src := if 0 ≤ t then (t, up) else (-t, down)

/-- The other row of an equation. -/
def Row.neg (r : Row) : Row := (r.1.map (-·), -r.2)

theorem Row.neg_eval (r : Row) (y : List Nat) : dot r.neg.1 y + r.neg.2 = -(dot r.1 y + r.2) := by
  show dot (r.1.map (-·)) y + -r.2 = _
  rw [dot_neg]; omega

theorem equal_total {look : Src → Except Why Row} {t : Int} {up down s : Src} {u r : Row} (hu : look up = .ok u) (hd : look down = .ok u.neg)
    (hs : look s = .ok r) : total n look [equal t up down, (1, s)] =
      .ok (plus (equal t up down).1 (if 0 ≤ t then u else u.neg) (plus 1 r (List.replicate n 0, 0))) := by
  unfold equal
  split
  · rename_i ht
    show total n look [(t, up), (1, s)] = _
    unfold total total total
    rw [ite_eq_right (Int.not_lt.mpr ht), hu, hs]; rfl
  · rename_i ht
    show total n look [(-t, down), (1, s)] = _
    unfold total total total
    rw [ite_eq_right (by omega), hd, hs]; rfl

/-- **`t` times an equation may be added to a row, with any sign of `t`**, and no solution is lost or gained. For a positive `t` the row "at
most" is used, for a negative one "at least", so putting a requested number in for its unknown needs both. -/
theorem subst_iff {look : Src → Except Why Row} {t : Int} {up down s : Src} {u r : Row} (hu : look up = .ok u) (hd : look down = .ok u.neg)
    (hs : look s = .ok r) (hr : r.1.length = n) (h1 : Holds n y u) (h2 : Holds n y u.neg) :
    ∃ q, derive n look (.sum [equal t up down, (1, s)]) = .ok q ∧ (Holds n y q ↔ Holds n y r) := by
  refine ⟨_, equal_total hu hd hs, ?_⟩
  have e : dot u.1 y + u.2 = 0 := by
    have h1 := h1.2
    have h2 := h2.2
    rw [Row.neg_eval] at h2; omega
  have hz : (List.replicate n (0 : Int)).length = n := List.length_replicate
  have hw : (if 0 ≤ t then u else u.neg).1.length = n ∧ dot (if 0 ≤ t then u else u.neg).1 y + (if 0 ≤ t then u else u.neg).2 = 0 := by
    split
    · exact ⟨h1.1, e⟩
    · exact ⟨h2.1, by rw [Row.neg_eval, e]; rfl⟩
  have h1r : (plus 1 r (List.replicate n 0, 0)).1.length = n := plus_length hr hz
  have hv : dot (plus 1 r (List.replicate n 0, 0)).1 y + (plus 1 r (List.replicate n 0, 0)).2 = dot r.1 y + r.2 := by
    rw [plus_eval (hr.trans hz.symm)]
    show _ + (dot (List.replicate n 0) y + 0) = _
    rw [dot_zeros]; omega
  unfold Holds
  rw [plus_length hw.1 h1r, plus_eval (hw.1.trans h1r.symm), hw.2, hv, hr, Int.mul_zero, Int.zero_add]

end Cleap.Bridge.M23Round
