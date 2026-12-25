import Cleap.Bridge.M23Round

/-!
# Cleap.Bridge.M28Reuse: the values for which one derivation can be used again (step M28, an experiment)

doc/TASK-LEAN-AFTER-554.md M28; doc/reports/REPORT-M28.md. A derivation of step M23 excludes one requested value. Here its rules are kept, the
rows that it writes down are left out, and the value changes. **No rule and no table reads this module.**

* `Graph`, `redo`, `again`: the rules, the derivation that they give for some rows, and M23's `check` of it. `again_iff`: `again` accepts
  exactly where some derivation with these rules is accepted, so nothing is lost by working the rows out.
* **The requested value is written `r + P · t`**, and `t` is one more unknown, with its coefficient in front of each row (`classRows`). The same
  rules then work out all rows of one remainder `r` at once. A division has to be exact for the coefficient of `t` too, which asks for a
  period `P` that is large enough.
* `reach`: for each remainder, the numbers `t` for which the last row can't hold: none, all, from one on, or up to one. `reach_iff`: these are
  exactly the values for which the rules can be used again. `reach_enough`: the product of the divisors is a period that always works.
* `sums_convex`: without a division the values have no hole. `up_closed`, `down_closed`: nor with divisions, if only one of the equation's two
  rows is named. `M28Tests` has holes where both are.
* `checkReach` checks a set that is claimed. `reach_excl` is about one value, `reach_none` about the request as a whole.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M28Reuse

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M15Sum (firstNeg firstNeg_none)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round

/-! ## The rules without their rows -/

/-- The rules of a derivation, and the row that can't hold. -/
structure Graph where
  rules : List Rule
  last : Src
  deriving DecidableEq, Repr

def graphOf (D : Derivation) : Graph := ⟨D.lines.map (·.how), D.last⟩

/-- A source, where the rows that are made so far are `done`. `fixed` gives the others. -/
def look (fixed : Src → Except Why Row) (done : List Row) : Src → Except Why Row
  | .line i => match done[i]? with
    | some r => .ok r
    | none => .error (.notEarlier i)
  | s => fixed s

/-- The rows that the rules give, one after another. -/
def rowsFrom (n : Nat) (fixed : Src → Except Why Row) : List Rule → List Row → Except Refused (List Row)
  | [], done => .ok done
  | R :: Rs, done => match derive n (look fixed done) R with
    | .error w => .error (.line done.length w)
    | .ok r => rowsFrom n fixed Rs (done ++ [r])

/-- The rows of a system and `0 ≤ y`, as M23 reads them. -/
abbrev given (n : Nat) (gs : List Con) : Src → Except Why Row := find n gs [] 0

/-- **The derivation that the rules give** for the rows `gs`, or the first rule that can't be used. -/
def redo (n : Nat) (gs : List Con) (g : Graph) : Except Refused Derivation :=
  match rowsFrom n (given n gs) g.rules [] with
  | .error w => .error w
  | .ok rows => .ok ⟨g.rules.zipWith Line.mk rows, g.last⟩

/-- **The rules used again**, with M23's check at the end. -/
def again (n : Nat) (gs : List Con) (g : Graph) : Option Refused :=
  match redo n gs g with
  | .error w => some w
  | .ok D => check n gs D

section Rows

variable {n : Nat} {gs : List Con}

theorem find_look {pre ls : List Line} (s : Src) :
    find n gs (pre ++ ls) pre.length s = look (given n gs) (pre.map (·.says)) s := by
  cases s with
  | row _ => rfl
  | unknown _ => rfl
  | line i =>
    dsimp only [find, look]
    rw [List.getElem?_map]
    by_cases h : i < pre.length
    · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
      exact ite_eq_left h
    · rw [List.getElem?_eq_none (Nat.not_lt.mp h)]
      split
      · exact ite_eq_right h
      · rfl

/-- The rows of an accepted list of lines are those that its rules give. -/
theorem rows_of_lines : ∀ {ls pre : List Line}, firstWrong n gs (pre ++ ls) pre.length ls = none →
    rowsFrom n (given n gs) (ls.map (·.how)) (pre.map (·.says)) = .ok ((pre ++ ls).map (·.says))
  | [], pre, _ => by rw [List.append_nil]; rfl
  | l :: ls, pre, h => by
    unfold firstWrong at h
    split at h
    · cases h
    · rename_i hl
      have hd := wrong_none hl
      rw [funext find_look] at hd
      have := rows_of_lines (ls := ls) (pre := pre ++ [l]) (by rw [List.append_assoc, List.length_append]; exact h)
      rw [List.map_cons]
      unfold rowsFrom
      rw [hd]
      rw [List.map_append, List.append_assoc] at this
      exact this

/-- And the rules and their rows are a list of lines that is accepted. -/
theorem lines_of_rows : ∀ {Rs : List Rule} {pre : List Line} {rows : List Row},
    rowsFrom n (given n gs) Rs (pre.map (·.says)) = .ok rows →
    ∃ ls, ls.map (·.how) = Rs ∧ rows = (pre ++ ls).map (·.says) ∧ firstWrong n gs (pre ++ ls) pre.length ls = none
  | [], pre, rows, h => ⟨[], rfl, by cases h; rw [List.append_nil], rfl⟩
  | R :: Rs, pre, rows, h => by
    unfold rowsFrom at h
    split at h
    · cases h
    · rename_i r hr
      obtain ⟨ls, h1, h2, h3⟩ := lines_of_rows (Rs := Rs) (pre := pre ++ [⟨R, r⟩]) (rows := rows) (by rw [List.map_append]; exact h)
      rw [List.append_assoc] at h2 h3
      rw [List.length_append] at h3
      refine ⟨⟨R, r⟩ :: ls, by rw [List.map_cons, h1], h2, ?_⟩
      have hw : wrong n (find n gs (pre ++ ⟨R, r⟩ :: ls) pre.length) ⟨R, r⟩ = none := by
        unfold wrong
        rw [funext find_look, hr]
        exact ite_eq_left rfl
      unfold firstWrong
      rw [hw]
      exact h3

theorem zip_lines : ∀ ls : List Line, (ls.map (·.how)).zipWith Line.mk (ls.map (·.says)) = ls
  | [] => rfl
  | l :: ls => congrArg (l :: ·) (zip_lines ls)

theorem check_look {ls : List Line} {s : Src} (h : firstWrong n gs ls 0 ls = none) : check n gs ⟨ls, s⟩ =
    match look (given n gs) (ls.map (·.says)) s with | .error w => some (.last w) | .ok r => (ends r).map .last := by
  have := find_look (n := n) (gs := gs) (pre := ls) (ls := []) s
  rw [List.append_nil] at this
  unfold check
  rw [h]
  dsimp only
  rw [this]
  cases look (given n gs) (ls.map (·.says)) s <;> rfl

/-- **What `again` accepts**, in terms of the rows. -/
theorem again_rows {g : Graph} : again n gs g = none ↔
    ∃ rows r, rowsFrom n (given n gs) g.rules [] = .ok rows ∧ look (given n gs) rows g.last = .ok r ∧ ends r = none := by
  unfold again redo
  constructor
  · intro h
    split at h
    · cases h
    · rename_i D hD
      split at hD
      · cases hD
      · rename_i rows hr
        cases hD
        obtain ⟨ls, h1, h2, h3⟩ := lines_of_rows (pre := []) hr
        have h2 : rows = ls.map (·.says) := h2
        have h3 : firstWrong n gs ls 0 ls = none := h3
        rw [← h1, h2, zip_lines, check_look h3, ← h2] at h
        split at h
        · cases h
        · rename_i r hl
          exact ⟨rows, r, hr, hl, Option.map_eq_none_iff.mp h⟩
  · rintro ⟨rows, r, hr, hl, he⟩
    obtain ⟨ls, h1, h2, h3⟩ := lines_of_rows (pre := []) hr
    have h2 : rows = ls.map (·.says) := h2
    have h3 : firstWrong n gs ls 0 ls = none := h3
    rw [hr]
    dsimp only
    rw [← h1, h2, zip_lines, check_look h3, ← h2, hl]
    exact Option.map_eq_none_iff.mpr he

/-- **An accepted derivation is the one that its rules give.** -/
theorem redo_graph {D : Derivation} (h : check n gs D = none) : redo n gs (graphOf D) = .ok D := by
  unfold check at h
  split at h
  · cases h
  · rename_i hl
    have := rows_of_lines (pre := []) hl
    unfold redo graphOf
    dsimp only
    rw [show rowsFrom n (given n gs) (D.lines.map (·.how)) [] = .ok (D.lines.map (·.says)) from this]
    dsimp only
    rw [zip_lines]

/-- **Working the rows out loses nothing**: the rules are accepted exactly where some derivation with these rules is. -/
theorem again_iff {g : Graph} : again n gs g = none ↔ ∃ D, graphOf D = g ∧ check n gs D = none := by
  constructor
  · intro h
    obtain ⟨rows, _, hr, _, _⟩ := again_rows.mp h
    obtain ⟨ls, h1, h2, -⟩ := lines_of_rows (pre := []) hr
    have h2 : rows = ls.map (·.says) := h2
    refine ⟨⟨ls, g.last⟩, by unfold graphOf; rw [h1], ?_⟩
    unfold again redo at h
    rw [hr] at h
    dsimp only at h
    rwa [← h1, h2, zip_lines] at h
  · rintro ⟨D, rfl, h⟩
    unfold again
    rw [redo_graph h]
    exact h

end Rows

/-! ## One more unknown in front

A row `(s :: cs, k)` stands for the rows `(cs, k + s · t)`. -/

/-- The row at the number `t`. -/
def rowAt (t : Nat) (r : Row) : Row := (r.1.tail, r.2 + r.1.headD 0 * t)

/-- The row has a coefficient for `t`, and `q` divides it. -/
def Steps (q : Nat) (r : Row) : Prop := ∃ s cs k, r = (s :: cs, k) ∧ (q : Int) ∣ s

theorem Steps.of_dvd {p q : Nat} {r : Row} (h : p ∣ q) : Steps q r → Steps p r
  | ⟨s, cs, k, e, hs⟩ => ⟨s, cs, k, e, Int.dvd_trans (h.elim fun m e => ⟨m, by rw [e, Int.natCast_mul]⟩) hs⟩

theorem ceil_step {d : Nat} (hd : 0 < d) {s : Int} (h : (d : Int) ∣ s) (k : Int) (t : Nat) :
    ceil (k + s * t) d = ceil k d + s / d * t := by
  obtain ⟨m, rfl⟩ := h
  have hd : (d : Int) ≠ 0 := by omega
  unfold ceil Diff.ceilDiv
  rw [Int.mul_ediv_cancel_left _ hd, show -(k + d * m * t) = -k + d * (-(m * t)) by rw [Int.mul_neg, Int.mul_assoc]; omega,
    Int.add_mul_ediv_left _ _ hd]
  omega

theorem firstLeft_iff {d : Nat} : ∀ {cs : List Int} {i : Nat}, firstLeft d cs i = none ↔ ∀ c ∈ cs, c % (d : Int) = 0
  | [], _ => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | c :: cs, i => ⟨firstLeft_none, fun h => by
    unfold firstLeft
    rw [ite_eq_left (h c (.head _))]
    exact firstLeft_iff.mpr fun b hb => h b (.tail _ hb)⟩

/-- `f` gives the rows with `t` in front, and `g` those at one `t`. -/
def Under (t : Nat) (f g : Src → Except Why Row) : Prop := ∀ s r, f s = .ok r → g s = .ok (rowAt t r) ∧ Steps 1 r

/-- The other way: what `g` has, `f` has too, and `q` divides the coefficient of `t`. -/
def Over (q t : Nat) (f g : Src → Except Why Row) : Prop := ∀ s r, g s = .ok r → ∃ r', f s = .ok r' ∧ rowAt t r' = r ∧ Steps q r'

section Front

variable {n t q : Nat} {f g : Src → Except Why Row}

theorem plus_at {m : Int} {r r' : Row} (h : Steps q r) (h' : Steps q r') :
    rowAt t (plus m r r') = plus m (rowAt t r) (rowAt t r') ∧ Steps q (plus m r r') := by
  obtain ⟨s, cs, k, rfl, hs⟩ := h
  obtain ⟨s', cs', k', rfl, hs'⟩ := h'
  constructor
  · unfold rowAt plus lin2
    refine Prod.ext rfl ?_
    show m * k + k' + (m * s + 1 * s') * t = m * (k + s * t) + (k' + s' * t)
    rw [Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega
  · exact ⟨m * s + 1 * s', _, _, rfl, Int.dvd_add (Int.dvd_mul_of_dvd_right hs) (by rwa [Int.one_mul])⟩

theorem divide_at {d : Nat} {r : Row} (hd : 0 < d) (h : Steps (d * q) r) :
    rowAt t (divide d r) = divide d (rowAt t r) ∧ Steps q (divide d r) := by
  obtain ⟨s, cs, k, rfl, hs⟩ := h
  have hds : (d : Int) ∣ s := Int.dvd_trans ⟨(q : Int), by rw [Int.natCast_mul]⟩ hs
  refine ⟨Prod.ext rfl (ceil_step hd hds k t).symm, s / d, _, _, rfl, ?_⟩
  obtain ⟨m, rfl⟩ := hs
  rw [Int.natCast_mul, Int.mul_assoc, Int.mul_ediv_cancel_left _ (by omega)]
  exact Int.dvd_mul_right _ _

theorem zero_at : rowAt t (List.replicate (n + 1) 0, 0) = (List.replicate n 0, 0) ∧ Steps q (List.replicate (n + 1) 0, 0) :=
  ⟨Prod.ext rfl (by show (0 : Int) + 0 * t = 0; omega), 0, _, _, rfl, Int.dvd_zero _⟩

theorem total_under (h : Under t f g) : ∀ {ps : List (Int × Src)} {r : Row}, total (n + 1) f ps = .ok r →
    total n g ps = .ok (rowAt t r) ∧ Steps 1 r
  | [], r, e => by cases e; exact ⟨congrArg _ (zero_at (n := n) (t := t) (q := 1)).1.symm, (zero_at (t := t)).2⟩
  | (m, s) :: ps, r, e => by
    dsimp only [total] at e ⊢
    split at e
    · cases e
    · rename_i hm
      split at e
      · rename_i a b ha hb
        cases e
        obtain ⟨h1, h2⟩ := h _ _ ha
        obtain ⟨h3, h4⟩ := total_under h hb
        rw [ite_eq_right hm, h1, h3]
        exact ⟨congrArg _ (plus_at (t := t) h2 h4).1.symm, (plus_at (t := t) h2 h4).2⟩
      · cases e
      · cases e

theorem total_over (h : Over q t f g) : ∀ {ps : List (Int × Src)} {r : Row}, total n g ps = .ok r →
    ∃ r', total (n + 1) f ps = .ok r' ∧ rowAt t r' = r ∧ Steps q r'
  | [], r, e => by cases e; exact ⟨_, rfl, zero_at⟩
  | (m, s) :: ps, r, e => by
    dsimp only [total] at e ⊢
    split at e
    · cases e
    · rename_i hm
      split at e
      · rename_i a b ha hb
        cases e
        obtain ⟨a', h1, rfl, h2⟩ := h _ _ ha
        obtain ⟨b', h3, rfl, h4⟩ := total_over h hb
        rw [ite_eq_right hm, h1, h3]
        exact ⟨_, rfl, plus_at h2 h4⟩
      · cases e
      · cases e

/-- **A rule that works for the rows with `t` in front works at each `t`**, and gives the same. -/
theorem derive_under (h : Under t f g) : ∀ {R : Rule} {r : Row}, derive (n + 1) f R = .ok r →
    derive n g R = .ok (rowAt t r) ∧ Steps 1 r
  | .sum _, _, e => total_under h e
  | .div d s, r, e => by
    dsimp only [derive] at e ⊢
    split at e
    · cases e
    · rename_i hd
      split at e
      · cases e
      · rename_i a ha
        split at e
        · cases e
        · rename_i hl
          cases e
          obtain ⟨h1, s', cs, k, rfl, -⟩ := h _ _ ha
          have hl := firstLeft_iff.mp hl
          have hs : Steps (d * 1) (s' :: cs, k) := ⟨s', cs, k, rfl, by rw [Nat.mul_one]; exact Int.dvd_of_emod_eq_zero (hl _ (.head _))⟩
          have hr : firstLeft d (rowAt t (s' :: cs, k)).1 0 = none := firstLeft_iff.mpr fun c hc => hl c (.tail _ hc)
          have := divide_at (t := t) (Nat.pos_of_ne_zero hd) hs
          rw [ite_eq_right hd, h1]
          dsimp only
          rw [hr]
          exact ⟨congrArg _ this.1.symm, this.2⟩

/-- What a rule divides by. -/
def divisor : Rule → Nat
  | .sum _ => 1
  | .div d _ => d

/-- **A rule that works at one `t` works for the rows with `t` in front**, if its divisor divides the coefficients of `t`. -/
theorem derive_over : ∀ {R : Rule} {r : Row}, Over (divisor R * q) t f g → derive n g R = .ok r →
    ∃ r', derive (n + 1) f R = .ok r' ∧ rowAt t r' = r ∧ Steps q r'
  | .sum _, _, h, e => by
    unfold divisor at h
    rw [Nat.one_mul] at h
    exact total_over h e
  | .div d s, r, h, e => by
    dsimp only [derive] at e ⊢
    split at e
    · cases e
    · rename_i hd
      split at e
      · cases e
      · rename_i a ha
        split at e
        · cases e
        · rename_i hl
          cases e
          obtain ⟨a', h1, rfl, h2⟩ := h _ _ ha
          have hdiv := divide_at (t := t) (Nat.pos_of_ne_zero hd) h2
          obtain ⟨s', cs, k, rfl, hs⟩ := h2
          have hr : firstLeft d (s' :: cs) 0 = none := firstLeft_iff.mpr fun c hc => by
            cases hc with
            | head => exact Int.emod_eq_zero_of_dvd (Int.dvd_trans ⟨(q : Int), by unfold divisor; rw [Int.natCast_mul]⟩ hs)
            | tail _ hc => exact firstLeft_iff.mp hl c hc
          rw [ite_eq_right hd, h1]
          dsimp only
          rw [hr]
          exact ⟨_, rfl, hdiv⟩

theorem look_under {done : List Row} (h : Under t f g) (hd : ∀ r ∈ done, Steps 1 r) :
    Under t (look f done) (look g (done.map (rowAt t))) := by
  intro s r e
  cases s with
  | row i => exact h _ _ e
  | unknown i => exact h _ _ e
  | line i =>
    dsimp only [look] at e ⊢
    rw [List.getElem?_map]
    split at e
    · rename_i a ha
      cases e
      rw [ha]
      exact ⟨rfl, hd _ (List.mem_of_getElem? ha)⟩
    · cases e

theorem look_over {done : List Row} (h : Over q t f g) (hd : ∀ r ∈ done, Steps q r) :
    Over q t (look f done) (look g (done.map (rowAt t))) := by
  intro s r e
  cases s with
  | row i => exact h _ _ e
  | unknown i => exact h _ _ e
  | line i =>
    dsimp only [look] at e ⊢
    rw [List.getElem?_map] at e
    cases ha : done[i]? with
    | none => rw [ha] at e; cases e
    | some a =>
      rw [ha] at e
      cases e
      exact ⟨a, rfl, rfl, hd _ (List.mem_of_getElem? ha)⟩

theorem mem_snoc {p : Row → Prop} {done : List Row} {r : Row} (hd : ∀ a ∈ done, p a) (hr : p r) : ∀ a ∈ done ++ [r], p a := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hd a ha
  · cases List.mem_singleton.mp ha; exact hr

theorem rows_under (h : Under t f g) : ∀ {Rs : List Rule} {done rows : List Row}, (∀ r ∈ done, Steps 1 r) →
    rowsFrom (n + 1) f Rs done = .ok rows → rowsFrom n g Rs (done.map (rowAt t)) = .ok (rows.map (rowAt t)) ∧ ∀ r ∈ rows, Steps 1 r
  | [], _, _, hd, e => by cases e; exact ⟨rfl, hd⟩
  | R :: Rs, done, rows, hd, e => by
    unfold rowsFrom at e ⊢
    split at e
    · cases e
    · rename_i r hr
      obtain ⟨h1, h2⟩ := derive_under (look_under h hd) hr
      rw [h1]
      have := rows_under h (mem_snoc hd h2) e
      rwa [List.map_append] at this

/-- The product of the divisors. -/
def product : List Rule → Nat
  | [] => 1
  | R :: Rs => divisor R * product Rs

theorem rows_over : ∀ {Rs : List Rule} {done rows : List Row}, Over (product Rs) t f g → (∀ r ∈ done, Steps (product Rs) r) →
    rowsFrom n g Rs (done.map (rowAt t)) = .ok rows →
    ∃ rows', rowsFrom (n + 1) f Rs done = .ok rows' ∧ rows'.map (rowAt t) = rows ∧ ∀ r ∈ rows', Steps 1 r
  | [], _, _, _, hd, e => by cases e; exact ⟨_, rfl, rfl, hd⟩
  | R :: Rs, done, rows, h, hd, e => by
    have hp : product Rs ∣ product (R :: Rs) := Nat.dvd_mul_left ..
    unfold rowsFrom at e ⊢
    split at e
    · cases e
    · rename_i r hr
      obtain ⟨r', h1, rfl, h2⟩ := derive_over (look_over h hd) hr
      rw [h1]
      refine rows_over (done := done ++ [r']) (fun s a ha => ?_) (mem_snoc (fun a ha => (hd a ha).of_dvd hp) h2)
        (by rw [List.map_append]; exact e)
      obtain ⟨a', h3, h4, h5⟩ := h s a ha
      exact ⟨a', h3, h4, h5.of_dvd hp⟩

end Front

/-! ## Rows that differ only in their constants -/

/-- A relation of constants that both rules keep. -/
structure Kept (C : Int → Int → Prop) : Prop where
  zero : C 0 0
  plus : ∀ {m a b a' b' : Int}, 0 ≤ m → C a a' → C b b' → C (m * a + b) (m * a' + b')
  ceil : ∀ {d : Nat} {a a' : Int}, 0 < d → C a a' → C (ceil a d) (ceil a' d)

theorem kept_any : Kept fun _ _ => True := ⟨trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩

theorem kept_le : Kept (· ≤ ·) where
  zero := Int.le_refl _
  plus hm h h' := Int.add_le_add (Int.mul_le_mul_of_nonneg_left h hm) h'
  ceil hd h := Int.neg_le_neg (Int.ediv_le_ediv (Int.natCast_pos.mpr hd) (Int.neg_le_neg h))

def Rule.all (p : Src → Bool) : Rule → Bool
  | .sum ps => ps.all fun x => p x.2
  | .div _ s => p s

/-- Every source that the rules name satisfies `p`. -/
def Graph.all (p : Src → Bool) (g : Graph) : Bool := (g.rules.all (Rule.all p)) && p g.last

/-- The same coefficients, and constants in the relation. -/
def Like (C : Int → Int → Prop) (r r' : Row) : Prop := r'.1 = r.1 ∧ C r.2 r'.2

def Follows (C : Int → Int → Prop) (p : Src → Bool) (f g : Src → Except Why Row) : Prop :=
  ∀ s r, p s = true → f s = .ok r → ∃ r', g s = .ok r' ∧ Like C r r'

section Constants

variable {C : Int → Int → Prop} {p : Src → Bool} {n : Nat} {f g : Src → Except Why Row}

theorem total_like (hC : Kept C) (h : Follows C p f g) : ∀ {ps : List (Int × Src)} {r : Row}, (ps.all fun x => p x.2) = true →
    total n f ps = .ok r → ∃ r', total n g ps = .ok r' ∧ Like C r r'
  | [], r, _, e => by cases e; exact ⟨_, rfl, rfl, hC.zero⟩
  | (m, s) :: ps, r, hp, e => by
    have hp := Bool.and_eq_true_iff.mp hp
    dsimp only [total] at e ⊢
    split at e
    · cases e
    · rename_i hm
      split at e
      · rename_i a b ha hb
        cases e
        obtain ⟨a', h1, h2, h3⟩ := h _ _ hp.1 ha
        obtain ⟨b', h4, h5, h6⟩ := total_like hC h hp.2 hb
        rw [ite_eq_right hm, h1, h4]
        exact ⟨_, rfl, by unfold plus; rw [h2, h5], hC.plus (Int.not_lt.mp hm) h3 h6⟩
      · cases e
      · cases e

theorem derive_like (hC : Kept C) (h : Follows C p f g) : ∀ {R : Rule} {r : Row}, Rule.all p R = true →
    derive n f R = .ok r → ∃ r', derive n g R = .ok r' ∧ Like C r r'
  | .sum _, _, hp, e => total_like hC h hp e
  | .div d s, r, hp, e => by
    dsimp only [derive] at e ⊢
    split at e
    · cases e
    · rename_i hd
      split at e
      · cases e
      · rename_i a ha
        split at e
        · cases e
        · rename_i hl
          cases e
          obtain ⟨a', h1, h2, h3⟩ := h _ _ hp ha
          rw [ite_eq_right hd, h1]
          dsimp only
          rw [h2, hl]
          exact ⟨_, rfl, by unfold divide; rw [h2], hC.ceil (Nat.pos_of_ne_zero hd) h3⟩

theorem rows_like (hC : Kept C) (h : Follows C p f g) (hl : ∀ i, p (.line i) = true) :
    ∀ {Rs : List Rule} {done done' rows : List Row}, Rs.all (Rule.all p) = true → Follows C p (look f done) (look g done') →
    done'.length = done.length → rowsFrom n f Rs done = .ok rows →
    ∃ rows', rowsFrom n g Rs done' = .ok rows' ∧ Follows C p (look f rows) (look g rows')
  | [], _, _, _, _, hd, _, e => by cases e; exact ⟨_, rfl, hd⟩
  | R :: Rs, done, done', rows, hp, hd, hn, e => by
    have hp := Bool.and_eq_true_iff.mp hp
    unfold rowsFrom at e ⊢
    split at e
    · cases e
    · rename_i r hr
      obtain ⟨r', h1, h2⟩ := derive_like hC hd hp.1 hr
      rw [h1]
      refine rows_like hC h hl hp.2 (fun s a hs ha => ?_) (by rw [List.length_append, List.length_append, hn]; rfl) e
      cases s with
      | row i => exact h _ _ hs ha
      | unknown i => exact h _ _ hs ha
      | line i =>
        dsimp only [look] at ha ⊢
        rcases Nat.lt_trichotomy i done.length with hi | hi | hi
        · rw [List.getElem?_append_left hi] at ha
          rw [List.getElem?_append_left (hn ▸ hi)]
          exact hd (.line i) a hs ha
        · subst hi
          rw [List.getElem?_concat_length] at ha
          rw [← hn, List.getElem?_concat_length]
          cases ha
          exact ⟨_, rfl, h2⟩
        · rw [List.getElem?_eq_none (by rw [List.length_append]; exact hi)] at ha
          cases ha

/-- The rules go through for `g` where they do for `f`, up to the constants. -/
theorem last_like (hC : Kept C) (h : Follows C p f g) (hl : ∀ i, p (.line i) = true) {G : Graph} (hp : G.all p = true)
    {rows : List Row} {r : Row} (hr : rowsFrom n f G.rules [] = .ok rows) (ha : look f rows G.last = .ok r) :
    ∃ rows' r', rowsFrom n g G.rules [] = .ok rows' ∧ look g rows' G.last = .ok r' ∧ Like C r r' := by
  have hp := Bool.and_eq_true_iff.mp hp
  obtain ⟨rows', h1, h2⟩ := rows_like (done := []) (done' := []) hC h hl hp.1 (fun s a hs ha => by
    cases s with
    | row i => exact h _ _ hs ha
    | unknown i => exact h _ _ hs ha
    | line i => cases ha) rfl hr
  obtain ⟨r', h3, h4⟩ := h2 _ _ hp.2 ha
  exact ⟨rows', r', h1, h3, h4⟩

end Constants

/-- Rows of a system with the same coefficients. -/
theorem given_like {C : Int → Int → Prop} {p : Src → Bool} {n : Nat} {gs gs' : List Con} (hC : ∀ k, C k k)
    (h : ∀ i c, p (.row i) = true → gs[i]? = some c → ∃ c', gs'[i]? = some c' ∧ c'.cs = c.cs ∧ C c.k c'.k) :
    Follows C p (given n gs) (given n gs') := by
  intro s r hs e
  cases s with
  | line i => cases e
  | unknown j => exact ⟨r, e, rfl, hC _⟩
  | row i =>
    dsimp only [given, find] at e ⊢
    split at e
    · rename_i c hc
      split at e
      · rename_i hl
        cases e
        obtain ⟨c', h1, h2, h3⟩ := h i c hs hc
        rw [h1]
        dsimp only
        rw [ite_eq_left (h2 ▸ hl)]
        exact ⟨_, rfl, h2, h3⟩
      · cases e
    · cases e

/-! ## The rows of the values `r + P · t` -/

/-- **The result's equation as a value uses it**, where it is a difference. It doesn't depend on the value. -/
def equation? {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) : Option (List Int × Int) :=
  match equation (numIx ρ) 0 e with
  | some (cs, k) => if (Diff.edge? ⟨0, cs, 0⟩).isSome then some (cs, k) else none
  | none => none

/-- The two rows of an equation, for a value. -/
def valueRows (v : Int) : Option (List Int × Int) → List Con
  | some (cs, k) => [⟨0, cs, k - v⟩, ⟨0, cs.map (-·), v - k⟩]
  | none => []

theorem valueCons_eq {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (v : Nat) :
    valueCons ρ e (.ofNat v) = valueRows v (equation? ρ e) := by
  unfold valueCons equation? valueRows
  rw [PairSound.num?_ofNat]
  cases equation (numIx ρ) 0 e with
  | none => rfl
  | some p =>
    obtain ⟨cs, k⟩ := p
    have : ∀ k', (Diff.edge? ⟨0, cs, k'⟩).isSome = (Diff.ends 1 cs).isSome := fun _ => Option.isSome_map
    dsimp only
    rw [this, this]
    split <;> rfl

/-- The rows with `t` in front: the guards don't depend on the value, and the equation is `… = r + P · t`. -/
def classRows (gs : List Con) (eq : Option (List Int × Int)) (P r : Nat) : List Con :=
  gs.map (fun c => ⟨c.guard, 0 :: c.cs, c.k⟩) ++ match eq with
    | some (cs, k) => [⟨0, -P :: cs, k - r⟩, ⟨0, P :: cs.map (-·), r - k⟩]
    | none => []

/-- As `given`, with `t` in front. `0 ≤ t` isn't among the sources. -/
def givenAll (n : Nat) (gs : List Con) : Src → Except Why Row
  | .unknown j => if j < n then .ok (0 :: unit n j (-1), 0) else .error (.noUnknown j)
  | s => given (n + 1) gs s

def conAt (t : Nat) (c : Con) : Con := ⟨c.guard, c.cs.tail, c.k + c.cs.headD 0 * t⟩

theorem classRows_at {gs : List Con} {eq : Option (List Int × Int)} {P r t : Nat} :
    (classRows gs eq P r).map (conAt t) = gs ++ valueRows (r + P * t : Nat) eq := by
  unfold classRows
  rw [List.map_append]
  congr 1
  · rw [List.map_map]
    refine (List.map_congr_left fun c _ => ?_).trans (List.map_id gs)
    show Con.mk c.guard c.cs (c.k + 0 * t) = c
    rw [Int.zero_mul, Int.add_zero]
  · cases eq with
    | none => rfl
    | some p =>
      obtain ⟨cs, k⟩ := p
      show [Con.mk 0 cs (k - r + -P * t), Con.mk 0 (cs.map (-·)) (r - k + P * t)] = [_, _]
      rw [Int.neg_mul, Int.natCast_add, Int.natCast_mul, show k - r + -(P * t : Int) = k - (r + P * t) by omega,
        show (r : Int) - k + P * t = r + P * t - k by omega]

theorem classRows_steps {gs : List Con} {eq : Option (List Int × Int)} {P r : Nat} :
    ∀ c ∈ classRows gs eq P r, Steps P (c.cs, c.k) := by
  intro c hc
  unfold classRows at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    exact ⟨0, _, _, rfl, Int.dvd_zero _⟩
  · cases eq with
    | none => cases hc
    | some p =>
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨-P, _, _, rfl, Int.dvd_neg.mpr (Int.dvd_refl _)⟩
      · cases List.mem_singleton.mp hc
        exact ⟨P, _, _, rfl, Int.dvd_refl _⟩

section Class

variable {n P r t : Nat} {gs : List Con} {eq : Option (List Int × Int)}

theorem given_under : Under t (givenAll n (classRows gs eq P r)) (given n (gs ++ valueRows (r + P * t : Nat) eq)) := by
  intro s a h
  rw [← classRows_at]
  cases s with
  | line i => cases h
  | unknown j =>
    dsimp only [givenAll, given, find] at h ⊢
    split at h
    · rename_i hj
      cases h
      rw [ite_eq_left hj]
      exact ⟨congrArg _ (Prod.ext rfl (by show (0 : Int) = 0 + 0 * t; omega)), 0, _, _, rfl, Int.dvd_zero _⟩
    · cases h
  | row i =>
    dsimp only [givenAll, given, find] at h ⊢
    rw [List.getElem?_map]
    split at h
    · rename_i c hc
      split at h
      · rename_i hl
        cases h
        have hs := classRows_steps c (List.mem_of_getElem? hc)
        rw [hc]
        have : (conAt t c).cs.length = n := by
          show c.cs.tail.length = n
          rw [List.length_tail, hl]; rfl
        dsimp only [Option.map]
        rw [ite_eq_left this]
        exact ⟨rfl, hs.of_dvd (Nat.one_dvd _)⟩
      · cases h
    · cases h

theorem given_over : Over P t (givenAll n (classRows gs eq P r)) (given n (gs ++ valueRows (r + P * t : Nat) eq)) := by
  intro s a h
  rw [← classRows_at] at h
  cases s with
  | line i => cases h
  | unknown j =>
    dsimp only [givenAll, given, find] at h ⊢
    split at h
    · rename_i hj
      cases h
      rw [ite_eq_left hj]
      exact ⟨_, rfl, Prod.ext rfl (by show (0 : Int) + 0 * t = 0; omega), 0, _, _, rfl, Int.dvd_zero _⟩
    · cases h
  | row i =>
    dsimp only [givenAll, given, find] at h ⊢
    rw [List.getElem?_map] at h
    cases hc : (classRows gs eq P r)[i]? with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      dsimp only [Option.map] at h
      split at h
      · rename_i hl
        cases h
        have hs := classRows_steps c (List.mem_of_getElem? hc)
        have : c.cs.length = n + 1 := by
          obtain ⟨s, cs, k, e, -⟩ := hs
          have e : c.cs = s :: cs := congrArg Prod.fst e
          have hl : c.cs.tail.length = n := hl
          rw [e] at hl ⊢
          exact congrArg (· + 1) hl
        dsimp only
        rw [ite_eq_left this]
        exact ⟨_, rfl, rfl, hs⟩
      · cases h

/-! ## The last row, for all values of one remainder -/

/-- The last row with `t` in front. -/
def lastRow (n : Nat) (gs : List Con) (eq : Option (List Int × Int)) (g : Graph) (P r : Nat) : Except Refused Row :=
  match rowsFrom (n + 1) (givenAll n (classRows gs eq P r)) g.rules [] with
  | .error w => .error w
  | .ok rows => match look (givenAll n (classRows gs eq P r)) rows g.last with
    | .error w => .error (.last w)
    | .ok a => .ok a

theorem ends_iff {a : Row} : ends a = none ↔ nonneg a.1 = true ∧ 0 < a.2 := by
  have hn : firstNeg a.1 0 = none ↔ nonneg a.1 = true :=
    firstNeg_none.trans ⟨fun h => List.all_eq_true.mpr fun c hc => decide_eq_true (h c hc),
      fun h c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)⟩
  unfold ends
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hf
      split at h
      · rename_i hk; exact ⟨hn.mp hf, hk⟩
      · cases h
  · rintro ⟨h, hk⟩
    rw [hn.mpr h]
    exact ite_eq_left hk

/-- **The rules can be used at `r + P · t` exactly where the last row can't hold there.** -/
theorem lastRow_iff {g : Graph} {a : Row} (h : lastRow n gs eq g P r = .ok a) (t : Nat) :
    again n (gs ++ valueRows (r + P * t : Nat) eq) g = none ↔ nonneg a.1.tail = true ∧ 0 < a.2 + a.1.headD 0 * t := by
  unfold lastRow at h
  split at h
  · cases h
  · rename_i rows hr
    split at h
    · cases h
    · rename_i b hb
      cases h
      obtain ⟨h1, h2⟩ := rows_under given_under (t := t) (done := []) (fun _ h => absurd h List.not_mem_nil) hr
      have h3 := (look_under (given_under (t := t)) h2 _ _ hb).1
      rw [again_rows]
      constructor
      · rintro ⟨rows', a', hr', ha', he⟩
        cases (show Except.ok _ = Except.ok _ from h1.symm.trans hr')
        cases h3.symm.trans ha'
        exact ends_iff.mp he
      · intro he
        exact ⟨_, _, h1, h3, ends_iff.mpr he⟩

/-- **A period that is a multiple of all divisors together is large enough**, if the rules can be used at one value. -/
theorem lastRow_enough {g : Graph} (hP : product g.rules ∣ P) (h : again n (gs ++ valueRows (r + P * t : Nat) eq) g = none) :
    ∃ a, lastRow n gs eq g P r = .ok a := by
  obtain ⟨rows, a, hr, ha, -⟩ := again_rows.mp h
  obtain ⟨rows', h1, rfl, h2⟩ := rows_over (fun s b hb => by
    obtain ⟨b', h3, h4, h5⟩ := given_over s b hb
    exact ⟨b', h3, h4, h5.of_dvd hP⟩) (done := []) (fun _ h => absurd h List.not_mem_nil) hr
  obtain ⟨a', h3, -, -⟩ := look_over (q := 1) (fun s b hb => by
    obtain ⟨b', h3, h4, h5⟩ := given_over s b hb
    exact ⟨b', h3, h4, h5.of_dvd (Nat.one_dvd _)⟩) h2 _ _ ha
  exact ⟨a', by unfold lastRow; rw [h1]; dsimp only; rw [h3]⟩

theorem all_true {g : Graph} : g.all (fun _ => true) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun R _ => ?_, rfl⟩
  cases R with
  | sum ps => exact List.all_eq_true.mpr fun _ _ => rfl
  | div d s => rfl

/-- **Whether the rules fit doesn't depend on the remainder**, and neither do the coefficients of the last row: only its constant does. So the
values go on upwards for every remainder, or downwards for every one, or neither. -/
theorem lastRow_remainder {g : Graph} {a : Row} (h : lastRow n gs eq g P r = .ok a) (r' : Nat) :
    ∃ a', lastRow n gs eq g P r' = .ok a' ∧ a'.1 = a.1 := by
  unfold lastRow at h
  split at h
  · cases h
  · rename_i rows hr
    split at h
    · cases h
    · rename_i b hb
      have hf : Follows (fun _ _ => True) (fun _ => true) (givenAll n (classRows gs eq P r)) (givenAll n (classRows gs eq P r')) := by
        intro s c hs e
        have hg := given_like (C := fun _ _ => True) (p := fun _ => true) (n := n + 1) (gs := classRows gs eq P r)
          (gs' := classRows gs eq P r') (fun _ => trivial) fun i c _ hc => by
            unfold classRows at hc ⊢
            cases eq with
            | none => exact ⟨c, hc, rfl, trivial⟩
            | some q =>
              rw [List.getElem?_append] at hc ⊢
              split at hc
              · rename_i hi; rw [ite_eq_left hi]; exact ⟨c, hc, rfl, trivial⟩
              · rename_i hi
                rw [ite_eq_right hi]
                revert hc
                generalize i - _ = j
                intro hc
                match j with
                | 0 => cases hc; exact ⟨_, rfl, rfl, trivial⟩
                | 1 => cases hc; exact ⟨_, rfl, rfl, trivial⟩
        cases s with
        | unknown j => exact ⟨c, e, rfl, trivial⟩
        | line i => cases e
        | row i => exact hg (.row i) _ hs e
      cases h
      obtain ⟨rows', c, h1, h2, h3, -⟩ := last_like kept_any hf (fun _ => rfl) all_true hr hb
      exact ⟨c, by unfold lastRow; rw [h1]; dsimp only; rw [h2], h3⟩

/-! ## Where the values have no hole -/

/-- **Within one remainder there is never a hole.** -/
theorem class_convex {g : Graph} (hP : product g.rules ∣ P) {a b : Nat} (hab : a ≤ t ∧ t ≤ b)
    (ha : again n (gs ++ valueRows (r + P * a : Nat) eq) g = none) (hb : again n (gs ++ valueRows (r + P * b : Nat) eq) g = none) :
    again n (gs ++ valueRows (r + P * t : Nat) eq) g = none := by
  obtain ⟨c, hc⟩ := lastRow_enough hP ha
  have ha := (lastRow_iff hc a).mp ha
  have hb := (lastRow_iff hc b).mp hb
  refine (lastRow_iff hc t).mpr ⟨ha.1, ?_⟩
  have h1 : (a : Int) ≤ t := Int.ofNat_le.mpr hab.1
  have h2 : (t : Int) ≤ b := Int.ofNat_le.mpr hab.2
  rcases Int.le_total 0 (c.1.headD 0) with hs | hs
  · have := Int.mul_le_mul_of_nonneg_left h1 hs; omega
  · have := Int.mul_le_mul_of_nonpos_left hs h2; omega

/-- **Without a division there is none at all**: from two values the ones between follow. -/
theorem sums_convex {g : Graph} (hg : product g.rules = 1) {a v b : Nat} (hab : a ≤ v ∧ v ≤ b)
    (ha : again n (gs ++ valueRows (a : Nat) eq) g = none) (hb : again n (gs ++ valueRows (b : Nat) eq) g = none) :
    again n (gs ++ valueRows (v : Nat) eq) g = none := by
  have := class_convex (r := 0) (P := 1) (gs := gs) (eq := eq) (n := n) (g := g) (hg ▸ Nat.dvd_refl 1) hab
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.one_mul, Nat.one_mul, Nat.one_mul] at this
  exact this ha hb

/-- Not the row at one place. -/
def notRow (m : Nat) (s : Src) : Bool := decide (s ≠ .row m)

theorem again_mono {v w : Nat} {g : Graph} {m : Nat} (hg : g.all (notRow m) = true)
    (hrow : ∀ i c, i ≠ m → (gs ++ valueRows (v : Nat) eq)[i]? = some c → ∃ c', (gs ++ valueRows (w : Nat) eq)[i]? = some c' ∧
      c'.cs = c.cs ∧ c.k ≤ c'.k)
    (h : again n (gs ++ valueRows (v : Nat) eq) g = none) : again n (gs ++ valueRows (w : Nat) eq) g = none := by
  obtain ⟨rows, a, hr, ha, he⟩ := again_rows.mp h
  obtain ⟨rows', a', h1, h2, h3, h4⟩ := last_like (C := (· ≤ ·)) kept_le (given_like (fun k => Int.le_refl k) fun i c hi hc =>
    hrow i c (fun e => (show Src.row i ≠ .row m from of_decide_eq_true hi) (congrArg Src.row e)) hc)
    (fun i => decide_eq_true (fun h => nomatch h)) hg hr ha
  refine again_rows.mpr ⟨rows', a', h1, h2, ends_iff.mpr ?_⟩
  have he := ends_iff.mp he
  exact ⟨h3 ▸ he.1, Int.lt_of_lt_of_le he.2 h4⟩

/-- **Rules that don't name "at most the value" stay good for larger values**, with divisions too. -/
theorem up_closed {v w : Nat} (hvw : v ≤ w) {g : Graph} (hg : g.all (notRow gs.length) = true)
    (h : again n (gs ++ valueRows (v : Nat) eq) g = none) : again n (gs ++ valueRows (w : Nat) eq) g = none := by
  refine again_mono hg (fun i c hi hc => ?_) h
  cases eq with
  | none => exact ⟨c, hc, rfl, Int.le_refl _⟩
  | some q =>
    rw [List.getElem?_append] at hc ⊢
    split at hc
    · rename_i hl; rw [ite_eq_left hl]; exact ⟨c, hc, rfl, Int.le_refl _⟩
    · rename_i hl
      rw [ite_eq_right hl]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hl)
      rw [Nat.add_sub_cancel_left] at hc ⊢
      match j with
      | 0 => exact absurd rfl hi
      | 1 => cases hc; exact ⟨_, rfl, rfl, by dsimp only; omega⟩

/-- **Those that don't name "at least the value" stay good for smaller ones.** -/
theorem down_closed {v w : Nat} (hvw : w ≤ v) {g : Graph} (hg : g.all (notRow (gs.length + 1)) = true)
    (h : again n (gs ++ valueRows (v : Nat) eq) g = none) : again n (gs ++ valueRows (w : Nat) eq) g = none := by
  refine again_mono hg (fun i c hi hc => ?_) h
  cases eq with
  | none => exact ⟨c, hc, rfl, Int.le_refl _⟩
  | some q =>
    rw [List.getElem?_append] at hc ⊢
    split at hc
    · rename_i hl; rw [ite_eq_left hl]; exact ⟨c, hc, rfl, Int.le_refl _⟩
    · rename_i hl
      rw [ite_eq_right hl]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hl)
      rw [Nat.add_sub_cancel_left] at hc ⊢
      match j with
      | 0 => cases hc; exact ⟨_, rfl, rfl, by dsimp only; omega⟩
      | 1 => exact absurd rfl hi

end Class

/-! ## The values as a set -/

/-- The numbers `t` for one remainder. -/
inductive Span where
  | none
  | all
  | from_ (least : Nat)
  | upTo (most : Nat)
  deriving DecidableEq, Repr

def Span.has : Span → Nat → Bool
  | .none, _ => false
  | .all, _ => true
  | .from_ a, t => decide (a ≤ t)
  | .upTo b, t => decide (t ≤ b)

/-- Where `0 < k + s · t`. -/
def spanOf (s k : Int) : Span :=
  if s = 0 then if 0 < k then .all else .none
  else if 0 < s then if 0 < k then .all else .from_ (-k / s + 1).toNat
  else if 0 < k then .upTo ((k - 1) / -s).toNat else .none

theorem spanOf_has {s k : Int} {t : Nat} : (spanOf s k).has t = true ↔ 0 < k + s * t := by
  have ht : 0 ≤ (t : Int) := Int.natCast_nonneg t
  unfold spanOf
  split
  · rename_i h
    rw [h, Int.zero_mul, Int.add_zero]
    split <;> rename_i hk
    · exact ⟨fun _ => hk, fun _ => rfl⟩
    · exact ⟨fun h => (nomatch h), fun h => absurd h hk⟩
  · split
    · rename_i hs
      split
      · rename_i hk
        have := Int.mul_nonneg (Int.le_of_lt hs) ht
        exact ⟨fun _ => by omega, fun _ => rfl⟩
      · rename_i hk
        have h0 : 0 ≤ -k / s := Int.ediv_nonneg (by omega) (Int.le_of_lt hs)
        have h1 := Int.ediv_lt_iff_lt_mul (a := -k) (b := t) hs
        rw [Int.mul_comm] at h1
        refine decide_eq_true_iff.trans ⟨fun h => ?_, fun h => ?_⟩
        · have := h1.mp (by omega); omega
        · have := h1.mpr (by omega); omega
    · rename_i h0 h1
      have hs : 0 < -s := by omega
      have e : -s * t = -(s * t) := Int.neg_mul s t
      split
      · rename_i hk
        have h2 : 0 ≤ (k - 1) / -s := Int.ediv_nonneg (by omega) (Int.le_of_lt hs)
        have h3 := Int.le_ediv_iff_mul_le (a := t) (b := k - 1) hs
        rw [Int.mul_comm, e] at h3
        refine decide_eq_true_iff.trans ⟨fun h => ?_, fun h => ?_⟩
        · have := h3.mp (by omega); omega
        · have := h3.mpr (by omega); omega
      · rename_i hk
        have := Int.mul_nonneg (Int.le_of_lt hs) ht
        exact ⟨fun h => (nomatch h), fun h => by omega⟩

/-- The numbers `t` for which a last row can't hold. -/
def rowSpan (a : Row) : Span := if nonneg a.1.tail = true then spanOf (a.1.headD 0) a.2 else .none

theorem rowSpan_has {a : Row} {t : Nat} : (rowSpan a).has t = true ↔ nonneg a.1.tail = true ∧ 0 < a.2 + a.1.headD 0 * t := by
  unfold rowSpan
  split
  · rename_i h; exact spanOf_has.trans ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rename_i h; exact ⟨fun h => (nomatch h), fun h' => absurd h'.1 h⟩

/-- `f r`, `f (r + 1)`, …, `k` of them. -/
def spansFrom (f : Nat → Except Refused Row) : (r k : Nat) → Except Refused (List Span)
  | _, 0 => .ok []
  | r, k + 1 => match f r, spansFrom f (r + 1) k with
    | .ok a, .ok ss => .ok (rowSpan a :: ss)
    | .error w, _ | .ok _, .error w => .error w

theorem spansFrom_get {f : Nat → Except Refused Row} : ∀ {k r i : Nat} {ss : List Span}, spansFrom f r k = .ok ss → i < k →
    ∃ a, f (r + i) = .ok a ∧ ss[i]? = some (rowSpan a)
  | k + 1, r, i, ss, h, hi => by
    unfold spansFrom at h
    split at h
    · rename_i a ss' ha hss
      cases h
      cases i with
      | zero => exact ⟨a, ha, rfl⟩
      | succ i =>
        obtain ⟨b, hb, hs⟩ := spansFrom_get hss (Nat.lt_of_succ_lt_succ hi)
        exact ⟨b, by rwa [Nat.add_right_comm, Nat.add_assoc] at hb, hs⟩
    · cases h
    · cases h

theorem spansFrom_ok {f : Nat → Except Refused Row} : ∀ {k r : Nat}, (∀ i, i < k → ∃ a, f (r + i) = .ok a) → ∃ ss, spansFrom f r k = .ok ss
  | 0, _, _ => ⟨[], rfl⟩
  | k + 1, r, h => by
    obtain ⟨a, ha⟩ := h 0 (Nat.succ_pos k)
    obtain ⟨ss, hs⟩ := spansFrom_ok (f := f) (k := k) (r := r + 1) fun i hi => by
      rw [Nat.add_right_comm, Nat.add_assoc]; exact h (i + 1) (Nat.succ_lt_succ hi)
    exact ⟨rowSpan a :: ss, by unfold spansFrom; rw [show f r = .ok a from ha, hs]⟩

/-- **A set of values**: for each remainder by the period, the quotients. -/
structure Reach where
  period : Nat
  spans : List Span
  deriving DecidableEq, Repr

def Reach.has (R : Reach) (v : Nat) : Bool := match R.spans[v % R.period]? with
  | some s => s.has (v / R.period)
  | none => false

section Request

variable {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {g : Graph} {P : Nat} {R : Reach}

/-- The rules used again for a value. -/
def againAt (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (v : Nat) : Option Refused :=
  again (valueSystem ρ e (.ofNat v)).1 (valueSystem ρ e (.ofNat v)).2 g

/-- **The values for which the rules can be used again**, worked out with the period `P`, or a rule for which `P` isn't large enough. -/
def reach (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (P : Nat) : Except Refused Reach :=
  let s := system (numIx ρ) 0 e
  match spansFrom (lastRow s.1 s.2 (equation? ρ e) g P) 0 P with
  | .ok ss => .ok ⟨P, ss⟩
  | .error w => .error w

theorem againAt_eq (v : Nat) : againAt ρ e g v =
    again (system (numIx ρ) 0 e).1 ((system (numIx ρ) 0 e).2 ++ valueRows (v : Nat) (equation? ρ e)) g := by
  unfold againAt valueSystem
  dsimp only
  rw [valueCons_eq]

theorem againAt_iff {v : Nat} : againAt ρ e g v = none ↔ ∃ D, graphOf D = g ∧ checkValue ρ e (.ofNat v) D = none := again_iff

/-- **The set is exact**, at every value. -/
theorem reach_has (hP : 0 < P) (h : reach ρ e g P = .ok R) (v : Nat) : R.has v = true ↔ againAt ρ e g v = none := by
  unfold reach at h
  dsimp only at h
  split at h
  · rename_i ss hs
    cases h
    obtain ⟨a, ha, hi⟩ := spansFrom_get hs (Nat.mod_lt v hP)
    rw [Nat.zero_add] at ha
    have := lastRow_iff ha (v / P)
    rw [Nat.mod_add_div] at this
    rw [againAt_eq, this]
    unfold Reach.has
    dsimp only
    rw [hi]
    exact rowSpan_has
  · cases h

/-- **It says for which values some derivation with these rules is accepted.** -/
theorem reach_iff (hP : 0 < P) (h : reach ρ e g P = .ok R) (v : Nat) :
    R.has v = true ↔ ∃ D, graphOf D = g ∧ checkValue ρ e (.ofNat v) D = none := (reach_has hP h v).trans againAt_iff

/-- **Each value of the set is excluded.** The derivation for it is M23's, and M23's check accepts it. -/
theorem reach_excl (hP : 0 < P) (h : reach ρ e g P = .ok R) {v : Nat} (hv : R.has v = true) : ¬ Derives ρ e (.ofNat v) := by
  obtain ⟨D, -, hD⟩ := (reach_iff hP h v).mp hv
  exact value_excl hD (Total.ofNat v)

/-- **The check of a claimed set**: it is worked out again, with its own period. The rules and the set are the whole certificate. -/
def checkReach (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (R : Reach) : Bool :=
  decide (0 < R.period) && match reach ρ e g R.period with
    | .ok R' => decide (R' = R)
    | .error _ => false

theorem checkReach_ok (h : checkReach ρ e g R = true) : 0 < R.period ∧ reach ρ e g R.period = .ok R := by
  have h := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  have h := h.2
  split at h
  · rename_i R' hR; rw [hR, of_decide_eq_true h]
  · cases h

/-- **One check, and every value of the set is excluded.** -/
theorem checkReach_excl (h : checkReach ρ e g R = true) {v : Nat} (hv : R.has v = true) : ¬ Derives ρ e (.ofNat v) :=
  reach_excl (checkReach_ok h).1 (checkReach_ok h).2 hv

/-- **Every derivation that is accepted has such a set**: the product of its divisors is a period that is large enough. -/
theorem reach_enough {v : Nat} (h : againAt ρ e g v = none) (hP : product g.rules ∣ P) :
    ∃ R, reach ρ e g P = .ok R := by
  rw [againAt_eq, ← Nat.mod_add_div v P] at h
  obtain ⟨a, ha⟩ := lastRow_enough hP h
  obtain ⟨ss, hs⟩ := spansFrom_ok (f := lastRow (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 (equation? ρ e) g P) (k := P) (r := 0)
    fun i _ => (lastRow_remainder ha _).imp fun _ h => h.1
  exact ⟨⟨P, ss⟩, by unfold reach; dsimp only; rw [hs]⟩

theorem product_pos {n : Nat} {f : Src → Except Why Row} : ∀ {Rs : List Rule} {done rows : List Row},
    rowsFrom n f Rs done = .ok rows → 0 < product Rs
  | [], _, _, _ => Nat.one_pos
  | R :: Rs, done, rows, h => by
    unfold rowsFrom at h
    split at h
    · cases h
    · rename_i r hr
      refine Nat.mul_pos ?_ (product_pos h)
      cases R with
      | sum _ => exact Nat.one_pos
      | div d s =>
        dsimp only [derive] at hr
        split at hr
        · cases hr
        · rename_i hd; exact Nat.pos_of_ne_zero hd

/-- The set with the least period that is large enough, up to the product of the divisors. Whether one is, the remainder 0 tells. -/
def reachOf (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) : Option Reach :=
  let s := system (numIx ρ) 0 e
  let eq := equation? ρ e
  (List.range (product g.rules)).findSome? fun p => match lastRow s.1 s.2 eq g (p + 1) 0 with
    | .ok _ => (reach ρ e g (p + 1)).toOption
    | .error _ => none

theorem toOption_some {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

theorem reachOf_reach (h : reachOf ρ e g = some R) : ∃ P, 0 < P ∧ reach ρ e g P = .ok R := by
  unfold reachOf at h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  · exact ⟨p + 1, Nat.succ_pos p, toOption_some hp⟩
  · cases hp

/-- **Rules that can be used at one value have their set found**, and it is exact. -/
theorem reachOf_complete {v : Nat} (h : againAt ρ e g v = none) :
    ∃ R, reachOf ρ e g = some R ∧ ∀ w, R.has w = true ↔ againAt ρ e g w = none := by
  have h' := h
  rw [againAt_eq] at h'
  obtain ⟨rows, a, hr, -, -⟩ := again_rows.mp h'
  have hpos := product_pos hr
  have hs : (reachOf ρ e g).isSome = true := by
    obtain ⟨R, hR⟩ := reach_enough h (Nat.dvd_refl _)
    unfold reachOf
    refine List.findSome?_isSome_iff.mpr ⟨product g.rules - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hpos, hR]
    rw [← Nat.mod_add_div v (product g.rules)] at h'
    obtain ⟨b, hb⟩ := lastRow_enough (Nat.dvd_refl _) h'
    obtain ⟨c, hc, -⟩ := lastRow_remainder hb 0
    rw [hc]
    rfl
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨P, hP, h1⟩ := reachOf_reach hR
  exact ⟨R, hR, reach_has hP h1⟩

theorem ofNat_of_total : ∀ {v : Val .nat}, Total v → ∃ n, v = .ofNat n
  | _, .nzero => ⟨0, rfl⟩
  | _, .succ h => by obtain ⟨n, rfl⟩ := ofNat_of_total h; exact ⟨n + 1, rfl⟩

/-- **No result at all**, where the set has every value. The rules may name the equation here, which `guards_of_value` doesn't allow. -/
theorem reach_none (hP : 0 < P) (h : reach ρ e g P = .ok R) (ha : ∀ r, r < P → R.spans[r]? = some .all) :
    Cleap.Bridge.AbsRules.Excl ρ e := by
  intro v hv
  obtain ⟨n, rfl⟩ := ofNat_of_total hv
  refine reach_excl hP h ?_
  have hp : R.period = P := by
    unfold reach at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h
  unfold Reach.has
  rw [hp, ha _ (Nat.mod_lt n hP)]
  rfl

end Request

end Cleap.Bridge.M28Reuse
