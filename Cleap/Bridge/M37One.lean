import Cleap.Bridge.M28Reuse

/-!
# Cleap.Bridge.M37One: the values of one remainder, without the others (step M37, an experiment)

doc/TASK-LEAN-AFTER-588.md M37; doc/reports/REPORT-M37.md. Step M28 works out, for each remainder by a period `P`, for which values the rules of
one derivation can be used again. Here only one remainder `r` is worked out: the values `r + P · t`. **No rule and no table reads this module.**

* `Class`: a period and a remainder below it. So a period 0 or a remainder that is too large can't be written down.
* `one`: the numbers `t` for which the rules exclude `r + P · t`, or why the rules don't fit. `one_iff`: these are exactly the numbers for which
  M23's check accepts a derivation with these rules. `one_all`: they are all numbers exactly where the answer is `Span.all`.
* `one_error`: there are two reasons for an error. Either the period isn't large enough for these rules, which says nothing about any value, or
  the rules can be used at no value at all.
* `enough_iff`: the periods that are large enough are the multiples of one of them. `isLeast_iff`: a check that a period is that one.
  A period needn't be the least for `one`, and the least one here is about the rules. The values may repeat with a smaller one (`M37Tests`).
* `checkOne`, `Checked`, `Checked.ask`: a claim about one class, and its answer for a value: excluded with a proof, not in the class, or in the
  class and not excluded by these rules. None of these says that a value is a result.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M37One

open Cleap.Bridge.LeastPoint hiding Row look
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M28Reuse

/-! ## Rows that differ in the step of the constant only

A row `(s :: cs, k)` stands for the rows `(cs, k + s · t)`, as in step M28. -/

/-- The same coefficients of the unknowns, and the coefficient of `t` in the third row is `x` times the first and `y` times the second. The
constants may be any. -/
def Comb (x y : Int) (a b c : Row) : Prop :=
  ∃ s t u cs k l m, a = (s :: cs, k) ∧ b = (t :: cs, l) ∧ c = (u :: cs, m) ∧ u = x * s + y * t

/-- Where `f` and `g` both have a row, `h` has their combination. -/
def Combined (x y : Int) (f g h : Src → Except Why Row) : Prop :=
  ∀ s a b, f s = .ok a → g s = .ok b → ∃ c, h s = .ok c ∧ Comb x y a b c

section Combine

variable {x y : Int} {n : Nat} {f g h : Src → Except Why Row}

theorem plus_comb {m : Int} {a b c a' b' c' : Row} (hc : Comb x y a b c) (hc' : Comb x y a' b' c') :
    Comb x y (plus m a a') (plus m b b') (plus m c c') := by
  obtain ⟨s, t, u, cs, k, l, j, rfl, rfl, rfl, rfl⟩ := hc
  obtain ⟨s', t', u', cs', k', l', j', rfl, rfl, rfl, rfl⟩ := hc'
  refine ⟨m * s + 1 * s', m * t + 1 * t', m * (x * s + y * t) + 1 * (x * s' + y * t'), lin2 m cs 1 cs', _, _, _, rfl, rfl, rfl, ?_⟩
  rw [Int.one_mul, Int.one_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_left_comm m x, Int.mul_left_comm m y]
  omega

theorem zero_comb : Comb x y (List.replicate (n + 1) 0, 0) (List.replicate (n + 1) 0, 0) (List.replicate (n + 1) 0, 0) :=
  ⟨0, 0, 0, _, _, _, _, rfl, rfl, rfl, by rw [Int.mul_zero, Int.mul_zero]; rfl⟩

theorem total_comb (H : Combined x y f g h) : ∀ {ps : List (Int × Src)} {a b : Row}, total (n + 1) f ps = .ok a → total (n + 1) g ps = .ok b →
    ∃ c, total (n + 1) h ps = .ok c ∧ Comb x y a b c
  | [], a, b, e, e' => by cases e; cases e'; exact ⟨_, rfl, zero_comb⟩
  | (m, s) :: ps, a, b, e, e' => by
    dsimp only [total] at e e' ⊢
    split at e
    · cases e
    · rename_i hm
      rw [ite_eq_right hm] at e' ⊢
      split at e
      · rename_i a1 a2 h1 h2
        cases e
        split at e'
        · rename_i b1 b2 h3 h4
          cases e'
          obtain ⟨c1, h5, h6⟩ := H _ _ _ h1 h3
          obtain ⟨c2, h7, h8⟩ := total_comb H h2 h4
          rw [h5, h7]
          exact ⟨_, rfl, plus_comb h6 h8⟩
        · cases e'
        · cases e'
      · cases e
      · cases e

theorem derive_comb (H : Combined x y f g h) : ∀ {R : Rule} {a b : Row}, derive (n + 1) f R = .ok a → derive (n + 1) g R = .ok b →
    ∃ c, derive (n + 1) h R = .ok c ∧ Comb x y a b c
  | .sum _, _, _, e, e' => total_comb H e e'
  | .div d s, a, b, e, e' => by
    dsimp only [derive] at e e' ⊢
    split at e
    · cases e
    · rename_i hd
      rw [ite_eq_right hd] at e' ⊢
      split at e
      · cases e
      · rename_i a1 h1
        split at e
        · cases e
        · rename_i hl
          cases e
          split at e'
          · cases e'
          · rename_i b1 h2
            split at e'
            · cases e'
            · rename_i hl'
              cases e'
              obtain ⟨c1, h3, s1, t1, u1, cs, k, l, m, rfl, rfl, rfl, rfl⟩ := H _ _ _ h1 h2
              have hl := firstLeft_iff.mp hl
              have hl' := firstLeft_iff.mp hl'
              obtain ⟨p, rfl⟩ := Int.dvd_of_emod_eq_zero (hl _ (.head _))
              obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero (hl' _ (.head _))
              have hd0 : (d : Int) ≠ 0 := by omega
              have hu : x * (d * p) + y * (d * q) = d * (x * p + y * q) := by
                rw [Int.mul_add, Int.mul_left_comm x, Int.mul_left_comm y]
              rw [h3]
              dsimp only
              rw [hu, firstLeft_iff.mpr fun c hc => by
                cases hc with
                | head => exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)
                | tail _ hc => exact hl c (.tail _ hc)]
              refine ⟨_, rfl, p, q, x * p + y * q, cs.map (· / (d : Int)), ceil k d, ceil l d, ceil m d, ?_, ?_, ?_, rfl⟩
              · exact Prod.ext (congrArg (· :: _) (Int.mul_ediv_cancel_left _ hd0)) rfl
              · exact Prod.ext (congrArg (· :: _) (Int.mul_ediv_cancel_left _ hd0)) rfl
              · exact Prod.ext (congrArg (· :: _) (Int.mul_ediv_cancel_left _ hd0)) rfl

/-- One line more. -/
theorem look_snoc {f : Src → Except Why Row} {done : List Row} {r : Row} (s : Src) :
    look f (done ++ [r]) s = if s = .line done.length then .ok r else look f done s := by
  cases s with
  | row i => exact (ite_eq_right fun h => nomatch h).symm
  | unknown i => exact (ite_eq_right fun h => nomatch h).symm
  | line i =>
    dsimp only [look]
    rcases Nat.lt_trichotomy i done.length with hi | hi | hi
    · rw [List.getElem?_append_left hi, ite_eq_right fun h => Nat.ne_of_lt hi (Src.line.inj h)]
    · subst hi
      rw [List.getElem?_concat_length]
      exact (ite_eq_left rfl).symm
    · rw [List.getElem?_eq_none (by rw [List.length_append]; exact hi), List.getElem?_eq_none (Nat.le_of_lt hi),
        ite_eq_right fun h => Nat.ne_of_gt hi (Src.line.inj h)]

theorem rows_comb : ∀ {Rs : List Rule} {A B C As Bs : List Row}, B.length = A.length → C.length = A.length →
    Combined x y (look f A) (look g B) (look h C) → rowsFrom (n + 1) f Rs A = .ok As → rowsFrom (n + 1) g Rs B = .ok Bs →
    ∃ Cs, rowsFrom (n + 1) h Rs C = .ok Cs ∧ Combined x y (look f As) (look g Bs) (look h Cs)
  | [], _, _, _, _, _, _, _, H, e, e' => by cases e; cases e'; exact ⟨_, rfl, H⟩
  | R :: Rs, A, B, C, As, Bs, hB, hC, H, e, e' => by
    unfold rowsFrom at e e' ⊢
    split at e
    · cases e
    · rename_i a ha
      split at e'
      · cases e'
      · rename_i b hb
        obtain ⟨c, hc, hr⟩ := derive_comb H ha hb
        rw [hc]
        refine rows_comb (A := A ++ [a]) (B := B ++ [b]) (C := C ++ [c]) (by rw [List.length_append, List.length_append, hB]; rfl)
          (by rw [List.length_append, List.length_append, hC]; rfl) (fun s a' b' h1 h2 => ?_) e e'
        rw [look_snoc] at h1 h2 ⊢
        rw [hB] at h2
        rw [hC]
        split at h1
        · rename_i hs
          rw [ite_eq_left hs] at h2 ⊢
          cases h1; cases h2
          exact ⟨c, rfl, hr⟩
        · rename_i hs
          rw [ite_eq_right hs] at h2 ⊢
          exact H _ _ _ h1 h2

end Combine

/-! ## Which periods are large enough -/

section Periods

variable {n P Q Z r r₁ r₂ : Nat} {gs : List Con} {eq : Option (List Int × Int)} {x y : Int} {g : Graph}

theorem classRows_comb (hZ : (Z : Int) = x * P + y * Q) {i : Nat} {c c' : Con} (h : (classRows gs eq P r₁)[i]? = some c)
    (h' : (classRows gs eq Q r₂)[i]? = some c') :
    ∃ d, (classRows gs eq Z r)[i]? = some d ∧ Comb x y (c.cs, c.k) (c'.cs, c'.k) (d.cs, d.k) := by
  unfold classRows at h h' ⊢
  rw [List.getElem?_append] at h h' ⊢
  split at h
  · rename_i hi
    rw [ite_eq_left hi] at h' ⊢
    rw [h] at h'
    cases h'
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    exact ⟨_, h, 0, 0, 0, b.cs, _, _, _, rfl, rfl, rfl, by rw [Int.mul_zero, Int.mul_zero]; rfl⟩
  · rename_i hi
    rw [ite_eq_right hi] at h' ⊢
    revert h h'
    generalize i - _ = j
    intro h h'
    cases eq with
    | none => cases h
    | some q =>
      match j with
      | 0 =>
        cases h; cases h'
        exact ⟨_, rfl, _, _, _, _, _, _, _, rfl, rfl, rfl, by rw [hZ, Int.mul_neg, Int.mul_neg]; omega⟩
      | 1 =>
        cases h; cases h'
        exact ⟨_, rfl, _, _, _, _, _, _, _, rfl, rfl, rfl, hZ⟩

theorem givenAll_comb (hZ : (Z : Int) = x * P + y * Q) :
    Combined x y (givenAll n (classRows gs eq P r₁)) (givenAll n (classRows gs eq Q r₂)) (givenAll n (classRows gs eq Z r)) := by
  intro s a b h h'
  cases s with
  | line i => cases h
  | unknown j =>
    dsimp only [givenAll] at h h' ⊢
    split at h
    · rename_i hj
      rw [ite_eq_left hj] at h' ⊢
      cases h; cases h'
      exact ⟨_, rfl, 0, 0, 0, _, _, _, _, rfl, rfl, rfl, by rw [Int.mul_zero, Int.mul_zero]; rfl⟩
    · cases h
  | row i =>
    dsimp only [givenAll, given, find] at h h' ⊢
    split at h
    · rename_i c hc
      split at h
      · rename_i hl
        cases h
        split at h'
        · rename_i c' hc'
          split at h'
          · cases h'
            obtain ⟨d, hd, hr⟩ := classRows_comb (r := r) hZ hc hc'
            have hdl : d.cs.length = n + 1 := by
              obtain ⟨s, t, u, cs, _, _, _, e1, -, e2, -⟩ := hr
              rw [show c.cs = s :: cs from congrArg Prod.fst e1] at hl
              rw [show d.cs = u :: cs from congrArg Prod.fst e2]
              exact hl
            rw [hd]
            dsimp only
            rw [ite_eq_left hdl]
            exact ⟨_, rfl, hr⟩
          · cases h'
        · cases h'
      · cases h
    · cases h

/-- **Periods that are large enough can be added and subtracted**, whatever the remainders are. -/
theorem lastRow_comb (hZ : (Z : Int) = x * P + y * Q) {a b : Row} (h : lastRow n gs eq g P r₁ = .ok a) (h' : lastRow n gs eq g Q r₂ = .ok b) :
    ∃ c, lastRow n gs eq g Z r = .ok c := by
  unfold lastRow at h h' ⊢
  split at h
  · cases h
  · rename_i As hA
    split at h
    · cases h
    · rename_i a' ha
      split at h'
      · cases h'
      · rename_i Bs hB
        split at h'
        · cases h'
        · rename_i b' hb
          obtain ⟨Cs, hC, H⟩ := rows_comb (h := givenAll n (classRows gs eq Z r)) (C := []) rfl rfl (fun s a b h1 h2 => by
            cases s with
            | line i => cases h1
            | row i => exact givenAll_comb (n := n) (gs := gs) (eq := eq) (r := r) (r₁ := r₁) (r₂ := r₂) hZ (.row i) a b h1 h2
            | unknown i => exact givenAll_comb (n := n) (gs := gs) (eq := eq) (r := r) (r₁ := r₁) (r₂ := r₂) hZ (.unknown i) a b h1 h2) hA hB
          obtain ⟨c, hc, -⟩ := H _ _ _ ha hb
          rw [hC]
          dsimp only
          rw [hc]
          exact ⟨c, rfl⟩

end Periods

/-! ## Rules that can be used at some value -/

/-- The row with `t` in front has the other's coefficients behind it. -/
def Tail (a b : Row) : Prop := ∃ s k, a = (s :: b.1, k)

def Longer (f g : Src → Except Why Row) : Prop := ∀ s b, g s = .ok b → ∃ a, f s = .ok a ∧ Tail a b

/-- **The period isn't large enough**: a division leaves a remainder in the step of the constant, which is at position 0. -/
def Refused.isPeriod : Refused → Bool
  | .line _ (.remainder 0 _) => true
  | _ => false

section Fits

variable {n : Nat} {f g : Src → Except Why Row}

theorem total_longer (H : Longer f g) : ∀ {ps : List (Int × Src)} {b : Row}, total n g ps = .ok b →
    ∃ a, total (n + 1) f ps = .ok a ∧ Tail a b
  | [], b, e => by cases e; exact ⟨_, rfl, 0, 0, rfl⟩
  | (m, s) :: ps, b, e => by
    dsimp only [total] at e ⊢
    split at e
    · cases e
    · rename_i hm
      split at e
      · rename_i b1 b2 h1 h2
        cases e
        obtain ⟨a1, h3, s1, k1, rfl⟩ := H _ _ h1
        obtain ⟨a2, h4, s2, k2, rfl⟩ := total_longer H h2
        rw [ite_eq_right hm, h3, h4]
        exact ⟨_, rfl, _, _, rfl⟩
      · cases e
      · cases e

theorem firstLeft_shift {d : Nat} : ∀ {cs : List Int} {i : Nat}, firstLeft d cs i = none → ∀ j, firstLeft d cs j = none :=
  fun h _ => firstLeft_iff.mpr (firstLeft_iff.mp h)

theorem derive_longer (H : Longer f g) : ∀ {R : Rule} {b : Row}, derive n g R = .ok b →
    (∃ a, derive (n + 1) f R = .ok a ∧ Tail a b) ∨ ∃ c, derive (n + 1) f R = .error (.remainder 0 c)
  | .sum _, _, e => .inl (total_longer H e)
  | .div d s, b, e => by
    dsimp only [derive] at e ⊢
    split at e
    · cases e
    · rename_i hd
      split at e
      · cases e
      · rename_i b1 h1
        split at e
        · cases e
        · rename_i hl
          cases e
          obtain ⟨a, h2, s1, k1, rfl⟩ := H _ _ h1
          rw [ite_eq_right hd, h2]
          dsimp only
          unfold firstLeft
          by_cases hs : s1 % (d : Int) = 0
          · rw [ite_eq_left hs, firstLeft_shift hl]
            exact .inl ⟨_, rfl, _, _, rfl⟩
          · rw [ite_eq_right hs]
            exact .inr ⟨_, rfl⟩

theorem rows_longer : ∀ {Rs : List Rule} {A B Bs : List Row}, B.length = A.length → Longer (look f A) (look g B) →
    rowsFrom n g Rs B = .ok Bs → (∃ As, rowsFrom (n + 1) f Rs A = .ok As ∧ Longer (look f As) (look g Bs)) ∨
      ∃ i c, rowsFrom (n + 1) f Rs A = .error (.line i (.remainder 0 c))
  | [], _, _, _, _, H, e => by cases e; exact .inl ⟨_, rfl, H⟩
  | R :: Rs, A, B, Bs, hB, H, e => by
    unfold rowsFrom at e ⊢
    split at e
    · cases e
    · rename_i b hb
      rcases derive_longer H hb with ⟨a, ha, hr⟩ | ⟨c, hc⟩
      · rw [ha]
        refine rows_longer (A := A ++ [a]) (B := B ++ [b]) (by rw [List.length_append, List.length_append, hB]; rfl) (fun s b' h => ?_) e
        rw [look_snoc] at h ⊢
        rw [hB] at h
        split at h
        · rename_i hs
          rw [ite_eq_left hs]
          cases h
          exact ⟨a, rfl, hr⟩
        · rename_i hs
          rw [ite_eq_right hs]
          exact H _ _ h
      · rw [hc]
        exact .inr ⟨_, _, rfl⟩

variable {gs : List Con} {eq : Option (List Int × Int)} {P r v : Nat} {G : Graph}

theorem given_longer : Longer (givenAll n (classRows gs eq P r)) (given n (gs ++ valueRows (v : Nat) eq)) := by
  intro s b h
  cases s with
  | line i => cases h
  | unknown j =>
    dsimp only [givenAll, given, find] at h ⊢
    split at h
    · rename_i hj
      cases h
      rw [ite_eq_left hj]
      exact ⟨_, rfl, 0, 0, rfl⟩
    · cases h
  | row i =>
    dsimp only [givenAll, given, find] at h ⊢
    split at h
    · rename_i c hc
      split at h
      · rename_i hl
        cases h
        have : ∃ d s, (classRows gs eq P r)[i]? = some d ∧ d.cs = s :: c.cs := by
          unfold classRows
          rw [List.getElem?_append] at hc ⊢
          rw [List.length_map]
          split at hc
          · rename_i hi
            rw [ite_eq_left hi, List.getElem?_map, hc]
            exact ⟨_, _, rfl, rfl⟩
          · rename_i hi
            rw [ite_eq_right hi]
            revert hc
            generalize i - _ = j
            intro hc
            cases eq with
            | none => cases hc
            | some q =>
              match j with
              | 0 => cases hc; exact ⟨_, _, rfl, rfl⟩
              | 1 => cases hc; exact ⟨_, _, rfl, rfl⟩
        obtain ⟨d, s, hd, hs⟩ := this
        rw [hd]
        dsimp only
        rw [ite_eq_left (by rw [hs]; exact congrArg (· + 1) hl)]
        exact ⟨_, rfl, s, d.k, by rw [hs]⟩
      · cases h
    · cases h

/-- **Rules that can be used at one value fit every class, unless the period isn't large enough.** -/
theorem lastRow_fits (h : again n (gs ++ valueRows (v : Nat) eq) G = none) {w : Refused} (hw : lastRow n gs eq G P r = .error w) :
    Refused.isPeriod w = true := by
  obtain ⟨Bs, b, hB, hb, -⟩ := again_rows.mp h
  have hr := rows_longer (f := givenAll n (classRows gs eq P r)) (A := []) rfl (fun s b h => by
    cases s with
    | line i => cases h
    | row i => exact given_longer (P := P) (r := r) (n := n) (gs := gs) (eq := eq) (v := v) (.row i) b h
    | unknown i => exact given_longer (P := P) (r := r) (n := n) (gs := gs) (eq := eq) (v := v) (.unknown i) b h) hB
  unfold lastRow at hw
  rcases hr with ⟨As, hA, H⟩ | ⟨i, c, hi⟩
  · obtain ⟨a, ha, -⟩ := H _ _ hb
    rw [hA] at hw
    dsimp only at hw
    rw [ha] at hw
    cases hw
  · rw [hi] at hw
    cases hw
    rfl

end Fits

/-! ## One class of values -/

/-- **The values `rest + period · t`.** -/
structure Class where
  period : Nat
  rest : Nat
  small : rest < period
  deriving DecidableEq, Repr

def Class.at (K : Class) (t : Nat) : Nat := K.rest + K.period * t

def Class.has (K : Class) (v : Nat) : Bool := v % K.period == K.rest

theorem Class.pos (K : Class) : 0 < K.period := Nat.lt_of_le_of_lt (Nat.zero_le _) K.small

theorem Class.eq_at {K : Class} {v : Nat} (h : K.has v = true) : v = K.at (v / K.period) := by
  have h : v % K.period = K.rest := eq_of_beq h
  unfold Class.at
  rw [← h, Nat.mod_add_div]

theorem spanOf_all {s k : Int} (h : ∀ t, (spanOf s k).has t = true) : spanOf s k = .all := by
  have h0 := spanOf_has.mp (h 0)
  rw [show s * (0 : Nat) = 0 from Int.mul_zero s, Int.add_zero] at h0
  revert h
  unfold spanOf
  rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
  split
  · exact fun _ => rfl
  · split
    · exact fun _ => rfl
    · exact fun h => absurd (of_decide_eq_true (h _)) (Nat.not_succ_le_self _)

theorem rowSpan_all {a : Row} : rowSpan a = .all ↔ ∀ t, (rowSpan a).has t = true := by
  refine ⟨fun h _ => by rw [h]; rfl, fun h => ?_⟩
  unfold rowSpan at h ⊢
  split
  · rename_i hn; rw [ite_eq_left hn] at h; exact spanOf_all h
  · rename_i hn; rw [ite_eq_right hn] at h; exact nomatch h 0

section Request

variable {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {g : Graph} {K : Class} {S : Span}

/-- **For which `t` the rules exclude `rest + period · t`**, or why they don't fit. One run of the rules, whatever the period is. -/
def one (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (K : Class) : Except Refused Span :=
  let s := system (numIx ρ) 0 e
  match lastRow s.1 s.2 (equation? ρ e) g K.period K.rest with
  | .ok a => .ok (rowSpan a)
  | .error w => .error w

theorem one_row (h : one ρ e g K = .ok S) :
    ∃ a, lastRow (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 (equation? ρ e) g K.period K.rest = .ok a ∧ S = rowSpan a := by
  unfold one at h
  dsimp only at h
  split at h
  · rename_i a ha; cases h; exact ⟨a, ha, rfl⟩
  · cases h

/-- **The answer is exact on its class.** -/
theorem one_iff (h : one ρ e g K = .ok S) (t : Nat) :
    S.has t = true ↔ ∃ D, graphOf D = g ∧ checkValue ρ e (.ofNat (K.at t)) D = none := by
  obtain ⟨a, ha, rfl⟩ := one_row h
  rw [← againAt_iff, againAt_eq]
  exact rowSpan_has.trans (lastRow_iff ha t).symm

/-- **The rules exclude the whole class exactly where the answer is `Span.all`.** -/
theorem one_all (h : one ρ e g K = .ok S) : S = .all ↔ ∀ t, ∃ D, graphOf D = g ∧ checkValue ρ e (.ofNat (K.at t)) D = none := by
  obtain ⟨a, -, rfl⟩ := one_row h
  exact rowSpan_all.trans ⟨fun H t => (one_iff h t).mp (H t), fun H t => (one_iff h t).mpr (H t)⟩

/-- **An error says that the period isn't large enough for the rules, or that they can be used at no value at all.** -/
theorem one_error {w : Refused} (h : one ρ e g K = .error w) : Refused.isPeriod w = true ∨ ∀ v, againAt ρ e g v ≠ none := by
  cases hw : Refused.isPeriod w with
  | true => exact .inl rfl
  | false =>
    refine .inr fun v hv => ?_
    unfold one at h
    dsimp only at h
    split at h
    · cases h
    · rename_i w' hw'
      cases h
      rw [againAt_eq] at hv
      exact Bool.noConfusion (hw.symm.trans (lastRow_fits hv hw'))

/-! ## Large enough, and least -/

/-- **The period is large enough for these rules.** The remainder makes no difference (`enough_one`), so it is asked about 0. -/
def enough (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (P : Nat) : Bool :=
  let s := system (numIx ρ) 0 e
  match lastRow s.1 s.2 (equation? ρ e) g P 0 with
  | .ok _ => true
  | .error _ => false

theorem enough_row {P : Nat} : enough ρ e g P = true ↔
    ∃ a, lastRow (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 (equation? ρ e) g P 0 = .ok a := by
  unfold enough
  dsimp only
  split
  · rename_i a ha; exact ⟨fun _ => ⟨a, ha⟩, fun _ => rfl⟩
  · rename_i w hw; exact ⟨fun h => (nomatch h), fun ⟨a, ha⟩ => by rw [hw] at ha; cases ha⟩

theorem enough_one : enough ρ e g K.period = true ↔ ∃ S, one ρ e g K = .ok S := by
  rw [enough_row]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, -⟩ := lastRow_remainder ha K.rest
    exact ⟨rowSpan b, by unfold one; dsimp only; rw [hb]⟩
  · rintro ⟨S, hS⟩
    obtain ⟨a, ha, -⟩ := one_row hS
    exact (lastRow_remainder ha 0).imp fun _ h => h.1

theorem enough_comb {x y : Int} {P Q Z : Nat} (hZ : (Z : Int) = x * P + y * Q) (hP : enough ρ e g P = true) (hQ : enough ρ e g Q = true) :
    enough ρ e g Z = true := by
  obtain ⟨a, ha⟩ := enough_row.mp hP
  obtain ⟨b, hb⟩ := enough_row.mp hQ
  exact enough_row.mpr (lastRow_comb hZ ha hb)

theorem enough_dvd {P Q : Nat} (hP : enough ρ e g P = true) (h : P ∣ Q) : enough ρ e g Q = true := by
  obtain ⟨m, rfl⟩ := h
  exact enough_comb (x := m) (y := 0) (by rw [Int.zero_mul, Int.add_zero, Int.natCast_mul, Int.mul_comm]) hP hP

theorem enough_mod {P Q : Nat} (hP : enough ρ e g P = true) (hQ : enough ρ e g Q = true) : enough ρ e g (Q % P) = true := by
  refine enough_comb (x := 1) (y := -((Q / P : Nat) : Int)) ?_ hQ hP
  have := congrArg Nat.cast (Nat.mod_add_div Q P) (β := Int)
  rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm] at this
  rw [Int.neg_mul]
  omega

/-- With none smaller, the others are its multiples. -/
theorem enough_of_least {P : Nat} (h0 : 0 < P) (hP : enough ρ e g P = true) (h : ∀ q, q < P → 0 < q → enough ρ e g q = false) (Q : Nat) :
    enough ρ e g Q = true ↔ P ∣ Q := by
  refine ⟨fun hQ => ?_, enough_dvd hP⟩
  rcases Nat.eq_zero_or_pos (Q % P) with h1 | h1
  · exact Nat.dvd_of_mod_eq_zero h1
  · have := h _ (Nat.mod_lt Q h0) h1
    rw [enough_mod hP hQ] at this
    cases this

/-- The least number from 1 to `P` that is large enough, or else `P`. -/
def leastPeriod (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (P : Nat) : Nat :=
  match (List.range P).find? fun q => enough ρ e g (q + 1) with
  | some q => q + 1
  | none => P

/-- **The periods that are large enough are the multiples of one**, if there is any. -/
theorem enough_iff {P : Nat} (h0 : 0 < P) (hP : enough ρ e g P = true) (Q : Nat) :
    enough ρ e g Q = true ↔ leastPeriod ρ e g P ∣ Q := by
  unfold leastPeriod
  split
  · rename_i q hq
    obtain ⟨h1, as, bs, h2, h3⟩ := List.find?_eq_some_iff_append.mp hq
    refine enough_of_least (Nat.succ_pos q) h1 (fun p hp hp0 => ?_) Q
    have hl : as.length = q := by
      have hi : (List.range P)[as.length]? = some q := by rw [h2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      obtain ⟨_, hi⟩ := List.getElem?_eq_some_iff.mp hi
      rwa [List.getElem_range] at hi
    have hlP : as.length < P := by
      have := congrArg List.length h2
      rw [List.length_range, List.length_append, List.length_cons] at this
      omega
    have hm : p - 1 ∈ as := by
      have hi : (List.range P)[p - 1]? = some (p - 1) := List.getElem?_range (by omega)
      rw [h2, List.getElem?_append_left (by omega)] at hi
      exact List.mem_of_getElem? hi
    have := h3 _ hm
    rw [Nat.sub_add_cancel hp0] at this
    exact (Bool.not_eq_true' _).mp this
  · rename_i hn
    exact absurd hP (by
      have := List.find?_eq_none.mp hn (P - 1) (List.mem_range.mpr (by omega))
      rwa [Nat.sub_add_cancel h0] at this)

/-- **A check that a period is the least one**: only its own divisors are tried. -/
def isLeast (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (P : Nat) : Bool :=
  decide (0 < P) && enough ρ e g P && (List.range P).all fun q => q == 0 || P % q != 0 || !enough ρ e g q

theorem isLeast_iff {P : Nat} (h : isLeast ρ e g P = true) (Q : Nat) : enough ρ e g Q = true ↔ P ∣ Q := by
  have h := Bool.and_eq_true_iff.mp h
  have h' := Bool.and_eq_true_iff.mp h.1
  have h0 : 0 < P := of_decide_eq_true h'.1
  have hm := enough_iff h0 h'.2
  have hd := (hm P).mp h'.2
  have hlt := Nat.lt_or_eq_of_le (Nat.le_of_dvd h0 hd)
  rcases hlt with hlt | heq
  · have := List.all_eq_true.mp h.2 _ (List.mem_range.mpr hlt)
    rcases Bool.or_eq_true_iff.mp this with h1 | h1
    · rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
      · rw [eq_of_beq h1] at hd
        exact absurd (Nat.eq_zero_of_zero_dvd hd) (Nat.ne_of_gt h0)
      · exact absurd (Nat.mod_eq_zero_of_dvd hd) (bne_iff_ne.mp h1)
    · rw [(hm _).mpr (Nat.dvd_refl _)] at h1
      cases h1
  · rw [hm Q, heq]

/-! ## A claim about one class -/

/-- **The check of a claim**: the rules are run once, on the class. -/
def checkOne (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (K : Class) (S : Span) : Bool :=
  match one ρ e g K with
  | .ok S' => decide (S' = S)
  | .error _ => false

theorem checkOne_iff : checkOne ρ e g K S = true ↔ one ρ e g K = .ok S := by
  unfold checkOne
  split
  · rename_i S' h; rw [h]; exact decide_eq_true_iff.trans ⟨fun h => congrArg _ h, fun h => by cases h; rfl⟩
  · rename_i w h; rw [h]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- **One check, and each value that the claim covers is excluded.** -/
theorem one_excl (h : checkOne ρ e g K S = true) {t : Nat} (ht : S.has t = true) : ¬ Derives ρ e (.ofNat (K.at t)) := by
  obtain ⟨D, -, hD⟩ := (one_iff (checkOne_iff.mp h) t).mp ht
  exact value_excl hD (Total.ofNat _)

/-- The same for a value: its remainder and its quotient are worked out. -/
theorem value_of_one (h : checkOne ρ e g K S = true) {v : Nat} (hv : (K.has v && S.has (v / K.period)) = true) :
    ¬ Derives ρ e (.ofNat v) := by
  have hv := Bool.and_eq_true_iff.mp hv
  have := one_excl h hv.2
  rwa [← Class.eq_at hv.1] at this

/-- **A result is never covered**, whatever claim is accepted. -/
theorem uncovered_of_derives {v : Nat} (hd : Derives ρ e (.ofNat v)) (h : checkOne ρ e g K S = true) :
    (K.has v && S.has (v / K.period)) = false := by
  cases hv : K.has v && S.has (v / K.period) with
  | false => rfl
  | true => exact absurd hd (value_of_one h hv)

/-- A claim that was checked for this request. -/
structure Checked {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) where
  graph : Graph
  cls : Class
  span : Span
  ok : checkOne ρ e graph cls span = true

/-- **What a claim says about a value.** Only the first says anything about the request. -/
inductive Verdict {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (v : Nat) where
  | excluded (proof : ¬ Derives ρ e (.ofNat v))
  /-- The value has another remainder, so the claim isn't about it. -/
  | otherClass
  /-- The value is in the class, and these rules don't exclude it. Others may. -/
  | notExcluded
  deriving Repr

def Verdict.name {v : Nat} : Verdict ρ e v → String
  | .excluded _ => "excluded"
  | .otherClass => "other class"
  | .notExcluded => "not excluded"

def Checked.ask (C : Checked ρ e) (v : Nat) : Verdict ρ e v :=
  if hK : C.cls.has v = true then
    if hS : C.span.has (v / C.cls.period) = true then .excluded (value_of_one C.ok (Bool.and_eq_true_iff.mpr ⟨hK, hS⟩)) else .notExcluded
  else .otherClass

/-- **In its class a claim misses nothing**: what it doesn't exclude, no derivation with its rules does. -/
theorem Checked.missing (C : Checked ρ e) {v : Nat} (h : C.ask v = .notExcluded) :
    ¬ ∃ D, graphOf D = C.graph ∧ checkValue ρ e (.ofNat v) D = none := by
  unfold Checked.ask at h
  split at h
  · rename_i hK
    split at h
    · cases h
    · rename_i hS
      intro hD
      rw [Class.eq_at hK] at hD
      exact hS ((one_iff (checkOne_iff.mp C.ok) _).mpr hD)
  · cases h

/-- **A value outside the class gets no claim.** -/
theorem Checked.outside (C : Checked ρ e) {v : Nat} (h : v % C.cls.period ≠ C.cls.rest) : C.ask v = .otherClass := by
  unfold Checked.ask
  exact dite_eq_right fun hK => h (eq_of_beq hK)

/-- **All classes together are the set of step M28**, so nothing is lost by asking for one at a time. -/
theorem one_reach {R : Reach} (h : reach ρ e g K.period = .ok R) : ∃ S, one ρ e g K = .ok S ∧ R.spans[K.rest]? = some S := by
  unfold reach at h
  dsimp only at h
  split at h
  · rename_i ss hs
    cases h
    obtain ⟨a, ha, hi⟩ := spansFrom_get hs K.small
    rw [Nat.zero_add] at ha
    exact ⟨rowSpan a, by unfold one; dsimp only; rw [ha], hi⟩
  · cases h

end Request

end Cleap.Bridge.M37One
