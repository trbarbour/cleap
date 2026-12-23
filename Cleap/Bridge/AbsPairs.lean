import Cleap.Bridge.AbsPropose

/-!
# Cleap.Bridge.AbsPairs: what the proposer of pairs finds

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

The proposer of pairs is exact for a refutation supported on one atom (B3) and on two (T10, `findRefutN_support2`).
-/

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.Graph (iface mem_iface_prog numGraph)
open Cleap.Bridge.PVal (gval)
open Cleap.Bridge.NEG4Absence (AbsRule AbsName AbsRuleN fstVal le_fstVal atomFalse atomFalse_spec
  atomFalse_of envAt srcSpec)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (Refusal)
open Cleap.Bridge.AbsRules (Excl Atom leadAtoms leadAtoms_holds Cert Root AbsRuleA AdmA split
  split_none split_some boundRelS boundRelS_holds srcLin srcLin_truth fail_excl choice_excl
  guardBody_excl letFree_excl caseZero_excl caseSucc_excl pairFst_excl pairSnd_excl guardHead?
  jointEmpty bounds)

namespace Cleap.Bridge.AbsCases

/-! ## A3.3: what the proposer of pairs finds exactly (K6, B3) -/

/-- Zero multipliers combine to nothing. -/
theorem combineN_zeros {Γ : Ctx} {n : Nat} {ρ : Env Γ} :
    ∀ cs : List (Atom (natCtx n Γ)),
      combineN n ρ cs (List.replicate cs.length 0) = some ((fun _ => 0 : Nat → Int), (0 : Int))
  | [] => rfl
  | c :: cs => by
    show (match combineN n ρ cs (List.replicate cs.length 0) with
      | none => none
      | some (A, K) =>
        if (0 : Int) = 0 then some (A, K)
        else if admits c.rel 0 then
          match (splitN n ρ c.ts).rest with
          | some r => some (fun j => 0 * (splitN n ρ c.ts).row j + A j, 0 * (r + c.k) + K)
          | none => none
        else none) = some ((fun _ => 0 : Nat → Int), (0 : Int))
    rw [combineN_zeros cs]
    rfl

/-- Zero multipliers refute nothing. -/
theorem refutesN_zeros {Γ : Ctx} {n : Nat} {ρ : Env Γ} (cs : List (Atom (natCtx n Γ))) :
    refutesN n ρ cs (List.replicate cs.length 0) = false := by
  unfold refutesN
  rw [combineN_zeros cs]
  simp only [Int.lt_irrefl, decide_false, Bool.and_false]

/-- An atom with multiplier `0` is left out of the refutation. -/
theorem refutesN_skip {Γ : Ctx} {n : Nat} {ρ : Env Γ} (c : Atom (natCtx n Γ))
    (cs : List (Atom (natCtx n Γ))) (ls : List Int) :
    refutesN n ρ (c :: cs) (0 :: ls) = refutesN n ρ cs ls := by
  unfold refutesN
  show (match (match combineN n ρ cs ls with
      | none => none
      | some (A, K) =>
        if (0 : Int) = 0 then some (A, K)
        else if admits c.rel 0 then
          match (splitN n ρ c.ts).rest with
          | some r => some (fun j => 0 * (splitN n ρ c.ts).row j + A j, 0 * (r + c.k) + K)
          | none => none
        else none) with
    | some (A, K) => allBelow (fun j => decide (0 ≤ A j)) n && decide (0 < K)
    | none => false) = _
  cases combineN n ρ cs ls <;> rfl

/-- The sign of a non-zero multiplier. -/
def sgn (l : Int) : Int := if 0 < l then 1 else -1

theorem lt_of_ne_not_pos {l : Int} (hl : l ≠ 0) (hp : ¬ 0 < l) : l < 0 :=
  Int.lt_iff_le_and_ne.mpr ⟨Int.not_lt.mp hp, hl⟩

theorem sgn_nonneg {l x : Int} (hl : l ≠ 0) (h : 0 ≤ l * x) : 0 ≤ sgn l * x := by
  unfold sgn
  by_cases hp : 0 < l
  · rw [ite_eq_left hp, Int.one_mul]
    exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact h) hp
  · rw [ite_eq_right hp, Int.neg_one_mul]
    have hn : 0 < -l := Int.neg_pos_of_neg (lt_of_ne_not_pos hl hp)
    apply Int.neg_nonneg_of_nonpos
    apply Int.le_of_mul_le_mul_left (a := -l) _ hn
    rw [Int.mul_zero, Int.neg_mul]
    exact Int.neg_nonpos_of_nonneg h

theorem sgn_pos {l x : Int} (hl : l ≠ 0) (h : 0 < l * x) : 0 < sgn l * x := by
  unfold sgn
  by_cases hp : 0 < l
  · rw [ite_eq_left hp, Int.one_mul]
    exact Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact h) (Int.le_of_lt hp)
  · rw [ite_eq_right hp, Int.neg_one_mul]
    have hn : 0 < -l := Int.neg_pos_of_neg (lt_of_ne_not_pos hl hp)
    apply Int.neg_pos_of_neg
    apply Int.lt_of_mul_lt_mul_left (a := -l) _ (Int.le_of_lt hn)
    rw [Int.mul_zero, Int.neg_mul]
    exact Int.neg_neg_of_pos h

theorem admits_sgn {rel : Rel} {l : Int} (hl : l ≠ 0) (h : admits rel l = true) :
    admits rel (sgn l) = true := by
  cases rel with
  | eq => rfl
  | le =>
    have h0 : 0 ≤ l := of_decide_eq_true h
    have hp : 0 < l := Int.lt_iff_le_and_ne.mpr ⟨h0, fun he => hl he.symm⟩
    unfold sgn; rw [ite_eq_left hp]; rfl

/-- **A refutation supported on one atom has a unit multiplier**: the atom alone, with the sign of
its multiplier. -/
theorem refutesN_head_sgn {Γ : Ctx} {n : Nat} {ρ : Env Γ} {c : Atom (natCtx n Γ)}
    {cs : List (Atom (natCtx n Γ))} {l : Int}
    (h : refutesN n ρ (c :: cs) (l :: List.replicate cs.length 0) = true) :
    refutesN n ρ (c :: cs) (sgn l :: List.replicate cs.length 0) = true := by
  unfold refutesN combineN at h ⊢
  rw [combineN_zeros cs] at h ⊢
  dsimp only at h ⊢
  by_cases hl : l = 0
  · rw [ite_eq_left hl] at h
    simp only [Int.lt_irrefl, decide_false, Bool.and_false] at h
    cases h
  · have hs : sgn l ≠ 0 := by unfold sgn; split <;> decide
    rw [ite_eq_right hl] at h
    rw [ite_eq_right hs]
    cases ha : admits c.rel l with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ite_eq_left ha] at h
      rw [ite_eq_left (admits_sgn hl ha)]
      cases hr : (splitN n ρ c.ts).rest with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        dsimp only at h ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, Int.add_zero] at h ⊢
        exact ⟨allBelow_intro fun j hj =>
            decide_eq_true (sgn_nonneg hl (of_decide_eq_true (allBelow_spec h.1 j hj))),
          sgn_pos hl h.2⟩

theorem unit_ge : ∀ {m i : Nat} {l : Int}, m ≤ i → unit m i l = List.replicate m 0
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, i + 1, l, h => by
    show 0 :: unit m i l = 0 :: List.replicate m 0
    rw [unit_ge (Nat.le_of_succ_le_succ h)]

/-- **A refutation supported on the `i`-th atom has a unit multiplier there.** -/
theorem refutesN_unit_sgn {Γ : Ctx} {n : Nat} {ρ : Env Γ} {l : Int} :
    ∀ {cs : List (Atom (natCtx n Γ))} {i : Nat}, refutesN n ρ cs (unit cs.length i l) = true →
      i < cs.length ∧ refutesN n ρ cs (unit cs.length i (sgn l)) = true
  | [], _, h => by
    have hz := refutesN_zeros (n := n) (ρ := ρ) []
    exact absurd (hz.symm.trans h) Bool.false_ne_true
  | c :: cs, 0, h => ⟨Nat.succ_pos _, refutesN_head_sgn h⟩
  | c :: cs, i + 1, h => by
    have h' : refutesN n ρ (c :: cs) (0 :: unit cs.length i l) = true := h
    rw [refutesN_skip] at h'
    obtain ⟨hi, hs⟩ := refutesN_unit_sgn h'
    refine ⟨Nat.succ_lt_succ hi, ?_⟩
    show refutesN n ρ (c :: cs) (0 :: unit cs.length i (sgn l)) = true
    rw [refutesN_skip]; exact hs

/-- **B3 (K6): the proposer of pairs is exact for refutations supported on one atom.** If some
multiplier on one atom alone refutes the leading atoms, the search finds a refutation (perhaps
another one). Outside this fragment it claims nothing: an empty result there is "no certificate
found" (T1 is a refutation on three atoms that it misses). -/
theorem findRefutN_exact {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {i : Nat}
    {l : Int} (h : refutesN n ρ cs (unit cs.length i l) = true) :
    (findRefutN pairProposer n ρ cs).isSome := by
  obtain ⟨hi, hs⟩ := refutesN_unit_sgn h
  have hlen : (rowsOf n ρ cs).length = cs.length := List.length_map ..
  apply firstOk_isSome _ hs
  show unit cs.length i (sgn l) ∈ pairProposer n (rowsOf n ρ cs)
  unfold pairProposer
  dsimp only
  rw [hlen]
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold sgn
  split
  · exact .head _
  · exact .tail _ (.head _)

/-- **B3, the converse form**: where the search finds nothing, no multiplier on one atom alone
refutes the leading atoms. -/
theorem findRefutN_none {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))}
    (h : findRefutN pairProposer n ρ cs = none) (i : Nat) (l : Int) :
    refutesN n ρ cs (unit cs.length i l) = false := by
  cases hr : refutesN n ρ cs (unit cs.length i l) with
  | false => rfl
  | true =>
    have := findRefutN_exact hr
    rw [h] at this
    cases this

/-! ## Support two (A4.5, T10)

The pair proposer is exact for refutations that use at most two atoms, over any number of unknowns.
The proof is constructive. Two rows `P·a + Q·b ≥ 0` (on every unknown), `P·c + Q·d > 0`, with
`P, Q > 0`: if one row refutes alone, a single is proposed. Otherwise, say `c > 0`; among the unknowns
where `a` is negative (so `b` is positive), `ratioMax` finds the one with the largest ratio
`-a k / b k` by a fold comparing fractions by cross multiplication (no division, no choice), and the
multipliers `(|b k|, |a k|)`, which `pairProposer` proposes, refute as well (`two_rows`). -/

/-- The index `k < n` with `a k < 0` that maximizes `-a k / b k`, the fractions compared by cross
multiplication (a finite fold; no division). -/
def ratioMax (a b : Nat → Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match ratioMax a b n with
    | none => if a n < 0 then some n else none
    | some k => if a n < 0 ∧ (-a k) * b n < (-a n) * b k then some n else some k

theorem ratio_trans {at' bt ak bk am bm : Int} (hbt : 0 < bt) (hbk : 0 < bk) (hbm : 0 < bm)
    (h1 : (-at') * bk ≤ (-ak) * bt) (h2 : (-ak) * bm ≤ (-am) * bk) : (-at') * bm ≤ (-am) * bt := by
  have F1 : (-at') * bk * bm ≤ (-ak) * bt * bm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hbm)
  have F2 : (-ak) * bm * bt ≤ (-am) * bk * bt := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hbt)
  have hX : bk * ((-at') * bm) ≤ bk * ((-am) * bt) := by
    simp only [Int.neg_mul, Int.mul_neg] at F1 F2 ⊢
    simp only [Int.mul_comm, Int.mul_left_comm] at F1 F2 ⊢
    omega
  exact Int.le_of_mul_le_mul_left hX hbk

theorem ratioMax_none {a b : Nat → Int} : ∀ {n : Nat}, ratioMax a b n = none → ∀ t, t < n → 0 ≤ a t
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, h, t, ht => by
    unfold ratioMax at h
    cases hr : ratioMax a b n with
    | some k =>
      rw [hr] at h; dsimp only at h
      split at h <;> cases h
    | none =>
      rw [hr] at h; dsimp only at h
      by_cases han : a n < 0
      · rw [ite_eq_left han] at h; cases h
      · cases Nat.lt_or_ge t n with
        | inl hl => exact ratioMax_none hr t hl
        | inr hg =>
          have : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          subst this; omega

/-- `ratioMax` finds a maximal ratio among the unknowns where `a` is negative. -/
theorem ratioMax_some {a b : Nat → Int} :
    ∀ {n k : Nat}, (∀ t, t < n → a t < 0 → 0 < b t) → ratioMax a b n = some k →
      k < n ∧ a k < 0 ∧ ∀ t, t < n → a t < 0 → (-a t) * b k ≤ (-a k) * b t
  | 0, _, _, h => by cases h
  | n + 1, k, hb, h => by
    have hb' : ∀ t, t < n → a t < 0 → 0 < b t := fun t ht => hb t (Nat.lt_succ_of_lt ht)
    unfold ratioMax at h
    cases hr : ratioMax a b n with
    | none =>
      rw [hr] at h; dsimp only at h
      have hn := ratioMax_none hr
      by_cases han : a n < 0
      · rw [ite_eq_left han] at h; cases h
        refine ⟨Nat.lt_succ_self _, han, fun t ht hat => ?_⟩
        cases Nat.lt_or_ge t n with
        | inl hl => have := hn t hl; omega
        | inr hg =>
          have : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          subst this; exact Int.le_refl _
      · rw [ite_eq_right han] at h; cases h
    | some k' =>
      rw [hr] at h; dsimp only at h
      obtain ⟨hk', hak', hmax⟩ := ratioMax_some hb' hr
      by_cases hc : a n < 0 ∧ (-a k') * b n < (-a n) * b k'
      · rw [ite_eq_left hc] at h; cases h
        refine ⟨Nat.lt_succ_self _, hc.1, fun t ht hat => ?_⟩
        cases Nat.lt_or_ge t n with
        | inl hl =>
          exact ratio_trans (hb' t hl hat) (hb' k' hk' hak') (hb n (Nat.lt_succ_self _) hc.1)
            (hmax t hl hat) (Int.le_of_lt hc.2)
        | inr hg =>
          have : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          subst this; exact Int.le_refl _
      · rw [ite_eq_right hc] at h; cases h
        refine ⟨Nat.lt_succ_of_lt hk', hak', fun t ht hat => ?_⟩
        cases Nat.lt_or_ge t n with
        | inl hl => exact hmax t hl hat
        | inr hg =>
          have : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          subst this
          exact Int.not_lt.mp fun hlt => hc ⟨hat, hlt⟩


theorem pos_of_mul_pos' {p x : Int} (hp : 0 < p) (h : 0 < p * x) : 0 < x :=
  Int.not_le.mp fun hx => Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) hx) h

/-- **One row positive**: with `c > 0`, either the first row refutes alone, or the maximal ratio
gives multipliers `(b k, -a k)` that refute. -/
theorem one_side {n : Nat} {a b : Nat → Int} {c d P Q : Int} (hP : 0 < P) (hQ : 0 < Q)
    (H : ∀ t, t < n → 0 ≤ P * a t + Q * b t) (HK : 0 < P * c + Q * d) (hc : 0 < c) :
    (∀ t, t < n → 0 ≤ a t) ∨
      ∃ k, k < n ∧ a k < 0 ∧ 0 < b k ∧ (∀ t, t < n → 0 ≤ b k * a t + (-a k) * b t) ∧
        0 < b k * c + (-a k) * d := by
  have hb : ∀ t, t < n → a t < 0 → 0 < b t := by
    intro t ht hat
    have h1 := H t ht
    have h2 : P * a t < 0 := Int.mul_neg_of_pos_of_neg hP hat
    have h3 : 0 < Q * b t := by omega
    exact pos_of_mul_pos' hQ h3
  cases hr : ratioMax a b n with
  | none => exact .inl (ratioMax_none hr)
  | some k =>
    obtain ⟨hk, hak, hmax⟩ := ratioMax_some hb hr
    have hbk := hb k hk hak
    have Hk := H k hk
    refine .inr ⟨k, hk, hak, hbk, fun t ht => ?_, ?_⟩
    · by_cases hat : a t < 0
      · have := hmax t ht hat
        simp only [Int.neg_mul] at this ⊢
        simp only [Int.mul_comm] at this ⊢
        omega
      · by_cases hbt : 0 ≤ b t
        · have : 0 ≤ b k * a t := Int.mul_nonneg (Int.le_of_lt hbk) (by omega)
          have : 0 ≤ (-a k) * b t := Int.mul_nonneg (by omega) hbt
          omega
        · have Ht := H t ht
          have F1 : 0 ≤ b k * (P * a t + Q * b t) := Int.mul_nonneg (Int.le_of_lt hbk) Ht
          have F2 : 0 ≤ (-b t) * (P * a k + Q * b k) := Int.mul_nonneg (by omega) Hk
          have hX : 0 ≤ P * (b k * a t + (-a k) * b t) := by
            simp only [Int.mul_add, Int.neg_mul, Int.mul_neg] at F1 F2 ⊢
            simp only [Int.mul_comm, Int.mul_left_comm] at F1 F2 ⊢
            omega
          exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact hX) hP
    · by_cases hd : 0 ≤ d
      · have : 0 < b k * c := Int.mul_pos hbk hc
        have : 0 ≤ (-a k) * d := Int.mul_nonneg (by omega) hd
        omega
      · have F1 : 0 < b k * (P * c + Q * d) := Int.mul_pos hbk HK
        have F2 : 0 ≤ (-d) * (P * a k + Q * b k) := Int.mul_nonneg (by omega) Hk
        have hX : 0 < P * (b k * c + (-a k) * d) := by
          simp only [Int.mul_add, Int.neg_mul, Int.mul_neg] at F1 F2 ⊢
          simp only [Int.mul_comm, Int.mul_left_comm] at F1 F2 ⊢
          omega
        exact pos_of_mul_pos' hP hX

/-- **The two-row lemma**: a refutation by two rows with positive weights is a refutation by one row
alone, or by the weights `(|b k|, |a k|)` for some unknown `k`. -/
theorem two_rows {n : Nat} {a b : Nat → Int} {c d P Q : Int} (hP : 0 < P) (hQ : 0 < Q)
    (H : ∀ t, t < n → 0 ≤ P * a t + Q * b t) (HK : 0 < P * c + Q * d) :
    ((∀ t, t < n → 0 ≤ a t) ∧ 0 < c) ∨ ((∀ t, t < n → 0 ≤ b t) ∧ 0 < d) ∨
      ∃ k, k < n ∧ 0 < (b k).natAbs ∧ 0 < (a k).natAbs ∧
        (∀ t, t < n → 0 ≤ ((b k).natAbs : Int) * a t + ((a k).natAbs : Int) * b t) ∧
        0 < ((b k).natAbs : Int) * c + ((a k).natAbs : Int) * d := by
  by_cases hc : 0 < c
  · rcases one_side hP hQ H HK hc with h | ⟨k, hk, hak, hbk, Ht, HK'⟩
    · exact .inl ⟨h, hc⟩
    · refine .inr (.inr ⟨k, hk, by omega, by omega, ?_, ?_⟩)
      · have e1 : ((b k).natAbs : Int) = b k := Int.natAbs_of_nonneg (by omega)
        have e2 : ((a k).natAbs : Int) = -a k := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [e1, e2]; exact Ht
      · have e1 : ((b k).natAbs : Int) = b k := Int.natAbs_of_nonneg (by omega)
        have e2 : ((a k).natAbs : Int) = -a k := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [e1, e2]; exact HK'
  · have hPc : P * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hP) (by omega)
    have hQd : 0 < Q * d := by omega
    have hd : 0 < d := pos_of_mul_pos' hQ hQd
    have H' : ∀ t, t < n → 0 ≤ Q * b t + P * a t := fun t ht => by have := H t ht; omega
    rcases one_side (c := d) (d := c) hQ hP H' (by omega) hd with h | ⟨k, hk, hbk, hak, Ht, HK'⟩
    · exact .inr (.inl ⟨h, hd⟩)
    · refine .inr (.inr ⟨k, hk, by omega, by omega, fun t ht => ?_, ?_⟩)
      · have e1 : ((b k).natAbs : Int) = -b k := Int.ofNat_natAbs_of_nonpos (by omega)
        have e2 : ((a k).natAbs : Int) = a k := Int.natAbs_of_nonneg (by omega)
        rw [e1, e2]; have := Ht t ht; omega
      · have e1 : ((b k).natAbs : Int) = -b k := Int.ofNat_natAbs_of_nonpos (by omega)
        have e2 : ((a k).natAbs : Int) = a k := Int.natAbs_of_nonneg (by omega)
        rw [e1, e2]; omega

theorem combineN_cons_zero {Γ : Ctx} {n : Nat} {ρ : Env Γ} (c : Atom (natCtx n Γ))
    (cs : List (Atom (natCtx n Γ))) (ls : List Int) :
    combineN n ρ (c :: cs) (0 :: ls) = combineN n ρ cs ls := by
  show (match combineN n ρ cs ls with
      | none => none
      | some (A, K) =>
        if (0 : Int) = 0 then some (A, K)
        else if admits c.rel 0 then
          match (splitN n ρ c.ts).rest with
          | some r => some (fun j => 0 * (splitN n ρ c.ts).row j + A j, 0 * (r + c.k) + K)
          | none => none
        else none) = _
  cases combineN n ρ cs ls <;> rfl

theorem combineN_cons_ne {Γ : Ctx} {n : Nat} {ρ : Env Γ} {c : Atom (natCtx n Γ)}
    {cs : List (Atom (natCtx n Γ))} {x : Int} {ls : List Int} (hx : x ≠ 0) {A : Nat → Int} {K : Int} :
    combineN n ρ (c :: cs) (x :: ls) = some (A, K) ↔
      ∃ A' K' r, combineN n ρ cs ls = some (A', K') ∧ admits c.rel x = true ∧
        (splitN n ρ c.ts).rest = some r ∧
        A = (fun j => x * (splitN n ρ c.ts).row j + A' j) ∧ K = x * (r + c.k) + K' := by
  show (match combineN n ρ cs ls with
      | none => none
      | some (A, K) =>
        if x = 0 then some (A, K)
        else if admits c.rel x then
          match (splitN n ρ c.ts).rest with
          | some r => some (fun j => x * (splitN n ρ c.ts).row j + A j, x * (r + c.k) + K)
          | none => none
        else none) = some (A, K) ↔ _
  cases hc : combineN n ρ cs ls with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, h, -⟩; cases h
  | some p =>
    obtain ⟨A', K'⟩ := p
    dsimp only
    rw [ite_eq_right hx]
    cases ha : admits c.rel x with
    | false =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, -, h, -⟩; cases h
    | true =>
      rw [ite_eq_left rfl]
      cases hr : (splitN n ρ c.ts).rest with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, -, -, h, -⟩; cases h
      | some r =>
        dsimp only
        constructor
        · intro h; cases h; exact ⟨A', K', r, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨A'', K'', r', h1, -, h3, rfl, rfl⟩
          cases h1; cases h3; rfl

/-- `refutesN` as a proposition about the combination. -/
theorem refutesN_iff {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {ls : List Int} :
    refutesN n ρ cs ls = true ↔
      ∃ A K, combineN n ρ cs ls = some (A, K) ∧ (∀ t, t < n → 0 ≤ A t) ∧ 0 < K := by
  unfold refutesN
  cases h : combineN n ρ cs ls with
  | none =>
    constructor
    · intro h'; cases h'
    · rintro ⟨_, _, h', -⟩; cases h'
  | some p =>
    obtain ⟨A, K⟩ := p
    dsimp only
    constructor
    · intro h'
      have h1 := (Bool.and_eq_true _ _).mp h'
      exact ⟨A, K, rfl, fun t ht => of_decide_eq_true (allBelow_spec h1.1 t ht), of_decide_eq_true h1.2⟩
    · rintro ⟨A', K', h', h1, h2⟩
      cases h'
      exact (Bool.and_eq_true _ _).mpr
        ⟨allBelow_intro fun t ht => decide_eq_true (h1 t ht), decide_eq_true h2⟩

/-- What one used atom contributes: admitted multiplier, decoded constant. -/
def Contrib {Γ : Ctx} (n : Nat) (ρ : Env Γ) (c : Atom (natCtx n Γ)) (x : Int) (A : Nat → Int)
    (K : Int) : Prop :=
  admits c.rel x = true ∧ ∃ r, (splitN n ρ c.ts).rest = some r ∧
    A = (fun j => x * (splitN n ρ c.ts).row j) ∧ K = x * (r + c.k)

/-- The combination of a unit multiplier list is the one atom's contribution. -/
theorem combineN_unit {Γ : Ctx} {n : Nat} {ρ : Env Γ} {y : Int} (hy : y ≠ 0) :
    ∀ {cs : List (Atom (natCtx n Γ))} {j : Nat} {d : Atom (natCtx n Γ)}, cs[j]? = some d →
      ∀ {A : Nat → Int} {K : Int},
        combineN n ρ cs (unit cs.length j y) = some (A, K) ↔ Contrib n ρ d y A K
  | [], _, _, h, _, _ => by cases h
  | c :: cs, 0, d, h, A, K => by
    cases h
    show combineN n ρ (c :: cs) (y :: List.replicate cs.length 0) = some (A, K) ↔ _
    rw [combineN_cons_ne hy, combineN_zeros]
    constructor
    · rintro ⟨A', K', r, h0, ha, hr, rfl, rfl⟩
      cases h0
      exact ⟨ha, r, hr, funext fun _ => Int.add_zero _, Int.add_zero _⟩
    · rintro ⟨ha, r, hr, rfl, rfl⟩
      exact ⟨_, _, r, rfl, ha, hr, funext fun _ => (Int.add_zero _).symm, (Int.add_zero _).symm⟩
  | c :: cs, j + 1, d, h, A, K => by
    show combineN n ρ (c :: cs) (0 :: unit cs.length j y) = some (A, K) ↔ _
    rw [combineN_cons_zero]
    exact combineN_unit hy (cs := cs) (j := j) h

theorem refutesN_unit_iff {Γ : Ctx} {n : Nat} {ρ : Env Γ} {y : Int} (hy : y ≠ 0)
    {cs : List (Atom (natCtx n Γ))} {j : Nat} {d : Atom (natCtx n Γ)} (hd : cs[j]? = some d) :
    refutesN n ρ cs (unit cs.length j y) = true ↔
      admits d.rel y = true ∧ ∃ s, (splitN n ρ d.ts).rest = some s ∧
        (∀ t, t < n → 0 ≤ y * (splitN n ρ d.ts).row t) ∧ 0 < y * (s + d.k) := by
  rw [refutesN_iff]
  constructor
  · rintro ⟨A, K, h, h1, h2⟩
    obtain ⟨ha, s, hs, rfl, rfl⟩ := (combineN_unit hy hd).mp h
    exact ⟨ha, s, hs, h1, h2⟩
  · rintro ⟨ha, s, hs, h1, h2⟩
    exact ⟨_, _, (combineN_unit hy hd).mpr ⟨ha, s, hs, rfl, rfl⟩, h1, h2⟩

/-- A refutation by two atoms, the first at the head: what each contributes. -/
theorem refutesN_pair_iff {Γ : Ctx} {n : Nat} {ρ : Env Γ} {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0)
    {c : Atom (natCtx n Γ)} {cs : List (Atom (natCtx n Γ))} {j : Nat} {d : Atom (natCtx n Γ)}
    (hd : cs[j]? = some d) :
    refutesN n ρ (c :: cs) (x :: unit cs.length j y) = true ↔
      admits c.rel x = true ∧ admits d.rel y = true ∧
      ∃ r s, (splitN n ρ c.ts).rest = some r ∧ (splitN n ρ d.ts).rest = some s ∧
        (∀ t, t < n → 0 ≤ x * (splitN n ρ c.ts).row t + y * (splitN n ρ d.ts).row t) ∧
        0 < x * (r + c.k) + y * (s + d.k) := by
  rw [refutesN_iff]
  constructor
  · rintro ⟨A, K, h, h1, h2⟩
    obtain ⟨A', K', r, h', ha, hr, rfl, rfl⟩ := (combineN_cons_ne hx).mp h
    obtain ⟨hb, s, hs, rfl, rfl⟩ := (combineN_unit hy hd).mp h'
    exact ⟨ha, hb, r, s, hr, hs, h1, h2⟩
  · rintro ⟨ha, hb, r, s, hr, hs, h1, h2⟩
    exact ⟨_, _, (combineN_cons_ne hx).mpr ⟨_, _, r, (combineN_unit hy hd).mpr ⟨hb, s, hs, rfl, rfl⟩,
      ha, hr, rfl, rfl⟩, h1, h2⟩


theorem ite_succ_eq {α : Type} (k j : Nat) (a b : α) :
    (if k + 1 = j + 1 then a else b) = (if k = j then a else b) := by
  by_cases h : k = j
  · rw [ite_eq_left h, ite_eq_left (congrArg (· + 1) h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (Nat.succ.inj e))]

/-- `unit` as a map over the positions. -/
theorem unit_eq_map : ∀ (m j : Nat) (y : Int),
    unit m j y = (List.range m).map fun k => if k = j then y else 0
  | 0, _, _ => rfl
  | m + 1, 0, y => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ite_eq_left rfl]
    show y :: List.replicate m 0 = _
    congr 1
    have e : List.map ((fun k => if k = 0 then y else 0) ∘ Nat.succ) (List.range m) =
        List.map (fun _ => (0 : Int)) (List.range m) :=
      List.map_congr_left fun k _ => ite_eq_right (t := y) (Nat.succ_ne_zero k)
    rw [e, List.map_const', List.length_range]
  | m + 1, j + 1, y => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ite_eq_right (Nat.zero_ne_add_one j)]
    show 0 :: unit m j y = _
    rw [unit_eq_map m j y]
    congr 1
    exact List.map_congr_left fun k _ => (ite_succ_eq k j y 0).symm

theorem vecAt_zero_succ (m j : Nat) (x y : Int) : vecAt (m + 1) 0 (j + 1) x y = x :: unit m j y := by
  unfold vecAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, ite_eq_left rfl, unit_eq_map]
  congr 1
  exact List.map_congr_left fun k _ => by
    show (if k + 1 = 0 then x else if k + 1 = j + 1 then y else 0) = _
    rw [ite_eq_right (Nat.succ_ne_zero k), ite_succ_eq]

theorem vecAt_succ (m i j : Nat) (x y : Int) :
    vecAt (m + 1) (i + 1) (j + 1) x y = 0 :: vecAt m i j x y := by
  unfold vecAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, ite_eq_right (Nat.zero_ne_add_one i),
    ite_eq_right (Nat.zero_ne_add_one j)]
  congr 1
  exact List.map_congr_left fun k _ => by
    show (if k + 1 = i + 1 then x else if k + 1 = j + 1 then y else 0) = _
    rw [ite_succ_eq, ite_succ_eq]

theorem countP_zero_all {p : Int → Bool} : ∀ {ls : List Int}, ls.countP p = 0 → ∀ b ∈ ls, p b = false
  | [], _, _, hb => nomatch hb
  | l :: ls, h, b, hb => by
    rw [List.countP_cons] at h
    cases hp : p l with
    | true => rw [ite_eq_left hp] at h; omega
    | false =>
      rw [ite_eq_right (by rw [hp]; exact Bool.false_ne_true), Nat.add_zero] at h
      cases hb with
      | head => exact hp
      | tail _ hb => exact countP_zero_all h b hb

/-- A list with at most one non-zero entry is all zeros or a unit vector. -/
theorem support_one : ∀ {ls : List Int}, ls.countP (· != 0) ≤ 1 →
    ls = List.replicate ls.length 0 ∨ ∃ j y, j < ls.length ∧ y ≠ 0 ∧ ls = unit ls.length j y
  | [], _ => .inl rfl
  | l :: ls, h => by
    rw [List.countP_cons] at h
    by_cases hl : l = 0
    · subst hl
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      rcases support_one h with e | ⟨j, y, hj, hy, e⟩
      · exact .inl (by rw [List.length_cons, List.replicate_succ, ← e])
      · exact .inr ⟨j + 1, y, Nat.succ_lt_succ hj, hy, by
          rw [List.length_cons]; show _ = 0 :: unit ls.length j y; rw [← e]⟩
    · have hp : (l != 0) = true := bne_iff_ne.mpr hl
      rw [ite_eq_left hp] at h
      have h0 : ls.countP (· != 0) = 0 := by omega
      have e : ls = List.replicate ls.length 0 := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun b hb => ?_⟩
        have h1 := countP_zero_all h0 b hb
        exact Decidable.byContradiction fun hb0 => by rw [bne_iff_ne.mpr hb0] at h1; cases h1
      exact .inr ⟨0, l, Nat.succ_pos _, hl, by
        rw [List.length_cons]; show _ = l :: List.replicate ls.length 0; rw [← e]⟩

/-- A list with at most two non-zero entries is all zeros, a unit vector, or a pair. -/
theorem support_two : ∀ {ls : List Int}, ls.countP (· != 0) ≤ 2 →
    ls = List.replicate ls.length 0 ∨ (∃ j y, ls = unit ls.length j y) ∨
      ∃ i j x y, i < j ∧ j < ls.length ∧ x ≠ 0 ∧ y ≠ 0 ∧ ls = vecAt ls.length i j x y
  | [], _ => .inl rfl
  | l :: ls, h => by
    rw [List.countP_cons] at h
    by_cases hl : l = 0
    · subst hl
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      rcases support_two h with e | ⟨j, y, e⟩ | ⟨i, j, x, y, hij, hj, hx, hy, e⟩
      · exact .inl (by rw [List.length_cons, List.replicate_succ, ← e])
      · exact .inr (.inl ⟨j + 1, y, by
          rw [List.length_cons]; show _ = 0 :: unit ls.length j y; rw [← e]⟩)
      · exact .inr (.inr ⟨i + 1, j + 1, x, y, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj, hx, hy, by
          rw [List.length_cons, vecAt_succ, ← e]⟩)
    · have hp : (l != 0) = true := bne_iff_ne.mpr hl
      rw [ite_eq_left hp] at h
      rcases support_one (by omega : ls.countP (· != 0) ≤ 1) with e | ⟨j, y, hj, hy, e⟩
      · exact .inr (.inl ⟨0, l, by
          rw [List.length_cons]; show _ = l :: List.replicate ls.length 0; rw [← e]⟩)
      · exact .inr (.inr ⟨0, j + 1, l, y, Nat.succ_pos _, Nat.succ_lt_succ hj, hl, hy, by
          rw [List.length_cons, vecAt_zero_succ, ← e]⟩)

/-- A multiplier is its absolute value times its sign. -/
theorem mul_eq_natAbs_sgn (x u : Int) : x * u = (x.natAbs : Int) * (sgn x * u) := by
  unfold sgn
  by_cases hp : 0 < x
  · rw [ite_eq_left hp, Int.one_mul, Int.natAbs_of_nonneg (Int.le_of_lt hp)]
  · rw [ite_eq_right hp, Int.neg_one_mul, Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul_neg]

theorem natAbs_sgn_mul {x : Int} (u : Int) : (sgn x * u).natAbs = u.natAbs := by
  rw [Int.natAbs_mul]; unfold sgn; split <;> simp

theorem sgn_ne {x : Int} : sgn x ≠ 0 := by
  unfold sgn; split <;> decide

theorem sgn_mul_ne {x v : Int} (hv : 0 < v) : sgn x * v ≠ 0 := by
  unfold sgn; split
  · rw [Int.one_mul]; omega
  · rw [Int.neg_one_mul]; omega

theorem admits_sgn_mul {rel : Rel} {x v : Int} (hx : x ≠ 0) (ha : admits rel x = true) (hv : 0 ≤ v) :
    admits rel (sgn x * v) = true := by
  cases rel with
  | eq => rfl
  | le =>
    have h0 : 0 ≤ x := of_decide_eq_true ha
    have hp : 0 < x := by omega
    unfold sgn; rw [ite_eq_left hp, Int.one_mul]; exact decide_eq_true hv

theorem rowsOf_coeffs {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {j : Nat}
    {d : Atom (natCtx n Γ)} (hd : cs[j]? = some d) (dflt : Row) :
    ((rowsOf n ρ cs).getD j dflt).coeffs = (List.range n).map (splitN n ρ d.ts).row := by
  unfold rowsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hd]; rfl

theorem mem_absCoeffs {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {j k : Nat}
    {d : Atom (natCtx n Γ)} (hd : cs[j]? = some d) (dflt : Row) (hk : k < n) :
    (((splitN n ρ d.ts).row k).natAbs : Int) ∈
      ((rowsOf n ρ cs).getD j dflt).coeffs.map fun c => (c.natAbs : Int) := by
  rw [rowsOf_coeffs hd, List.map_map]
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

theorem combineN_length {Γ : Ctx} {n : Nat} {ρ : Env Γ} :
    ∀ {cs : List (Atom (natCtx n Γ))} {ls : List Int} {p : (Nat → Int) × Int},
      combineN n ρ cs ls = some p → ls.length = cs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | c :: cs, l :: ls, p, h => by
    unfold combineN at h
    cases hc : combineN n ρ cs ls with
    | none => rw [hc] at h; cases h
    | some q => simp only [List.length_cons, combineN_length hc]

/-- A refutation has one multiplier per atom. -/
theorem refutesN_length {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))}
    {ls : List Int} (h : refutesN n ρ cs ls = true) : ls.length = cs.length := by
  obtain ⟨A, K, hc, -⟩ := refutesN_iff.mp h
  exact combineN_length hc

/-- The default row `pairProposer` reads past the end. -/
def row0 : Row := ⟨[], none, .le⟩

/-- **Two used atoms reduce to a candidate of `pairProposer`** (the step of T10). -/
theorem refutesN_pair_cand {Γ : Ctx} {n : Nat} {ρ : Env Γ} {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ {cs : List (Atom (natCtx n Γ))} {i j : Nat}, i < j → j < cs.length →
      refutesN n ρ cs (vecAt cs.length i j x y) = true →
      refutesN n ρ cs (unit cs.length i (sgn x)) = true ∨
      refutesN n ρ cs (unit cs.length j (sgn y)) = true ∨
      ∃ v w, v ∈ ((rowsOf n ρ cs).getD j row0).coeffs.map (fun c => (c.natAbs : Int)) ∧
        w ∈ ((rowsOf n ρ cs).getD i row0).coeffs.map (fun c => (c.natAbs : Int)) ∧
        refutesN n ρ cs (vecAt cs.length i j (sgn x * v) (sgn y * w)) = true
  | [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, 0, hij, _, _ => absurd hij (Nat.not_lt_zero _)
  | c :: cs, i + 1, j + 1, hij, hj, h => by
    have hj' : j < cs.length := Nat.lt_of_succ_lt_succ hj
    rw [List.length_cons, vecAt_succ, refutesN_skip] at h
    rcases refutesN_pair_cand hx hy (Nat.lt_of_succ_lt_succ hij) hj' h with h1 | h2 | ⟨v, w, hv, hw, h3⟩
    · refine .inl ?_
      show refutesN n ρ (c :: cs) (0 :: unit cs.length i (sgn x)) = true
      rw [refutesN_skip]; exact h1
    · refine .inr (.inl ?_)
      show refutesN n ρ (c :: cs) (0 :: unit cs.length j (sgn y)) = true
      rw [refutesN_skip]; exact h2
    · refine .inr (.inr ⟨v, w, hv, hw, ?_⟩)
      rw [List.length_cons, vecAt_succ, refutesN_skip]; exact h3
  | c :: cs, 0, j + 1, _, hj, h => by
    have hj' : j < cs.length := Nat.lt_of_succ_lt_succ hj
    have hd : cs[j]? = some cs[j] := List.getElem?_eq_getElem hj'
    have hd' : (c :: cs)[j + 1]? = some cs[j] := hd
    have hc' : (c :: cs)[0]? = some c := rfl
    generalize cs[j] = d at hd hd'
    rw [List.length_cons, vecAt_zero_succ, refutesN_pair_iff hx hy hd] at h
    obtain ⟨ha, hb, r, s, hr, hs, H, HK⟩ := h
    -- the pure two-row problem, with the multipliers made positive
    have H' : ∀ t, t < n → 0 ≤ (x.natAbs : Int) * (sgn x * (splitN n ρ c.ts).row t) +
        (y.natAbs : Int) * (sgn y * (splitN n ρ d.ts).row t) := fun t ht => by
      rw [← mul_eq_natAbs_sgn x, ← mul_eq_natAbs_sgn y]; exact H t ht
    have HK' : 0 < (x.natAbs : Int) * (sgn x * (r + c.k)) + (y.natAbs : Int) * (sgn y * (s + d.k)) := by
      rw [← mul_eq_natAbs_sgn x, ← mul_eq_natAbs_sgn y]; exact HK
    have hP : 0 < (x.natAbs : Int) := by omega
    have hQ : 0 < (y.natAbs : Int) := by omega
    rcases two_rows hP hQ H' HK' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, hbk, hak, Ht, HK''⟩
    · exact .inl ((refutesN_unit_iff (cs := c :: cs) sgn_ne hc').mpr
        ⟨admits_sgn hx ha, r, hr, h1, h2⟩)
    · exact .inr (.inl ((refutesN_unit_iff (cs := c :: cs) sgn_ne hd').mpr
        ⟨admits_sgn hy hb, s, hs, h1, h2⟩))
    · rw [natAbs_sgn_mul] at hbk Ht HK''
      rw [natAbs_sgn_mul] at hak Ht HK''
      refine .inr (.inr ⟨_, _, mem_absCoeffs hd' row0 hk, mem_absCoeffs hc' row0 hk, ?_⟩)
      rw [List.length_cons, vecAt_zero_succ, refutesN_pair_iff (sgn_mul_ne (by omega)) (sgn_mul_ne (by omega)) hd]
      refine ⟨admits_sgn_mul hx ha (by omega), admits_sgn_mul hy hb (by omega), r, s, hr, hs,
        fun t ht => ?_, ?_⟩
      · have := Ht t ht
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at this ⊢
        exact this
      · simp only [Int.mul_assoc, Int.mul_comm] at HK'' ⊢
        exact HK''

/-- **B3 (T10): the proposer of pairs is exact for refutations supported on at most two atoms**,
over any number of unknowns. If some multiplier list with at most two non-zero entries refutes the
leading atoms, the search finds a refutation (perhaps another one). -/
theorem findRefutN_support2 {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))}
    {ls : List Int} (h : refutesN n ρ cs ls = true) (hs : ls.countP (· != 0) ≤ 2) :
    (findRefutN pairProposer n ρ cs).isSome := by
  have hlen := refutesN_length h
  have hrl : (rowsOf n ρ cs).length = cs.length := List.length_map ..
  rcases support_two hs with e | ⟨i, l, e⟩ | ⟨i, j, x, y, hij, hj, hx, hy, e⟩
  · rw [e, hlen, refutesN_zeros] at h; cases h
  · rw [e, hlen] at h; exact findRefutN_exact h
  · rw [e, hlen] at h
    rw [hlen] at hj
    rcases refutesN_pair_cand hx hy hij hj h with h1 | h2 | ⟨v, w, hv, hw, h3⟩
    · exact findRefutN_exact h1
    · exact findRefutN_exact h2
    · apply firstOk_isSome _ h3
      show _ ∈ pairProposer n (rowsOf n ρ cs)
      unfold pairProposer
      dsimp only
      rw [hrl]
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_trans hij hj), ?_⟩
      refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [ite_eq_left hij]
      refine List.mem_flatMap.mpr ⟨v, .tail _ hv, ?_⟩
      refine List.mem_flatMap.mpr ⟨w, .tail _ hw, ?_⟩
      unfold sgn
      split <;> split <;> simp [Int.one_mul, Int.neg_one_mul]

end Cleap.Bridge.AbsCases
