import Cleap.Bridge.NEG3Complement
import Cleap.Bridge.LinBounds

/-!
# Cleap.Bridge.NEG4Atom: from the runtime atom to the bounds procedure (step NEG4, NEG4.5)

doc/TASK-NEG4.md N10, B6, T7; doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md (its section on NEG3).

NEG3's checked procedure `Lin.compl` complements unary natural-number bounds (`x ≤ c`, `x ≥ c`).
The runtime's atom is `LinAtom`: `Σ c · x + k ≤ 0` or `= 0` over IDs, with integer coefficients and
constant, true when every referenced ID decodes as a natural number and the relation holds
(`LinAtom.truth`, K3). Before `Lin.compl` certifies an answer about a runtime atom, the atom is
translated, with its meaning kept:

* **The translation** `toLin x a`: an atom whose terms all refer to the one ID `x`, with a nonzero
  summed coefficient `c` and constant `k`, becomes a bound on the natural number `n` that `x`
  decodes to. For `≤`: `c · n + k ≤ 0` is `n ≤ ⌊-k / c⌋` for `c > 0` and `-k ≥ 0`, *false* for
  `c > 0` and `k > 0` (the naive `x ≤ -1` would leave the naturals), and `n ≥ ⌈k / -c⌉` for `c < 0`
  (`n ≥ 0` when `k ≤ 0`). For `=` (step A1, L9): `c · n + k = 0` is the singleton `-k / c` where
  `c` divides `-k` and the quotient is a natural number, and *false* otherwise. Everything else is
  refused by name (`Refusal`): another ID (a non-numeral operand) and a zero coefficient.
* **B6, the lemma** (`toLin_truth`): on the translated fragment the atom is true at `σ` exactly
  when `x` decodes to a natural number satisfying the bound. Both directions; the natural-number
  domain is part of the statement (the decoded `n` is a `Nat`, and a non-decoding ID makes both
  sides false). The bound reads NEG3's `xAt` where the root decodes (`toLin_truth_xAt`).
* **Every bound but a proper interval is reached** (`toLin_ofLin`): a proper interval is two atoms.
* **L10 (step A1).** The decoding premise stays on every case: cancellation (a summed coefficient)
  is applied only to terms over the root, whose read is demanded on both sides of `toLin_truth`, and
  a term over another ID is refused, never cancelled.
-/

open KicsLean (Valuation ID GTerm LinAtom LinRel)
open Cleap.Bridge.NEG3Complement (Lin natOf xAt)

namespace Cleap.Bridge.NEG4Atom

-- `Refusal`, `boundOf`, `boundEq` and their arithmetic are in the library module
-- `Cleap.Bridge.LinBounds` (step R2.6), under this namespace.

/-- The summed coefficient of `x` over the terms; refused at the first term over another ID. -/
def coeffSum (x : ID) : List (ID × Int) → Except Refusal Int
  | [] => .ok 0
  | (y, c) :: ts => if y = x then (coeffSum x ts).map (c + ·) else .error (.otherId y)

/-- The bound for an atom's relation. -/
def boundRel : LinRel → Int → Int → Except Refusal Lin
  | .le => boundOf
  | .eq => boundEq

/-- **The translation** of a runtime atom over the root ID `x` to a unary bound (N10; step A1, L9
for equalities). -/
def toLin (x : ID) (a : LinAtom) : Except Refusal Lin :=
  (coeffSum x a.terms).bind fun c => boundRel a.rel c a.const

/-! ## The expression over one ID -/

theorem sumRead_of_coeffSum {x : ID} {read : ID → Option Nat} {n : Nat} (hx : read x = some n) :
    ∀ {ts : List (ID × Int)} {c : Int}, coeffSum x ts = .ok c →
      LinAtom.sumRead read ts = some (c * n)
  | [], c, h => by
    cases h
    show some 0 = some (0 * (n : Int)); rw [Int.zero_mul]
  | (y, c') :: ts, c, h => by
    unfold coeffSum at h
    by_cases hy : y = x
    · subst hy
      rw [ite_eq_left rfl] at h
      cases hts : coeffSum y ts with
      | error e => rw [hts] at h; cases h
      | ok d =>
        rw [hts] at h; cases h
        show (match read y, LinAtom.sumRead read ts with
          | some n, some s => some (c' * n + s) | _, _ => none) = _
        rw [hx, sumRead_of_coeffSum hx hts, Int.add_mul]
    · rw [ite_eq_right hy] at h; cases h

theorem sumRead_none {x : ID} {read : ID → Option Nat} (hx : read x = none) :
    ∀ {ts : List (ID × Int)} {c : Int}, ts ≠ [] → coeffSum x ts = .ok c →
      LinAtom.sumRead read ts = none
  | [], _, hne, _ => absurd rfl hne
  | (y, c') :: ts, c, _, h => by
    unfold coeffSum at h
    by_cases hy : y = x
    · subst hy
      show (match read y, LinAtom.sumRead read ts with
        | some n, some s => some (c' * n + s) | _, _ => none) = none
      rw [hx]
    · rw [ite_eq_right hy] at h; cases h

theorem coeffSum_nil_ne {x : ID} {ts : List (ID × Int)} {c : Int} (h : coeffSum x ts = .ok c)
    (hc : c ≠ 0) : ts ≠ [] := by
  rintro rfl; cases h; exact hc rfl

/-- The relation's test, as the bound (`≤` and `=`). -/
theorem boundRel_holds {r : LinRel} {c k : Int} {b : Lin} (h : boundRel r c k = .ok b) (n : Nat) :
    LinAtom.relHolds r (c * n + k) = true ↔ b.holds n := by
  cases r with
  | le =>
    show decide (c * n + k ≤ 0) = true ↔ _
    rw [decide_eq_true_iff]; exact boundOf_holds h n
  | eq =>
    show decide (c * n + k = 0) = true ↔ _
    rw [decide_eq_true_iff]; exact boundEq_holds h n

theorem boundRel_ne {r : LinRel} {c k : Int} {b : Lin} (h : boundRel r c k = .ok b) : c ≠ 0 := by
  rintro rfl; cases r <;> cases h

/-! ## B6: the meaning is kept (N10) -/

/-- **B6.** On the translated fragment, the runtime atom is true at `σ` exactly when the root ID
decodes to a natural number that satisfies the bound. Both directions; a root that does not decode
makes both sides false, so the natural-number domain is kept. -/
theorem toLin_truth {x : ID} {a : LinAtom} {b : Lin} (h : toLin x a = .ok b) (σ : Valuation) :
    a.truth σ = true ↔ ∃ n, KicsLean.N.L.decode (σ x) = some n ∧ b.holds n := by
  unfold toLin at h
  cases hc : coeffSum x a.terms with
  | error e => rw [hc] at h; cases h
  | ok c =>
    rw [hc] at h
    have hb : boundRel a.rel c a.const = .ok b := h
    show (match LinAtom.sumRead (fun y => KicsLean.N.L.decode (σ y)) a.terms with
      | some s => LinAtom.relHolds a.rel (s + a.const) | none => false) = true ↔ _
    cases hx : KicsLean.N.L.decode (σ x) with
    | none =>
      rw [sumRead_none (read := fun y => KicsLean.N.L.decode (σ y)) hx
        (coeffSum_nil_ne hc (boundRel_ne hb)) hc]
      exact ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩
    | some n =>
      rw [sumRead_of_coeffSum (read := fun y => KicsLean.N.L.decode (σ y)) hx hc]
      show LinAtom.relHolds a.rel (c * n + a.const) = true ↔ _
      rw [boundRel_holds hb n]
      exact ⟨fun h => ⟨n, rfl, h⟩, fun ⟨_, he, h⟩ => Option.some.inj he ▸ h⟩

/-- The count of NEG3's `natOf` agrees with the decoder where the decoder succeeds. -/
theorem natOf_of_decode : ∀ {g : GTerm} {n : Nat}, KicsLean.N.L.decode g = some n → natOf g = n
  | .app 0 [], n, h => by cases h; rfl
  | .app 1 [g], n, h => by
    cases hg : KicsLean.N.L.decode g with
    | none =>
      have : KicsLean.N.L.decode (.app 1 [g]) = (KicsLean.N.L.decode g).map (· + 1) := rfl
      rw [this, hg] at h; cases h
    | some m =>
      have : KicsLean.N.L.decode (.app 1 [g]) = (KicsLean.N.L.decode g).map (· + 1) := rfl
      rw [this, hg] at h; cases h
      exact congrArg (· + 1) (natOf_of_decode hg)

/-- **B6, at NEG3's reading of the root**: where the root decodes, the runtime atom's truth is the
bound at `xAt`, the number `atomSpec` reads. -/
theorem toLin_truth_xAt {p : List Nat} {a : LinAtom} {b : Lin} (h : toLin (.prog p) a = .ok b)
    {σ : Valuation} {n : Nat} (hd : KicsLean.N.L.decode (σ (.prog p)) = some n) :
    a.truth σ = true ↔ b.holds (xAt p σ) := by
  rw [toLin_truth h σ, show xAt p σ = n from natOf_of_decode hd]
  exact ⟨fun ⟨_, he, hb⟩ => (Option.some.inj (hd.symm.trans he)) ▸ hb, fun hb => ⟨n, hd, hb⟩⟩

/-! ## Refusals and reach -/

/-- The runtime atom of a bound: `x - c ≤ 0` for `x ≤ c`, `-x + c ≤ 0` for `x ≥ c`, `x + 1 ≤ 0` for
false, `x - c = 0` for the singleton `c`; a proper interval is two atoms (`none`). -/
def ofLin (x : ID) : Lin → Option LinAtom
  | .le c => some ⟨[(x, 1)], -(c : Int), .le⟩
  | .ge c => some ⟨[(x, -1)], (c : Int), .le⟩
  | .ff => some ⟨[(x, 1)], 1, .le⟩
  | .iv lo hi => if lo = hi then some ⟨[(x, 1)], -(lo : Int), .eq⟩ else none

/-- **Every bound is reached**: the translation of a bound's runtime atom is that bound. -/
theorem toLin_ofLin (x : ID) : ∀ {b : Lin} {a : LinAtom}, ofLin x b = some a → toLin x a = .ok b
  | .le 0, _, h => by cases h; simp only [toLin, coeffSum]; rfl
  | .le (c + 1), _, h => by
    cases h
    simp only [toLin, coeffSum]
    show Except.ok (Lin.le ((c + 1) / 1)) = _
    rw [Nat.div_one]
  | .ge 0, _, h => by cases h; simp only [toLin, coeffSum]; rfl
  | .ge (c + 1), _, h => by
    cases h
    simp only [toLin, coeffSum]
    show Except.ok (Lin.ge ((c + 1 + 0) / (0 + 1))) = _
    rw [Nat.add_zero, Nat.zero_add, Nat.div_one]
  | .ff, _, h => by cases h; simp only [toLin, coeffSum]; rfl
  | .iv lo hi, a, h => by
    change (if lo = hi then some _ else none) = some a at h
    split at h
    · rename_i hlo
      cases h; subst hlo
      cases lo with
      | zero => simp only [toLin, coeffSum]; rfl
      | succ l =>
        simp only [toLin, coeffSum]
        show Except.ok (divSingleton 1 (l + 1)) = _
        unfold divSingleton
        rw [Nat.mod_one, ite_eq_left rfl, Nat.div_one]
    · cases h

/-! ## Axioms (acceptance 1: no classical axiom in B6) -/

/-- info: 'Cleap.Bridge.NEG4Atom.toLin_truth' depends on axioms: [propext] -/
#guard_msgs in #print axioms toLin_truth

end Cleap.Bridge.NEG4Atom
