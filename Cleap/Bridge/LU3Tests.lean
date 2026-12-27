import Cleap.Bridge.LU3Client

/-!
# Cleap.Bridge.LU3Tests: the desk's answers, and that 24 requests find every other plan (step LU3)

doc/reports/REPORT-LU3.md. `scripts/lu3/check.py` asks many more questions and compares each answer with a count of all plans that doesn't use Lean. Here a few are pinned.
-/

open Cleap.Bridge.LU3Client
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.LU3Tests

/-! ## A plan is another one just if one of the 24 desks has it -/

/-- `q` keeps to the least and the most of each hour count. These are all that `less?` and `more` change. -/
def Within (d : Desk) (q : Hours) : Prop := ∀ i < 12, d.least.at i ≤ q.at i ∧ q.at i ≤ d.most.at i

theorem at_ofFn (f : Nat → Nat) : ∀ i < 12, (Hours.ofFn f).at i = f i
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
  | n + 12, h => absurd h (by omega)

theorem ext_at {p q : Hours} (h : ∀ i < 12, q.at i = p.at i) : q = p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := p
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := q
  exact Hours.mk.injEq .. ▸ ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega)⟩

/-- **Another plan has an hour less or an hour more somewhere.** -/
theorem ne_iff (p q : Hours) : q ≠ p ↔ ∃ i < 12, q.at i < p.at i ∨ p.at i < q.at i := by
  constructor
  · intro h
    refine Decidable.byContradiction fun none => h (ext_at fun i hi => ?_)
    have : ¬(q.at i < p.at i ∨ p.at i < q.at i) := fun one => none ⟨i, hi, one⟩
    omega
  · rintro ⟨i, _, one⟩ rfl
    omega

theorem less_within {d e : Desk} {p : Hours} {i : Nat} (hi : i < 12) (h : d.less? p i = some e) (q : Hours) :
    Within e q ↔ Within d q ∧ q.at i < p.at i := by
  unfold Desk.less? at h
  split at h
  · cases h
  · cases h
    constructor
    · intro w
      have at' := w i hi
      simp only [at_ofFn _ i hi, ite_true] at at'
      refine ⟨fun j hj => ?_, by omega⟩
      have := w j hj
      simp only [at_ofFn _ j hj] at this
      split at this <;> exact ⟨by omega, by omega⟩
    · rintro ⟨w, less⟩ j hj
      have := w j hj
      simp only [at_ofFn _ j hj]
      split
      · subst j; exact ⟨by omega, by omega⟩
      · exact this

/-- Where `less?` gives no desk, no plan has less. -/
theorem less_none {d : Desk} {p : Hours} {i : Nat} (h : d.less? p i = none) (q : Hours) : ¬q.at i < p.at i := by
  unfold Desk.less? at h
  split at h
  · omega
  · cases h

theorem more_within (d : Desk) (p : Hours) {i : Nat} (hi : i < 12) (q : Hours) : Within (d.more p i) q ↔ Within d q ∧ p.at i < q.at i := by
  constructor
  · intro w
    have at' := w i hi
    simp only [Desk.more, at_ofFn _ i hi, ite_true] at at'
    refine ⟨fun j hj => ?_, by omega⟩
    have := w j hj
    simp only [Desk.more, at_ofFn _ j hj] at this
    split at this <;> exact ⟨by omega, by omega⟩
  · rintro ⟨w, more⟩ j hj
    have := w j hj
    simp only [Desk.more, at_ofFn _ j hj]
    split
    · subst j; exact ⟨by omega, by omega⟩
    · exact this

/-- **The 24 desks together have the plans of `d` other than `p`, and no more.** -/
theorem another (d : Desk) (p q : Hours) :
    (Within d q ∧ q ≠ p) ↔ ∃ i < 12, (∃ e, d.less? p i = some e ∧ Within e q) ∨ Within (d.more p i) q := by
  rw [ne_iff]
  constructor
  · rintro ⟨w, i, hi, less | more⟩
    · match h : d.less? p i with
      | none => exact absurd less (less_none h q)
      | some e => exact ⟨i, hi, .inl ⟨e, h, (less_within hi h q).mpr ⟨w, less⟩⟩⟩
    · exact ⟨i, hi, .inr ((more_within d p hi q).mpr ⟨w, more⟩)⟩
  · rintro ⟨i, hi, ⟨e, h, w⟩ | w⟩
    · have := (less_within hi h q).mp w; exact ⟨this.1, i, hi, .inl this.2⟩
    · have := (more_within d p hi q).mp w; exact ⟨this.1, i, hi, .inr this.2⟩

/-- info: 'Cleap.Bridge.LU3Tests.another' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms another

/-! ## The base, and two of the changes that were kept back -/

/--
info: has a result: 1, with aMon = 1, aTue = 3, aWed = 1, aThu = 1, bMon = 3, bTue = 0, bWed = 3, bThu = 2, cMon = 2, cTue = 1, cWed = 3 and cThu = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find base.plan

/-! **Ben away on Thursday**: four guards, all about Thursday. -/

/--
info: no result at this input, since these can't hold together:
  guard 8: aThu ≤ 2
  guard 16: bThu ≤ 0
  guard 24: cThu ≤ 2
  guard 28: 5 ≤ aThu + bThu + cThu
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find { base with most.bThu := 0 }.plan

/-! **Monday needs 9**: more hours than the budget pays for, once Ben and Cyn have no more to give. The reply doesn't say that 25 needed hours cost at least 59. -/

/--
info: no result at this input, since these can't hold together:
  guard 25: 9 ≤ aMon + bMon + cMon
  guard 26: 4 ≤ aTue + bTue + cTue
  guard 27: 7 ≤ aWed + bWed + cWed
  guard 28: 5 ≤ aThu + bThu + cThu
  guard 30: bMon + bTue + bWed + bThu ≤ 8
  guard 31: cMon + cTue + cWed + cThu ≤ 8
  guard 32: 3·aMon + 3·aTue + 3·aWed + 3·aThu + 2·bMon + 2·bTue + 2·bWed + 2·bThu + 2·cMon + 2·cTue + 2·cWed + 2·cThu ≤ 52
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find { base with needMon := 9 }.plan

/-! ## Values, and a plan with less for Ada on Monday than the one shown -/

/--
info: this value is excluded, since these can't hold together:
  guard 10: bMon ≤ 3
  guard 18: cMon ≤ 2
  guard 25: 6 ≤ aMon + bMon + cMon
  the requested value: aMon ≤ 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find base.adaMonday 0
/--
info: has a result: 2, with aMon = 2, aTue = 3, aWed = 1, aThu = 0, bMon = 2, bTue = 0, bWed = 3, bThu = 3, cMon = 2, cTue = 1, cWed = 3 and cThu = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find base.adaMonday 2

def shown : Hours := ⟨1, 3, 1, 1, 3, 0, 3, 2, 2, 1, 3, 2⟩
/--
info: no result at this input, since these can't hold together:
  guard 2: aMon ≤ 0
  guard 10: bMon ≤ 3
  guard 18: cMon ≤ 2
  guard 25: 6 ≤ aMon + bMon + cMon
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find ((base.less? shown 0).getD base).plan
/--
info: has a result: 2, with aMon = 2, aTue = 3, aWed = 1, aThu = 0, bMon = 2, bTue = 0, bWed = 3, bThu = 3, cMon = 2, cTue = 1, cWed = 3 and cThu = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (base.more shown 0).plan

/-! ## A table without the rule for guards that clash: `#logic_neg_find` doesn't need it -/

/--
info: no result at this input, since these can't hold together:
  guard 4: aTue ≤ 3
  guard 12: bTue ≤ 0
  guard 20: cTue ≤ 0
  guard 26: 4 ≤ aTue + bTue + cTue
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find { base with most.cTue := 0 }.bare

end Cleap.Bridge.LU3Tests
