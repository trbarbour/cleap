import KicsLean.Core
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.LinBounds: unary bounds on natural numbers, their complement, and the bound of a linear relation (step R2.6)

doc/TASK-R2.md R2.6, acceptance criterion 1. The bounds procedure that step A1's rules of absence use
(`Cleap/Bridge/AbsRules.lean`) was defined in two example modules, the tests of step NEG3
(`Lin`, `Lin.compl`) and NEG4's translation of the runtime atom (`boundOf`, `boundEq`). Step R2
promotes the rules to the reusable bridge, so their bounds come here, unchanged: the declarations
keep their names (namespaces `Cleap.Bridge.NEG3Complement` and `Cleap.Bridge.NEG4Atom`), and the two
example modules import this one.

* **`Lin`**: `x ≤ c`, `x ≥ c`, *false*, and the interval `lo ≤ x ≤ hi`; `Lin.compl` its checked
  complement, as alternatives (`Lin.compl_spec`, both directions).
* **`boundOf`, `boundEq`**: the bound of `c · n + k ≤ 0` and of `c · n + k = 0` on natural numbers
  `n`, refused by name for a zero coefficient (`Refusal`); their arithmetic (`boundOf_holds`,
  `boundEq_holds`), both directions.
-/

namespace Cleap.Bridge.NEG3Complement

/-! ## NEG3.5: a linear atom and its checked complement (E3, E4) -/

/-- A linear atom over one number: `x ≤ c`, `x ≥ c`, and (step A1, L8) *false* and the interval
`lo ≤ x ≤ hi`. *True* is the whole natural domain, `x ≥ 0`. -/
inductive Lin where
  | le (c : Nat)
  | ge (c : Nat)
  /-- No number (step A1, L8). -/
  | ff
  /-- `lo ≤ x ≤ hi` (step A1, L8); a singleton when `lo = hi`, empty when `hi < lo`. -/
  | iv (lo hi : Nat)
  deriving DecidableEq, Repr

def Lin.holds : Lin → Nat → Prop
  | .le c, n => n ≤ c
  | .ge c, n => c ≤ n
  | .ff, _ => False
  | .iv lo hi, n => lo ≤ n ∧ n ≤ hi

instance (a : Lin) (n : Nat) : Decidable (a.holds n) := by
  cases a <;> unfold Lin.holds <;> infer_instance

/-- **The checked procedure**: the complement of an atom, as a list of alternatives, any of which
may hold; `[]` when the atom always holds (`x ≥ 0`). The complement of an interval that doesn't
start at zero has two alternatives (step A1, L8). -/
def Lin.compl : Lin → List Lin
  | .le c => [.ge (c + 1)]
  | .ge 0 => []
  | .ge (c + 1) => [.le c]
  | .ff => [.ge 0]
  | .iv 0 hi => [.ge (hi + 1)]
  | .iv (lo + 1) hi => [.le lo, .ge (hi + 1)]

/-- Membership in a singleton, by the constructors (no `propext`). -/
theorem Lin.mem_single {b x : Lin} (h : b ∈ [x]) : b = x := by
  cases h with
  | head => rfl
  | tail _ h => nomatch h

theorem Lin.not_le_iff {m n : Nat} : ¬ m ≤ n ↔ n + 1 ≤ m :=
  ⟨fun h => Nat.not_le.mp h, fun h => Nat.not_le.mpr h⟩

/-- The procedure is correct: one of its alternatives holds exactly where the given atom fails. -/
theorem Lin.compl_spec : ∀ (a : Lin) (n : Nat), (∃ b, b ∈ a.compl ∧ b.holds n) ↔ ¬ a.holds n
  | .le c, n => by
    show (∃ b, b ∈ [Lin.ge (c + 1)] ∧ b.holds n) ↔ ¬ n ≤ c
    exact ⟨fun ⟨_, hb, h⟩ => by cases Lin.mem_single hb; exact Lin.not_le_iff.mpr h,
      fun h => ⟨_, .head _, Lin.not_le_iff.mp h⟩⟩
  | .ge 0, n => ⟨(fun ⟨_, hb, _⟩ => nomatch hb), fun h => absurd (Nat.zero_le n) h⟩
  | .ge (c + 1), n => by
    show (∃ b, b ∈ [Lin.le c] ∧ b.holds n) ↔ ¬ c + 1 ≤ n
    exact ⟨fun ⟨_, hb, h⟩ => by
        cases Lin.mem_single hb; exact Lin.not_le_iff.mpr (Nat.succ_le_succ h),
      fun h => ⟨_, .head _, Nat.le_of_succ_le_succ (Lin.not_le_iff.mp h)⟩⟩
  | .ff, n => ⟨fun _ h => h, fun _ => ⟨_, .head _, Nat.zero_le n⟩⟩
  | .iv 0 hi, n => by
    show (∃ b, b ∈ [Lin.ge (hi + 1)] ∧ b.holds n) ↔ ¬ (0 ≤ n ∧ n ≤ hi)
    constructor
    · rintro ⟨_, hb, h⟩ ⟨-, h'⟩
      cases Lin.mem_single hb
      exact Lin.not_le_iff.mpr h h'
    · intro h
      exact ⟨_, .head _, Lin.not_le_iff.mp fun h' => h ⟨Nat.zero_le n, h'⟩⟩
  | .iv (lo + 1) hi, n => by
    show (∃ b, b ∈ [Lin.le lo, Lin.ge (hi + 1)] ∧ b.holds n) ↔ ¬ (lo + 1 ≤ n ∧ n ≤ hi)
    constructor
    · rintro ⟨b, hb, h⟩ ⟨h₁, h₂⟩
      cases hb with
      | head => exact Lin.not_le_iff.mpr (Nat.succ_le_succ h) h₁
      | tail _ hb =>
        cases Lin.mem_single hb
        exact Lin.not_le_iff.mpr h h₂
    · intro h
      match Nat.decLe (lo + 1) n with
      | isTrue h₁ =>
        exact ⟨_, .tail _ (.head _),
          Lin.not_le_iff.mp fun h₂ => h ⟨h₁, h₂⟩⟩
      | isFalse h₁ =>
        exact ⟨_, .head _, Nat.le_of_succ_le_succ (Lin.not_le_iff.mp h₁)⟩

/-- An atom with no alternative in its complement always holds. -/
theorem Lin.compl_nil {a : Lin} (h : a.compl = []) (n : Nat) : a.holds n := by
  match a, h with
  | .ge 0, _ => exact Nat.zero_le n
  | .le _, h | .ge (_ + 1), h | .ff, h | .iv 0 _, h | .iv (_ + 1) _, h => cases h

/-- The declared negative evidence of an atom: an alternative of its complement holds. -/
def Lin.negHolds (a : Lin) (n : Nat) : Prop := ∃ b, b ∈ a.compl ∧ b.holds n

theorem Lin.negHolds_iff (a : Lin) (n : Nat) : a.negHolds n ↔ ¬ a.holds n := Lin.compl_spec a n

end Cleap.Bridge.NEG3Complement

open KicsLean (ID)
open Cleap.Bridge.NEG3Complement (Lin)

namespace Cleap.Bridge.NEG4Atom

/-- Why an atom is refused by the translation (N10): named, never silent. -/
inductive Refusal where
  /-- A term over an ID other than the root's: an operand that is not a numeral times the root. -/
  | otherId (y : ID)
  /-- The summed coefficient of the root is zero: a constant atom, not a bound. -/
  | constant
  /-- (Step A1, source atoms) the atom doesn't read the bound variable. -/
  | noRoot
  deriving DecidableEq, Repr

/-- The bound for `c · n + k ≤ 0` with `c ≠ 0`, on natural numbers `n`. -/
def boundOf : Int → Int → Except Refusal Lin
  | .ofNat 0, _ => .error .constant
  | .ofNat (_ + 1), .ofNat 0 => .ok (.le 0)
  | .ofNat (_ + 1), .ofNat (_ + 1) => .ok .ff
  | .ofNat (m + 1), .negSucc j => .ok (.le ((j + 1) / (m + 1)))
  | .negSucc m, .ofNat j => .ok (.ge ((j + m) / (m + 1)))
  | .negSucc _, .negSucc _ => .ok (.ge 0)

/-- The singleton `t / d` where `d` divides `t`, else false (step A1, L9). -/
def divSingleton (d t : Nat) : Lin :=
  if t % d = 0 then .iv (t / d) (t / d) else .ff

/-- The bound for `c · n + k = 0` with `c ≠ 0`, on natural numbers `n` (step A1, L9): a singleton
or false. -/
def boundEq : Int → Int → Except Refusal Lin
  | .ofNat 0, _ => .error .constant
  | .ofNat (_ + 1), .ofNat 0 => .ok (.iv 0 0)
  | .ofNat (_ + 1), .ofNat (_ + 1) => .ok .ff
  | .ofNat (m + 1), .negSucc j => .ok (divSingleton (m + 1) (j + 1))
  | .negSucc m, .ofNat j => .ok (divSingleton (m + 1) j)
  | .negSucc _, .negSucc _ => .ok .ff

/-! ## The bound, on natural numbers -/

theorem boundOf_ne {c k : Int} {b : Lin} (h : boundOf c k = .ok b) : c ≠ 0 := by
  rintro rfl; cases h

theorem ofNat_le {a b : Nat} : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := Int.ofNat_le

theorem sub_nonpos_iff {a b : Int} : a - b ≤ 0 ↔ a ≤ b :=
  ⟨Int.le_of_sub_nonpos, Int.sub_nonpos_of_le⟩

/-- **The arithmetic of the bound**, by cases on the signs, in `Nat` after the cast. -/
theorem boundOf_holds : ∀ {c k : Int} {b : Lin}, boundOf c k = .ok b →
    ∀ n : Nat, (c * n + k ≤ 0 ↔ b.holds n)
  | .ofNat 0, _, _, h, _ => by cases h
  | .ofNat (m + 1), .ofNat 0, b, h, n => by
    cases h
    show (Int.ofNat (m + 1) * n + Int.ofNat 0 ≤ 0) ↔ n ≤ 0
    rw [show Int.ofNat (m + 1) * n + Int.ofNat 0 = Int.ofNat ((m + 1) * n) from rfl,
      show (0 : Int) = Int.ofNat 0 from rfl, ofNat_le, Nat.le_zero, Nat.le_zero,
      Nat.mul_eq_zero]
    exact ⟨fun h => h.resolve_left (Nat.succ_ne_zero m), Or.inr⟩
  | .ofNat (m + 1), .ofNat (j + 1), b, h, n => by
    cases h
    show (Int.ofNat ((m + 1) * n + (j + 1)) ≤ Int.ofNat 0) ↔ False
    exact ⟨fun h => Nat.succ_ne_zero j (Nat.add_eq_zero_iff.mp (Nat.le_zero.mp (ofNat_le.mp h))).2,
      False.elim⟩
  | .ofNat (m + 1), .negSucc j, b, h, n => by
    cases h
    show (Int.ofNat (m + 1) * n + Int.negSucc j ≤ 0) ↔ n ≤ (j + 1) / (m + 1)
    rw [Int.negSucc_eq, ← Int.sub_eq_add_neg, sub_nonpos_iff,
      show Int.ofNat (m + 1) * n = Int.ofNat ((m + 1) * n) from rfl,
      show ((j : Int) + 1) = Int.ofNat (j + 1) from rfl, ofNat_le,
      Nat.le_div_iff_mul_le (Nat.succ_pos m), Nat.mul_comm]
  | .negSucc m, .ofNat j, b, h, n => by
    cases h
    show (Int.negSucc m * n + Int.ofNat j ≤ 0) ↔ (j + m) / (m + 1) ≤ n
    rw [Int.add_comm, Int.negSucc_eq, Int.neg_mul, ← Int.sub_eq_add_neg, sub_nonpos_iff,
      show ((m : Int) + 1) * n = Int.ofNat ((m + 1) * n) from rfl, ofNat_le]
    -- `j ≤ (m+1) n ↔ ⌈j / (m+1)⌉ ≤ n`, with the ceiling `(j + m) / (m + 1)`.
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos m)]
    show j ≤ (m + 1) * n ↔ j + m ≤ (m + 1) * n + (m + 1 - 1)
    rw [Nat.add_sub_cancel, Nat.add_le_add_iff_right]
  | .negSucc m, .negSucc j, b, h, n => by
    cases h
    show (Int.negSucc m * n + Int.negSucc j ≤ 0) ↔ 0 ≤ n
    refine ⟨fun _ => Nat.zero_le n, fun _ => ?_⟩
    rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul]
    exact Int.add_nonpos (Int.neg_nonpos_of_nonneg (Int.mul_nonneg (Int.natCast_nonneg _)
      (Int.natCast_nonneg _))) (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))

theorem ofNat_eq {a b : Nat} : Int.ofNat a = Int.ofNat b ↔ a = b :=
  ⟨Int.ofNat.inj, congrArg _⟩

/-- `d · n = t` exactly at the singleton `t / d` where `d` divides `t` (step A1, L9). -/
theorem divSingleton_holds {d t : Nat} (hd : 0 < d) (n : Nat) :
    d * n = t ↔ (divSingleton d t).holds n := by
  unfold divSingleton
  split
  · rename_i hm
    show d * n = t ↔ t / d ≤ n ∧ n ≤ t / d
    constructor
    · intro h
      have : n = t / d := by rw [← h, Nat.mul_div_cancel_left n hd]
      exact ⟨Nat.le_of_eq this.symm, Nat.le_of_eq this⟩
    · intro ⟨h₁, h₂⟩
      rw [Nat.le_antisymm h₂ h₁]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
  · rename_i hm
    show d * n = t ↔ False
    exact ⟨fun h => hm (h ▸ Nat.mul_mod_right d n), False.elim⟩

/-- **The arithmetic of an equality** (step A1, L9), by cases on the signs. -/
theorem boundEq_holds : ∀ {c k : Int} {b : Lin}, boundEq c k = .ok b →
    ∀ n : Nat, (c * n + k = 0 ↔ b.holds n)
  | .ofNat 0, _, _, h, _ => by cases h
  | .ofNat (m + 1), .ofNat 0, b, h, n => by
    cases h
    show (Int.ofNat ((m + 1) * n + 0) = Int.ofNat 0) ↔ 0 ≤ n ∧ n ≤ 0
    rw [ofNat_eq, Nat.add_zero, Nat.mul_eq_zero]
    exact ⟨fun h => ⟨Nat.zero_le n, Nat.le_of_eq (h.resolve_left (Nat.succ_ne_zero m))⟩,
      fun ⟨_, h⟩ => .inr (Nat.le_zero.mp h)⟩
  | .ofNat (m + 1), .ofNat (j + 1), b, h, n => by
    cases h
    show (Int.ofNat ((m + 1) * n + (j + 1)) = Int.ofNat 0) ↔ False
    exact ⟨fun h => Nat.succ_ne_zero j (Nat.add_eq_zero_iff.mp (ofNat_eq.mp h)).2, False.elim⟩
  | .ofNat (m + 1), .negSucc j, b, h, n => by
    cases h
    show (Int.ofNat (m + 1) * n + Int.negSucc j = 0) ↔ (divSingleton (m + 1) (j + 1)).holds n
    rw [Int.negSucc_eq, ← Int.sub_eq_add_neg, Int.sub_eq_zero,
      show Int.ofNat (m + 1) * n = Int.ofNat ((m + 1) * n) from rfl,
      show ((j : Int) + 1) = Int.ofNat (j + 1) from rfl, ofNat_eq]
    exact divSingleton_holds (Nat.succ_pos m) n
  | .negSucc m, .ofNat j, b, h, n => by
    cases h
    show (Int.negSucc m * n + Int.ofNat j = 0) ↔ (divSingleton (m + 1) j).holds n
    rw [Int.add_comm, Int.negSucc_eq, Int.neg_mul, ← Int.sub_eq_add_neg, Int.sub_eq_zero,
      show ((m : Int) + 1) * n = Int.ofNat ((m + 1) * n) from rfl, ofNat_eq]
    exact ⟨fun h => (divSingleton_holds (Nat.succ_pos m) n).mp h.symm,
      fun h => ((divSingleton_holds (Nat.succ_pos m) n).mpr h).symm⟩
  | .negSucc m, .negSucc j, b, h, n => by
    cases h
    show (Int.negSucc m * n + Int.negSucc j = 0) ↔ False
    refine ⟨fun h => ?_, False.elim⟩
    rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul, ← Int.sub_eq_add_neg, Int.sub_eq_zero] at h
    have h₁ : -(((m : Int) + 1) * n) ≤ 0 :=
      Int.neg_nonpos_of_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    rw [h] at h₁
    exact absurd h₁ (Int.not_le.mpr (Int.ofNat_succ_pos j))

end Cleap.Bridge.NEG4Atom
