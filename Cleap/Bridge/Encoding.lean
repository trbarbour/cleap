import Cleap.Bridge.Statement
import Cleap.Std.Peano
library_module bridge

/-!
# Cleap.Bridge.Encoding: the registered encoding of the number type (step E3.1)

doc/TASK-E3.md H1: the registered encoding is library. Until step E3 these declarations were in
example modules (`Cleap.Bridge.OpenPaired`, `Cleap.Bridge.AtomPaired`), which every module of the
pairing theory imported to reach them. They keep their names (H3), so
`Cleap.Bridge.AtomPaired.encNat` and its lemmas don't match this module's path (REPORT-E3 lists
them).

* `Faithful N .nat` (`Cleap.Bridge.instFaithfulNNat`): the faithful encoding of the Peano numbers
  `Cleap.Std.N` as `nat` (step S3, G2), by `encN`.
* `Cleap.Bridge.AtomPaired.encNat`: the source value of a natural number, and its lemmas.
* `Cleap.Bridge.AtomPaired.SourceLevelA`: the old name of `Cleap.Bridge.SourceLevelA` (step B1).
-/

namespace Cleap.Bridge

open Cleap.Source (Obs Val Ty Tm Total)

/-! ## Peano numbers as `nat` (G2) -/

open Cleap.Std (N)

/-- The source value of a number. -/
def encN : N → Val .nat
  | .zero => .nzero
  | .succ n => .succ (encN n)

theorem encN_injective : ∀ {x y : N}, encN x = encN y → x = y
  | .zero, .zero, _ => rfl
  | .succ _, .succ _, h => congrArg N.succ (encN_injective (Val.succ.inj h))
  | .zero, .succ _, h => nomatch h
  | .succ _, .zero, h => nomatch h

theorem encN_total : ∀ n : N, Total (encN n)
  | .zero => .nzero
  | .succ n => .succ (encN_total n)

/-- The number of successors on top of a value (structural: generic in the type). -/
private def sdepth : {a : Ty} → Val a → Nat
  | _, .succ u => sdepth u + 1
  | _, _ => 0

-- By induction on `sdepth v`: recursion on `Val .nat` compiles through well-founded recursion,
-- which the audit of generated proofs rejects (step E3, C7).
theorem encN_onto : ∀ {v : Val .nat}, Total v → ∃ n, encN n = v := by
  suffices ∀ k (v : Val .nat), sdepth v = k → Total v → ∃ n, encN n = v by
    intro v h; exact this _ v rfl h
  intro k
  induction k with
  | zero => intro v hv h; cases h with
    | nzero => exact ⟨.zero, rfl⟩
    | succ _ => exact absurd hv (Nat.succ_ne_zero _)
  | succ k ih => intro v hv h; cases h with
    | nzero => exact absurd hv.symm (Nat.succ_ne_zero _)
    | succ h' =>
      let ⟨n, hn⟩ := ih _ (Nat.succ.inj hv) h'
      exact ⟨.succ n, congrArg Val.succ hn⟩

instance : Faithful N .nat where
  enc := encN
  injective := encN_injective
  onto := encN_onto
  total := encN_total
  ctors := (N.zero, N.succ)
  preserves := ⟨rfl, fun _ => rfl⟩

theorem faithful_N_enc : (Faithful.enc : N → Val .nat) = encN := rfl

end Cleap.Bridge

namespace Cleap.Bridge.AtomPaired

open Cleap.Source (Val Total)

-- **Capability `source`, joint**: now in `Cleap.Bridge.Statement` (step B1, R5), over the joint
-- meaning alone (`KicsLean.JointSem`); exported here under its old name.
export Cleap.Bridge (SourceLevelA)

/-! ## Numbers in the source -/

/-- The source value of a natural number. -/
def encNat : Nat → Val .nat
  | 0 => .nzero
  | n + 1 => .succ (encNat n)

theorem encNat_total : ∀ n, Total (encNat n)
  | 0 => .nzero
  | n + 1 => .succ (encNat_total n)

theorem encNat_injective : ∀ {m n : Nat}, encNat m = encNat n → m = n
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg (· + 1) (encNat_injective (Val.succ.inj h))
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h

theorem num_encNat : ∀ {u : Val .nat} {n : Nat}, u.num? = some n → u = encNat n := by
  -- By induction on the number (step E4, REPORT-E4): recursion on `Val .nat` compiles through
  -- well-founded recursion, which the structural check of generated proofs rejects.
  intro u n h
  induction n generalizing u with
  | zero => cases u with
    | bot => cases h
    | nzero => rfl
    | succ v => simp only [Val.num?] at h; cases hv : v.num? <;> rw [hv] at h <;> cases h
  | succ m ih => cases u with
    | bot => cases h
    | nzero => cases h
    | succ v =>
      simp only [Val.num?] at h
      cases hv : v.num? with
      | none => rw [hv] at h; cases h
      | some b => rw [hv] at h; cases h; rw [ih hv]; rfl

theorem encNat_num : ∀ n, (encNat n).num? = some n
  | 0 => rfl
  | n + 1 => by simp only [encNat, Val.num?, encNat_num n]; rfl

end Cleap.Bridge.AtomPaired
