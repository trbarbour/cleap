import Cleap.Bridge.M203Fast

/-!
# Cleap.Bridge.M203Cuts: the check of `M203Fast` put together from lemmas about its pieces (step M203, an experiment)

doc/reports/REPORT-M203.md. The lines of a derivation may be cut anywhere, and the rows of the request, the lines and the last row are lemmas of their own. `M203Pieces` applies this. No public command reads this module.
-/

namespace Cleap.Bridge.M203Cuts

open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.LeastPoint (valueCons)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M150Sparse
open Cleap.Bridge.M166Rows
open Cleap.Bridge.M203Fast

section
variable {n d : Nat} {R T : Tree Thin} {rs : List Thin} {ls : List ThinLine}

/-- **The lines may be cut anywhere.** `j` is the number of the first line of the second part. -/
theorem linesF_append {b : List ThinLine} : ∀ {a : List ThinLine} {i j : Nat}, linesF n d R T a i = true → Nat.add i a.length = j → linesF n d R T b j = true → linesF n d R T (a ++ b) i = true
  | [], _, _, _, rfl, h => h
  | l :: a, i, j, h, hj, hb => by
    have h := two_iff.mp h
    refine two_iff.mpr ⟨h.1, linesF_append h.2 (Eq.trans ?_ hj) hb⟩
    show i + 1 + a.length = i + (a.length + 1)
    omega

/-- Step M166's lines may be cut anywhere too. -/
theorem rowFirst_append {b : List ThinLine} : ∀ {a : List ThinLine} {i j : Nat}, rowFirst n rs ls i a = none → Nat.add i a.length = j → rowFirst n rs ls j b = none → rowFirst n rs ls i (a ++ b) = none
  | [], _, _, _, rfl, h => h
  | l :: a, i, j, h, hj, hb => by
    unfold rowFirst at h
    show rowFirst n rs ls i (l :: (a ++ b)) = none
    unfold rowFirst
    split at h
    · cases h
    · exact rowFirst_append h (Eq.trans (by show i + 1 + a.length = i + (a.length + 1); omega) hj) hb
end

section
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
variable {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {w : Evidence}

/-! ## The whole check from its pieces -/

/-- **From lemmas about pieces**: the rows of the request are those of the tree `R`, the lines without their zeros are `ls`, `T` has their rows, all lines follow, and the last row can't hold. The premise about the lines is put together with `linesF_append`. -/
theorem rowCheck_of_pieces {n d : Nat} {rs : List Thin} {D : Derivation} {dense : Option Refused} {R T : Tree Thin} {ls : List ThinLine} (hR : Holds d R rs) (hL : thinLines (scanFast n) D.lines = some ls)
    (hT : Holds d T (ls.map (·.says))) (h : linesF n d R T ls 0 = true) (hE : lastF n d R T ls.length D.last = true) : (checkRowsWith (scanFast n) n rs D dense).isNone = true := by
  unfold checkRowsWith
  rw [hL]
  show (rowCheck n rs ⟨ls, D.last⟩).isNone = true
  rw [rowCheck_none]
  exact Bool.and_eq_true_iff.mpr ⟨(linesF_eq hR hT 0 ls).symm.trans h, (lastF_eq (E := ⟨ls, D.last⟩) hR hT).symm.trans hE⟩

/-- The same with step M166's own functions. -/
theorem rowCheck_of_split {n : Nat} {rs : List Thin} {D : Derivation} {dense : Option Refused} {ls : List ThinLine} (hL : thinLines (scanFast n) D.lines = some ls)
    (h : rowFirst n rs ls 0 ls = none) (hE : rowLast n rs ⟨ls, D.last⟩ = none) : (checkRowsWith (scanFast n) n rs D dense).isNone = true := by
  unfold checkRowsWith
  rw [hL]
  show (rowCheck n rs ⟨ls, D.last⟩).isNone = true
  rw [rowCheck_none, h, hE]; rfl

/-- The rows of evidence about the guards, as a tree. -/
theorem guards_of_pieces {n d : Nat} {D : Derivation} {R T : Tree Thin} {ls : List ThinLine} (hn : (guardRowsF ρ e).1 = n) (hR : Holds d R (guardRowsF ρ e).2) (hL : thinLines (scanFast n) D.lines = some ls)
    (hT : Holds d T (ls.map (·.says))) (h : linesF n d R T ls 0 = true) (hE : lastF n d R T ls.length D.last = true) : (Evidence.guards D).ok ρ e v = true := by
  subst hn
  rw [← okRows_eq]
  unfold okRows checkGuardRows; dsimp only
  rw [← rowsF_eq (numIx ρ) many e 0]
  exact rowCheck_of_pieces hR hL hT h hE

theorem value_of_pieces {n d : Nat} {D : Derivation} {R T : Tree Thin} {ls : List ThinLine} (hn : (valueRowsF ρ e v).1 = n) (hR : Holds d R (valueRowsF ρ e v).2) (hL : thinLines (scanFast n) D.lines = some ls)
    (hT : Holds d T (ls.map (·.says))) (h : linesF n d R T ls 0 = true) (hE : lastF n d R T ls.length D.last = true) : (Evidence.value D).ok ρ e v = true := by
  subst hn
  rw [← okRows_eq]
  unfold okRows checkValueRows; dsimp only
  rw [← rowsF_eq (numIx ρ) many e 0]
  exact rowCheck_of_pieces hR hL hT h hE

/-- With step M166's rows and lines, as they are. -/
theorem guards_of_split {n : Nat} {rs : List Thin} {D : Derivation} {ls : List ThinLine} (hR : thinRows (numIx ρ) 0 e = (n, rs)) (hL : thinLines (scanFast n) D.lines = some ls)
    (h : rowFirst n rs ls 0 ls = none) (hE : rowLast n rs ⟨ls, D.last⟩ = none) : (Evidence.guards D).ok ρ e v = true := by
  rw [← okRows_eq]
  unfold okRows checkGuardRows; dsimp only
  rw [hR]
  exact rowCheck_of_split hL h hE

/-- The table has the rule, and the evidence checks: that is `confirm`. -/
theorem confirm_of_ok (hr : decide (w.root ∈ tbl.names) = true) (h : w.ok ρ e v = true) : confirm tbl ρ e v w = true := Bool.and_eq_true_iff.mpr ⟨hr, h⟩
theorem confirmAny_of_ok (hr : decide (w.root ∈ tbl.names) = true) (hs : w.scope = .noResult) (h : w.ok ρ e .bot = true) : confirmAny tbl ρ e w = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs, confirm_of_ok hr h⟩
end

end Cleap.Bridge.M203Cuts
