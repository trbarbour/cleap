import Cleap.Bridge.M206Lazy

/-!
# Cleap.Bridge.M206Every: step M206's check with every row looked up in the list (a study)

doc/TASK-LEAN-AFTER-1570.md M206; doc/reports/REPORT-M206.md. `M206Lazy` looks up the first lines so and makes trees for the others. Here no tree is made. `confirmLazy_eq`, `confirmLazyAny_eq`: **this too is step M19's check**, for each evidence, right or wrong.

**No public command reads this module.**
-/

namespace Cleap.Bridge.M206Every

open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.LeastPoint (system valueCons valueSystem)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M150Sparse
open Cleap.Bridge.M166Rows
open Cleap.Bridge.M203Fast
open Cleap.Bridge.M206Lazy

/-- Whether the lines from number `i` on follow. It ends at the first that doesn't. -/
noncomputable def linesL (n d : Nat) (rs : List Thin) (ls all : List ThinLine) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun l _ ih i => bif lineF (srcL n d rs ls i) l then ih (Nat.succ i) else false) all

theorem linesL_eq (n d : Nat) (rs : List Thin) (ls : List ThinLine) : ∀ (i : Nat) (part : List ThinLine), linesL n d rs ls part i = (rowFirst n rs ls i part).isNone
  | _, [] => rfl
  | i, l :: part => by
    show (bif lineF (srcL n d rs ls i) l then linesL n d rs ls part (i + 1) else false) =
      (match thinWrong n (rowFind n rs ls i) l with | some w => some (Refused.line i w) | none => rowFirst n rs ls (i + 1) part).isNone
    rw [lineF_eq (n := n) (srcL_eq n d rs ls i), linesL_eq n d rs ls (i + 1) part]
    cases thinWrong n (rowFind n rs ls i) l <;> rfl

/-- `checkRowsWith`. Lines of another width are left to `dense`, as there. -/
noncomputable def checkL (d n : Nat) (rs : List Thin) (D : Derivation) (dense : Bool) : Bool :=
  Option.rec (motive := fun _ => Bool) dense (fun ls => bif linesL n d rs ls ls 0 then lastL n d rs ls D.last else false) (thinLines (scanFast n) D.lines)

theorem checkL_eq (d n : Nat) (rs : List Thin) (D : Derivation) (dense : Option Refused) : checkL d n rs D dense.isNone = (checkRowsWith (scanFast n) n rs D dense).isNone := by
  unfold checkL checkRowsWith
  cases thinLines (scanFast n) D.lines with
  | none => rfl
  | some ls =>
    show (bif linesL n d rs ls ls 0 then lastL n d rs ls D.last else false) = (rowCheck n rs ⟨ls, D.last⟩).isNone
    rw [linesL_eq, lastL_eq n d rs ⟨ls, D.last⟩, rowCheck_none]
    cases (rowFirst n rs ls 0 ls).isNone <;> rfl

section
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
variable {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (w : Evidence)

/-- `okRows`. -/
noncomputable def okLazy : Evidence → Bool
  | .guards D => checkL halvings (guardRowsF ρ e).1 (guardRowsF ρ e).2 D (check (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 D).isNone
  | .value D => checkL halvings (valueRowsF ρ e v).1 (valueRowsF ρ e v).2 D (check (valueSystem ρ e v).1 (valueSystem ρ e v).2 D).isNone
  | w => w.ok ρ e v

theorem okLazy_eq : okLazy ρ e v w = w.ok ρ e v := by
  refine Eq.trans ?_ (okRows_eq ρ e v w)
  cases w with
  | rule | sum => rfl
  | guards D => unfold okLazy okRows checkGuardRows guardRowsF; dsimp only; rw [checkL_eq, rowsF_eq]
  | value D => unfold okLazy okRows checkValueRows valueRowsF guardRowsF; dsimp only; rw [checkL_eq, rowsF_eq]

noncomputable def confirmLazy : Bool := decide (w.root ∈ tbl.names) && okLazy ρ e v w
noncomputable def confirmLazyAny : Bool := decide (w.scope = .noResult) && confirmLazy tbl ρ e .bot w

/-- **They are step M19's `confirm` and `confirmAny`**, for every request and all evidence. -/
theorem confirmLazy_eq : confirmLazy tbl ρ e v w = confirm tbl ρ e v w := by unfold confirmLazy confirm; rw [okLazy_eq]
theorem confirmLazyAny_eq : confirmLazyAny tbl ρ e w = confirmAny tbl ρ e w := by unfold confirmLazyAny confirmAny; rw [confirmLazy_eq]

variable {tbl ρ e v w}
theorem confirm_of_lazy (h : confirmLazy tbl ρ e v w = true) : confirm tbl ρ e v w = true := (confirmLazy_eq ..).symm.trans h
theorem confirmAny_of_lazy (h : confirmLazyAny tbl ρ e w = true) : confirmAny tbl ρ e w = true := (confirmLazyAny_eq ..).symm.trans h
end

end Cleap.Bridge.M206Every
