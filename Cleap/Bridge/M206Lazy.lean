import Cleap.Bridge.M203Fast

/-!
# Cleap.Bridge.M206Lazy: a check that reads only the rows that a line asks for (step M206, a study)

doc/TASK-LEAN-AFTER-1570.md M206; doc/reports/REPORT-M206.md. `M203Fast` walks through all rows of the request, to choose the depth of its trees and to make them, before it looks at the first line. So evidence with a wrong first line is refused later than by the check before it.

* `atL`: a thing of a list by its position, found by halving. **It is the list's, for each depth and position** (`atL_eq`), so nothing has to be counted before, and no other check stands behind it.
* `linesL`, `checkL`, `confirmLazy`, `confirmLazyAny`: step M203's check with that lookup. `confirmLazy_eq`, `confirmLazyAny_eq`: **they are step M19's**, for each evidence, right or wrong.

The halves aren't kept in a term. The kernel keeps what `dropF xs k` is, for the same `xs` and `k`, so each half is walked through once.

**No public command reads this module.**
-/

namespace Cleap.Bridge.M206Lazy

open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.LeastPoint (system valueCons valueSystem)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M150Sparse
open Cleap.Bridge.M166Rows
open Cleap.Bridge.M203Fast

/-! ## A position in a list -/

/-- `f k`. The kernel reduces a recursor's result inside the step before, so a chain of `n` steps is `n` steps deep. To unfold a definition it comes back first. **So with `go` between the steps a loop is no deeper for a long list** (`M206Tests`). -/
def go {β : Type} (f : Nat → β) (k : Nat) : β := f k

/-- `List.drop`, by one loop. -/
noncomputable def dropF {α : Type} (xs : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => []) (fun a xs ih k => Nat.rec (motive := fun _ => List α) (a :: xs) (fun k _ => go ih k) k) xs

theorem dropF_eq {α : Type} : ∀ (xs : List α) (k : Nat), dropF xs k = xs.drop k
  | [], _ => List.drop_nil.symm
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => dropF_eq xs k

/-- `xs[i]?`, by one loop. -/
noncomputable def getF {α : Type} (xs : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun a _ ih k => Nat.rec (motive := fun _ => Option α) (some a) (fun k _ => go ih k) k) xs

theorem getF_eq {α : Type} : ∀ (xs : List α) (i : Nat), getF xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => getF_eq xs i

/-- `xs[i]?`, by halving `d` times. A position of `2 ^ d` or more is found too, in more steps. -/
noncomputable def atL {α : Type} (d : Nat) : List α → Nat → Option α :=
  Nat.rec (motive := fun _ => List α → Nat → Option α) getF
    (fun d ih xs i => bif Nat.blt i (Nat.pow 2 d) then ih xs i else ih (dropF xs (Nat.pow 2 d)) (Nat.sub i (Nat.pow 2 d))) d

theorem atL_eq {α : Type} : ∀ (d : Nat) (xs : List α) (i : Nat), atL d xs i = xs[i]?
  | 0, xs, i => getF_eq xs i
  | d + 1, xs, i => by
    show (bif Nat.blt i (2 ^ d) then atL d xs i else atL d (dropF xs (2 ^ d)) (i - 2 ^ d)) = _
    cases hb : Nat.blt i (2 ^ d) with
    | true => exact atL_eq d xs i
    | false =>
      have hi : ¬ i < 2 ^ d := fun e => by rw [Nat.blt_eq.mpr e] at hb; cases hb
      show atL d (dropF xs (2 ^ d)) (i - 2 ^ d) = _
      rw [atL_eq d, dropF_eq, List.getElem?_drop, Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]

/-! ## The check -/

/-- What a source names. -/
noncomputable def srcL (n d : Nat) (rs : List Thin) (ls : List ThinLine) (before : Nat) (s : Src) : Option Thin :=
  Src.rec (motive := fun _ => Option Thin) (fun i => atL d rs i)
    (fun i => bif Nat.blt i before then Option.rec (motive := fun _ => Option Thin) none (fun l => some l.says) (atL d ls i) else none)
    (fun j => bif Nat.blt j n then some ([(j, -1)], 0) else none) s

theorem srcL_eq (n d : Nat) (rs : List Thin) (ls : List ThinLine) (b : Nat) (s : Src) : srcL n d rs ls b s = good (rowFind n rs ls b s) := by
  cases s with
  | row i =>
    show atL d rs i = good (match rs[i]? with | some t => .ok t | none => .error (Why.noRow i))
    rw [atL_eq]; cases rs[i]? <;> rfl
  | line i =>
    show (bif Nat.blt i b then Option.rec (motive := fun _ => Option Thin) none (fun l => some l.says) (atL d ls i) else none) =
      good (match ls[i]? with | some l => if i < b then .ok l.says else .error (Why.notEarlier i) | none => .error (Why.notEarlier i))
    rw [atL_eq]
    cases h : Nat.blt i b with
    | true => cases ls[i]? with
      | none => rfl
      | some l => dsimp only; rw [ite_eq_left (Nat.blt_eq.mp h)]; rfl
    | false => cases ls[i]? with
      | none => rfl
      | some l => dsimp only; rw [ite_eq_right fun e => by rw [Nat.blt_eq.mpr e] at h; cases h]; rfl
  | unknown j =>
    show (bif Nat.blt j n then _ else _) = good (if j < n then _ else _)
    cases h : Nat.blt j n with
    | true => rw [ite_eq_left (Nat.blt_eq.mp h)]; rfl
    | false => rw [ite_eq_right fun e => by rw [Nat.blt_eq.mpr e] at h; cases h]; rfl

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

theorem lengthF_eq {α : Type} : ∀ xs : List α, lengthF xs = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (lengthF_eq xs)

/-- Whether the last row can't be satisfied. -/
noncomputable def lastL (n d : Nat) (rs : List Thin) (ls : List ThinLine) (s : Src) : Bool :=
  Option.rec (motive := fun _ => Bool) false (fun r => (thinEnds r).isNone) (srcL n d rs ls (lengthF ls) s)

theorem lastL_eq (n d : Nat) (rs : List Thin) (E : ThinDerivation) : lastL n d rs E.lines E.last = (rowLast n rs E).isNone := by
  unfold lastL rowLast
  rw [srcL_eq, lengthF_eq]
  cases rowFind n rs E.lines E.lines.length E.last with
  | error => rfl
  | ok r => show (thinEnds r).isNone = ((thinEnds r).map Refused.last).isNone; cases thinEnds r <;> rfl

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

/-! ## The first lines so, and the rest with trees -/

/-- The rest of the lines, from number `i` on, with step M203's trees. If a list is longer than a tree, it is step M166's check. -/
noncomputable def restF (n d : Nat) (rs : List Thin) (ls part : List ThinLine) (i : Nat) : Bool :=
  bif isNil (grow d rs).2 && isNil (grow d (ls.map (·.says))).2 then linesF n d (grow d rs).1 (grow d (ls.map (·.says))).1 part i else (rowFirst n rs ls i part).isNone

theorem restF_eq (n d : Nat) (rs : List Thin) (ls part : List ThinLine) (i : Nat) : restF n d rs ls part i = (rowFirst n rs ls i part).isNone := by
  unfold restF
  cases h : isNil (grow d rs).2 && isNil (grow d (ls.map (·.says))).2 with
  | false => rfl
  | true =>
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact linesF_eq (holds_of_nil h1) (holds_of_nil h2) i part

/-- The first `k` lines with `atL`, and the others with `restF`. So no line is checked twice, and trees are made only if the first `k` lines follow and there are more. -/
noncomputable def linesM (n t d : Nat) (rs : List Thin) (ls : List ThinLine) (k : Nat) : List ThinLine → Nat → Bool :=
  Nat.rec (motive := fun _ => List ThinLine → Nat → Bool) (restF n d rs ls)
    (fun _ ih part i => List.rec (motive := fun _ => Bool) true (fun l part _ => bif lineF (srcL n t rs ls i) l then ih part (Nat.succ i) else false) part) k

theorem linesM_eq (n t d : Nat) (rs : List Thin) (ls : List ThinLine) : ∀ (k : Nat) (part : List ThinLine) (i : Nat), linesM n t d rs ls k part i = (rowFirst n rs ls i part).isNone
  | 0, part, i => restF_eq n d rs ls part i
  | _ + 1, [], _ => rfl
  | k + 1, l :: part, i => by
    show (bif lineF (srcL n t rs ls i) l then linesM n t d rs ls k part (i + 1) else false) =
      (match thinWrong n (rowFind n rs ls i) l with | some w => some (Refused.line i w) | none => rowFirst n rs ls (i + 1) part).isNone
    rw [lineF_eq (n := n) (srcL_eq n t rs ls i), linesM_eq n t d rs ls k part (i + 1)]
    cases thinWrong n (rowFind n rs ls i) l <;> rfl

/-- `checkRowsWith`, so. -/
noncomputable def checkM (k t d n : Nat) (rs : List Thin) (D : Derivation) (dense : Bool) : Bool :=
  Option.rec (motive := fun _ => Bool) dense (fun ls => bif linesM n t d rs ls k ls 0 then lastL n t rs ls D.last else false) (thinLines (scanFast n) D.lines)

theorem checkM_eq (k t d n : Nat) (rs : List Thin) (D : Derivation) (dense : Option Refused) : checkM k t d n rs D dense.isNone = (checkRowsWith (scanFast n) n rs D dense).isNone := by
  unfold checkM checkRowsWith
  cases thinLines (scanFast n) D.lines with
  | none => rfl
  | some ls =>
    show (bif linesM n t d rs ls k ls 0 then lastL n t rs ls D.last else false) = (rowCheck n rs ⟨ls, D.last⟩).isNone
    rw [linesM_eq, lastL_eq n t rs ⟨ls, D.last⟩, rowCheck_none]
    cases (rowFirst n rs ls 0 ls).isNone <;> rfl

section
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
variable {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (w : Evidence)

/-- How often a list is halved: a position below 1,024 is found in ten steps. No theorem asks for it. -/
def halvings : Nat := 10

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

variable (tbl ρ e v w)

/-- How many lines are checked before the trees are made. -/
def ahead : Nat := 16

/-- `okRows`, with the first lines so. -/
noncomputable def okMixed : Evidence → Bool
  | .guards D => checkM ahead halvings (deep (guardRowsF ρ e).2 D.lines) (guardRowsF ρ e).1 (guardRowsF ρ e).2 D (check (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 D).isNone
  | .value D => checkM ahead halvings (deep (valueRowsF ρ e v).2 D.lines) (valueRowsF ρ e v).1 (valueRowsF ρ e v).2 D (check (valueSystem ρ e v).1 (valueSystem ρ e v).2 D).isNone
  | w => w.ok ρ e v

theorem okMixed_eq : okMixed ρ e v w = w.ok ρ e v := by
  refine Eq.trans ?_ (okRows_eq ρ e v w)
  cases w with
  | rule | sum => rfl
  | guards D => unfold okMixed okRows checkGuardRows guardRowsF; dsimp only; rw [checkM_eq, rowsF_eq]
  | value D => unfold okMixed okRows checkValueRows valueRowsF guardRowsF; dsimp only; rw [checkM_eq, rowsF_eq]

noncomputable def confirmMixed : Bool := decide (w.root ∈ tbl.names) && okMixed ρ e v w
noncomputable def confirmMixedAny : Bool := decide (w.scope = .noResult) && confirmMixed tbl ρ e .bot w

/-- **They too are step M19's.** -/
theorem confirmMixed_eq : confirmMixed tbl ρ e v w = confirm tbl ρ e v w := by unfold confirmMixed confirm; rw [okMixed_eq]
theorem confirmMixedAny_eq : confirmMixedAny tbl ρ e w = confirmAny tbl ρ e w := by unfold confirmMixedAny confirmAny; rw [confirmMixed_eq]

variable {tbl ρ e v w}
theorem confirm_of_mixed (h : confirmMixed tbl ρ e v w = true) : confirm tbl ρ e v w = true := (confirmMixed_eq ..).symm.trans h
theorem confirmAny_of_mixed (h : confirmMixedAny tbl ρ e w = true) : confirmAny tbl ρ e w = true := (confirmMixedAny_eq ..).symm.trans h
end

end Cleap.Bridge.M206Lazy
