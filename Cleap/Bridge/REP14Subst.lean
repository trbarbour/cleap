import Cleap.Category
import Cleap.Source.Trace
library_module bridge

/-!
# Cleap.Bridge.REP14Subst: putting a program at a use of its name (step REP14.1)

doc/TASK-LEAN-PARALLEL-478.md, REP14. Renaming and substitution for the language of step C6, typed by construction. No
name is captured: a program that goes below a binder is renamed past it (`Sub.lift`), and the types of `Var` leave no
other choice.

Only a name of code can stand for a program (`Image`). A name of a shared value stands for a cell, and has no text to
put in its place.

**Places.** A label is part of the program, so an inserted copy writes the labels of the original. The rules never
make a label.
-/

namespace Cleap.Trace.Insert

/-- What each name of `Γ` is called in `Δ`. -/
def Ren (Γ Δ : Ctx) : Type := ∀ {b : Bind}, Var Γ b → Var Δ b

/-- Below a binder: its own name stays, the others move past it. -/
def Ren.lift {Γ Δ : Ctx} (r : Ren Γ Δ) {c : Bind} : Ren (c :: Γ) (c :: Δ)
  | _, .here => .here
  | _, .there x => .there (r x)

/-- The program with other names. -/
def rename : {Γ Δ : Ctx} → {a : Ty} → Ren Γ Δ → Tm Γ a → Tm Δ a
  | _, _, _, _, .lit b => .lit b
  | _, _, _, r, .choice i e₀ e₁ => .choice i (rename r e₀) (rename r e₁)
  | _, _, _, r, .ite c e₀ e₁ => .ite (rename r c) (rename r e₀) (rename r e₁)
  | _, _, _, r, .pair e₁ e₂ => .pair (rename r e₁) (rename r e₂)
  | _, _, _, r, .fst e => .fst (rename r e)
  | _, _, _, r, .snd e => .snd (rename r e)
  | _, _, _, r, .var x => .var (r x)
  | _, _, _, r, .call x => .call (r x)
  | _, _, _, r, .letS e t => .letS (rename r e) (rename (Ren.lift r) t)
  | _, _, _, r, .letN e t => .letN (rename r e) (rename (Ren.lift r) t)

/-- What a name becomes: a name again, or a program if it is a name of code. -/
inductive Image (Δ : Ctx) : Bind → Type where
  | name {b : Bind} (y : Var Δ b) : Image Δ b
  | term {a : Ty} (u : Tm Δ a) : Image Δ (.code a)

def Image.rename {Δ Θ : Ctx} (r : Ren Δ Θ) : {b : Bind} → Image Δ b → Image Θ b
  | _, .name y => .name (r y)
  | _, .term u => .term (Insert.rename r u)

/-- A use of a shared name. -/
def Image.var {Δ : Ctx} {a : Ty} : Image Δ (.shared a) → Var Δ (.shared a)
  | .name y => y

/-- A use of a name of code: a call, or the program itself. -/
def Image.call {Δ : Ctx} {a : Ty} : Image Δ (.code a) → Tm Δ a
  | .name y => .call y
  | .term u => u

/-- What each name of `Γ` becomes in `Δ`. -/
def Sub (Γ Δ : Ctx) : Type := ∀ {b : Bind}, Var Γ b → Image Δ b

/-- Below a binder, every program that is put in moves past the binder. -/
def Sub.lift {Γ Δ : Ctx} (σ : Sub Γ Δ) {c : Bind} : Sub (c :: Γ) (c :: Δ)
  | _, .here => .name .here
  | _, .there x => (σ x).rename .there

/-- **Substitution**, for all names at once. -/
def subst : {Γ Δ : Ctx} → {a : Ty} → Sub Γ Δ → Tm Γ a → Tm Δ a
  | _, _, _, _, .lit b => .lit b
  | _, _, _, σ, .choice i e₀ e₁ => .choice i (subst σ e₀) (subst σ e₁)
  | _, _, _, σ, .ite c e₀ e₁ => .ite (subst σ c) (subst σ e₀) (subst σ e₁)
  | _, _, _, σ, .pair e₁ e₂ => .pair (subst σ e₁) (subst σ e₂)
  | _, _, _, σ, .fst e => .fst (subst σ e)
  | _, _, _, σ, .snd e => .snd (subst σ e)
  | _, _, _, σ, .var x => .var (σ x).var
  | _, _, _, σ, .call x => (σ x).call
  | _, _, _, σ, .letS e t => .letS (subst σ e) (subst (Sub.lift σ) t)
  | _, _, _, σ, .letN e t => .letN (subst σ e) (subst (Sub.lift σ) t)

/-- `e` for the innermost name, which names code. -/
def one {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Sub (.code a :: Γ) Γ
  | _, .here => .term e
  | _, .there x => .name x

/-- **Insertion**: `e` itself at each use of the innermost name in `t`, below any binders. `e` can have names of the
context, and none is captured. -/
def inst {Γ : Ctx} {a b : Ty} (t : Tm (.code a :: Γ) b) (e : Tm Γ a) : Tm Γ b := subst (one e) t

/-! ## Laws -/

variable {Γ Δ Θ : Ctx} {a b : Ty}

theorem Ren.lift_id {c : Bind} : @Eq (Ren (c :: Γ) (c :: Γ)) (Ren.lift fun x => x) (fun x => x) := by
  funext b x
  cases x <;> rfl

theorem rename_id : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a), rename (fun x => x) e = e
  | _, _, .lit _ | _, _, .var _ | _, _, .call _ => rfl
  | _, _, .choice _ e₀ e₁ => by simp only [rename, rename_id e₀, rename_id e₁]
  | _, _, .ite c e₀ e₁ => by simp only [rename, rename_id c, rename_id e₀, rename_id e₁]
  | _, _, .pair e₁ e₂ => by simp only [rename, rename_id e₁, rename_id e₂]
  | _, _, .fst e => by simp only [rename, rename_id e]
  | _, _, .snd e => by simp only [rename, rename_id e]
  | _, _, .letS e t => by simp only [rename, Ren.lift_id, rename_id e, rename_id t]
  | _, _, .letN e t => by simp only [rename, Ren.lift_id, rename_id e, rename_id t]

theorem Ren.lift_comp (r : Ren Γ Δ) (q : Ren Δ Θ) {c : Bind} :
    @Eq (Ren (c :: Γ) (c :: Θ)) (fun x => Ren.lift q (Ren.lift r x)) (Ren.lift fun x => q (r x)) := by
  funext b x
  cases x <;> rfl

theorem rename_rename : ∀ {Γ Δ Θ : Ctx} {a : Ty} (r : Ren Γ Δ) (q : Ren Δ Θ) (e : Tm Γ a),
    rename q (rename r e) = rename (fun x => q (r x)) e
  | _, _, _, _, _, _, .lit _ | _, _, _, _, _, _, .var _ | _, _, _, _, _, _, .call _ => rfl
  | _, _, _, _, r, q, .choice _ e₀ e₁ => by simp only [rename, rename_rename r q e₀, rename_rename r q e₁]
  | _, _, _, _, r, q, .ite c e₀ e₁ => by
    simp only [rename, rename_rename r q c, rename_rename r q e₀, rename_rename r q e₁]
  | _, _, _, _, r, q, .pair e₁ e₂ => by simp only [rename, rename_rename r q e₁, rename_rename r q e₂]
  | _, _, _, _, r, q, .fst e => by simp only [rename, rename_rename r q e]
  | _, _, _, _, r, q, .snd e => by simp only [rename, rename_rename r q e]
  | _, _, _, _, r, q, .letS e t => by
    simp only [rename, rename_rename r q e, rename_rename (Ren.lift r) (Ren.lift q) t, Ren.lift_comp]
  | _, _, _, _, r, q, .letN e t => by
    simp only [rename, rename_rename r q e, rename_rename (Ren.lift r) (Ren.lift q) t, Ren.lift_comp]

theorem Image.rename_rename (r : Ren Γ Δ) (q : Ren Δ Θ) {b : Bind} (i : Image Γ b) :
    (i.rename r).rename q = i.rename fun x => q (r x) := by
  cases i with
  | name y => rfl
  | term u => exact congrArg Image.term (Insert.rename_rename r q u)

/-- Below a binder, to rename after a substitution is one substitution. -/
theorem Sub.lift_rename (σ : Sub Γ Δ) (q : Ren Δ Θ) {c : Bind} :
    @Eq (Sub (c :: Γ) (c :: Θ)) (fun x => (Sub.lift σ x).rename (Ren.lift q))
      (Sub.lift fun x => (σ x).rename q) := by
  funext b x
  cases x with
  | here => rfl
  | there x =>
    exact (Image.rename_rename .there (Ren.lift q) (σ x)).trans (Image.rename_rename q .there (σ x)).symm

/-- **To rename after a substitution is to rename what is put in.** -/
theorem rename_subst : ∀ {Γ Δ Θ : Ctx} {a : Ty} (σ : Sub Γ Δ) (q : Ren Δ Θ) (e : Tm Γ a),
    rename q (subst σ e) = subst (fun x => (σ x).rename q) e
  | _, _, _, _, _, _, .lit _ => rfl
  | _, _, _, _, σ, q, .var x => by
    simp only [rename, subst]
    cases σ x; rfl
  | _, _, _, _, σ, q, .call x => by
    simp only [subst]
    cases σ x <;> rfl
  | _, _, _, _, σ, q, .choice _ e₀ e₁ => by simp only [rename, subst, rename_subst σ q e₀, rename_subst σ q e₁]
  | _, _, _, _, σ, q, .ite c e₀ e₁ => by
    simp only [rename, subst, rename_subst σ q c, rename_subst σ q e₀, rename_subst σ q e₁]
  | _, _, _, _, σ, q, .pair e₁ e₂ => by simp only [rename, subst, rename_subst σ q e₁, rename_subst σ q e₂]
  | _, _, _, _, σ, q, .fst e => by simp only [rename, subst, rename_subst σ q e]
  | _, _, _, _, σ, q, .snd e => by simp only [rename, subst, rename_subst σ q e]
  | _, _, _, _, σ, q, .letS e t => by
    simp only [rename, subst, rename_subst σ q e, rename_subst (Sub.lift σ) (Ren.lift q) t, Sub.lift_rename]
  | _, _, _, _, σ, q, .letN e t => by
    simp only [rename, subst, rename_subst σ q e, rename_subst (Sub.lift σ) (Ren.lift q) t, Sub.lift_rename]

theorem Sub.lift_name (r : Ren Γ Δ) {c : Bind} :
    @Eq (Sub (c :: Γ) (c :: Δ)) (Sub.lift fun x => .name (r x)) (fun x => .name (Ren.lift r x)) := by
  funext b x
  cases x <;> rfl

/-- A substitution of names for names is a renaming. -/
theorem subst_name : ∀ {Γ Δ : Ctx} {a : Ty} (r : Ren Γ Δ) (e : Tm Γ a), subst (fun x => .name (r x)) e = rename r e
  | _, _, _, _, .lit _ | _, _, _, _, .var _ | _, _, _, _, .call _ => rfl
  | _, _, _, r, .choice _ e₀ e₁ => by simp only [rename, subst, subst_name r e₀, subst_name r e₁]
  | _, _, _, r, .ite c e₀ e₁ => by simp only [rename, subst, subst_name r c, subst_name r e₀, subst_name r e₁]
  | _, _, _, r, .pair e₁ e₂ => by simp only [rename, subst, subst_name r e₁, subst_name r e₂]
  | _, _, _, r, .fst e => by simp only [rename, subst, subst_name r e]
  | _, _, _, r, .snd e => by simp only [rename, subst, subst_name r e]
  | _, _, _, r, .letS e t => by simp only [rename, subst, Sub.lift_name, subst_name r e, subst_name (Ren.lift r) t]
  | _, _, _, r, .letN e t => by simp only [rename, subst, Sub.lift_name, subst_name r e, subst_name (Ren.lift r) t]

theorem subst_id (e : Tm Γ a) : subst (fun x => .name x) e = e := (subst_name (fun x => x) e).trans (rename_id e)

theorem Sub.lift_comp (r : Ren Γ Δ) (σ : Sub Δ Θ) {c : Bind} :
    @Eq (Sub (c :: Γ) (c :: Θ)) (fun x => Sub.lift σ (Ren.lift r x)) (Sub.lift fun x => σ (r x)) := by
  funext b x
  cases x <;> rfl

/-- To substitute after a renaming. -/
theorem subst_rename : ∀ {Γ Δ Θ : Ctx} {a : Ty} (r : Ren Γ Δ) (σ : Sub Δ Θ) (e : Tm Γ a),
    subst σ (rename r e) = subst (fun x => σ (r x)) e
  | _, _, _, _, _, _, .lit _ | _, _, _, _, _, _, .var _ | _, _, _, _, _, _, .call _ => rfl
  | _, _, _, _, r, σ, .choice _ e₀ e₁ => by simp only [rename, subst, subst_rename r σ e₀, subst_rename r σ e₁]
  | _, _, _, _, r, σ, .ite c e₀ e₁ => by
    simp only [rename, subst, subst_rename r σ c, subst_rename r σ e₀, subst_rename r σ e₁]
  | _, _, _, _, r, σ, .pair e₁ e₂ => by simp only [rename, subst, subst_rename r σ e₁, subst_rename r σ e₂]
  | _, _, _, _, r, σ, .fst e => by simp only [rename, subst, subst_rename r σ e]
  | _, _, _, _, r, σ, .snd e => by simp only [rename, subst, subst_rename r σ e]
  | _, _, _, _, r, σ, .letS e t => by
    simp only [rename, subst, subst_rename r σ e, subst_rename (Ren.lift r) (Sub.lift σ) t, Sub.lift_comp]
  | _, _, _, _, r, σ, .letN e t => by
    simp only [rename, subst, subst_rename r σ e, subst_rename (Ren.lift r) (Sub.lift σ) t, Sub.lift_comp]

/-! ## Closed programs -/

/-- A closed program has no names to rename. -/
def closed : Ren [] Γ := fun x => nomatch x

/-- **Weakening**: a closed program in any context. -/
def weak (e : Tm [] a) : Tm Γ a := rename closed e

/-- A closed program stays what it is below any number of binders. -/
theorem rename_weak (r : Ren Γ Δ) (e : Tm [] a) : rename r (weak e) = weak e :=
  (rename_rename closed r e).trans (congrArg (fun q : Ren [] Δ => rename q e) (by funext b x; cases x))

theorem subst_weak (σ : Sub Γ Δ) (e : Tm [] a) : subst σ (weak e) = weak e :=
  (subst_rename closed σ e).trans <| (congrArg (fun q : Sub [] Δ => subst q e) (by funext b x; cases x)).trans
    (subst_name closed e)

theorem weak_closed (e : Tm [] a) : weak e = e :=
  (congrArg (fun q : Ren [] [] => rename q e) (by funext b x; cases x)).trans (rename_id e)

/-- A program that doesn't use the name is left alone. -/
theorem inst_there (t : Tm Γ b) (e : Tm Γ a) : inst (rename .there t) e = t :=
  (subst_rename _ _ t).trans (subst_id t)

end Cleap.Trace.Insert
