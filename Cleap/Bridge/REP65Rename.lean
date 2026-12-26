import Cleap.Bridge.REP65Classes

/-!
# Cleap.Bridge.REP65Rename: renaming a form of classes (step REP65)

doc/TASK-LEAN-AFTER-811.md, "REP65"; doc/DESIGN.md D24, Q22. Step REP57 shows that a pattern with place names has to choose its
names again after a renaming. The form of `Cleap/Bridge/REP65Classes.lean` doesn't.

* `ident`, `Ren.comp`, `Ren.inv`: renamings are closed under these. `rename π F`: the renamed form.
* **`form_ren`**: the form of the renamed constraints is the renamed form.
* `rename_ident`, `rename_comp`, `rename_inv`: the laws. `holds_rename`, `rename_valid`: the solutions and the invariant follow.
* **`toPat_rename`**: the ordered pattern of the renamed form is the renamed pattern with its names chosen again, and
  `toPat_commutes_iff` says when choosing again changes nothing. So `toPat` is the one step that needs it.
-/

namespace Cleap.REP65

open Cleap.REP37 (Two Kind Inputs Var)
open Cleap.REP48 Cleap.REP57

variable {Δ Δ' Δ'' : List Kind}

/-! ## Renamings compose and can be undone -/

def ident : Ren Δ Δ := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl, fun _ => false⟩

/-- First `π`, then `σ`. -/
def comp (π : Ren Δ Δ') (σ : Ren Δ' Δ'') : Ren Δ Δ'' where
  to x := σ.to (π.to x)
  back z := π.back (σ.back z)
  back_to x := by rw [σ.back_to, π.back_to]
  to_back z := by rw [π.to_back, σ.to_back]
  flip x := π.flip x ^^ σ.flip (π.to x)

def inv (π : Ren Δ Δ') : Ren Δ' Δ := ⟨π.back, π.to, π.to_back, π.back_to, fun y => π.flip (π.back y)⟩

theorem pos_ident (p : Pos Δ) : ident.pos p = p := by cases p <;> rfl

theorem pos_comp (π : Ren Δ Δ') (σ : Ren Δ' Δ'') (p : Pos Δ) : (comp π σ).pos p = σ.pos (π.pos p) := by
  cases p with
  | bit x => rfl
  | fst x | snd x =>
    simp only [Ren.pos, comp]
    cases π.flip x <;> cases hs : σ.flip (π.to x) <;> simp only [Bool.xor, cond, hs, bne, BEq.beq, decide] <;> rfl

theorem inv_pos (π : Ren Δ Δ') (p : Pos Δ) : (inv π).pos (π.pos p) = p := by
  cases p with
  | bit x => exact congrArg Pos.bit (π.back_to x)
  | fst x | snd x =>
    simp only [Ren.pos]
    cases hf : π.flip x <;> simp only [cond, inv, π.back_to, hf]

theorem pos_inv (π : Ren Δ Δ') (q : Pos Δ') : π.pos ((inv π).pos q) = q := by
  obtain ⟨p, rfl⟩ := π.pos_onto q
  rw [inv_pos]

/-! ## Renaming a form -/

/-- **A place is in the renamed class if it was in the class before.** Nothing is chosen. -/
def Slot.ren (π : Ren Δ Δ') : Slot Δ → Slot Δ'
  | .lit b => .lit b
  | .cls m => .cls fun q => m ((inv π).pos q)

def Cell.ren (π : Ren Δ Δ') (f : Bool) : {κ : Kind} → Cell Δ κ → Cell Δ' κ
  | _, .bit s => .bit (s.ren π)
  | _, .open => .open
  | _, .none => .none
  | _, .two a b => bif f then .two (b.ren π) (a.ren π) else .two (a.ren π) (b.ren π)

/-- Whether the bits of an unknown change places. For a single bit there is nothing to change. -/
def flips (π : Ren Δ Δ') : {κ : Kind} → Var Δ κ → Bool
  | .bit, _ => false
  | .two, x => π.flip x

/-- **The renamed form.** -/
def rename (π : Ren Δ Δ') (F : Form Δ) : Form Δ' := ⟨fun y => (F.cell (π.back y)).ren π (flips π (π.back y))⟩

theorem cell_rename (π : Ren Δ Δ') (F : Form Δ) {κ : Kind} (x : Var Δ κ) :
    (rename π F).cell (π.to x) = (F.cell x).ren π (flips π x) := by
  show (F.cell (π.back (π.to x))).ren π (flips π (π.back (π.to x))) = _
  rw [π.back_to]

theorem at_rename (π : Ren Δ Δ') (F : Form Δ) (p : Pos Δ) : (rename π F).at (π.pos p) = (F.at p).map (Slot.ren π) := by
  cases p with
  | bit x => simp only [Ren.pos, Form.at, cell_rename]; cases F.cell x; rfl
  | fst x | snd x =>
    simp only [Ren.pos]
    cases hf : π.flip x <;> simp only [cond, Form.at, cell_rename, flips, hf] <;> cases F.cell x <;> rfl

/-- **The questions of a client follow the renaming.** -/
theorem shape_rename (π : Ren Δ Δ') (F : Form Δ) (x : Var Δ .two) : (rename π F).shape (π.to x) = F.shape x := by
  simp only [Form.shape, cell_rename]
  cases F.cell x <;> cases flips π x <;> rfl

theorem forced_rename (π : Ren Δ Δ') (F : Form Δ) (p : Pos Δ) : (rename π F).forced (π.pos p) = F.forced p := by
  simp only [Form.forced, at_rename]
  cases F.at p with
  | none => rfl
  | some s => cases s <;> rfl

theorem joined_rename (π : Ren Δ Δ') (F : Form Δ) (p q : Pos Δ) : (rename π F).joined (π.pos p) (π.pos q) = F.joined p q := by
  simp only [Form.joined, at_rename]
  cases F.at p with
  | none => rfl
  | some s => cases s with
    | lit b => rfl
    | cls m => exact congrArg m (inv_pos π q)

theorem rename_valid (π : Ren Δ Δ') {F : Form Δ} (hF : Valid F) : Valid (rename π F) := by
  have key : ∀ {p : Pos Δ} {m' : Pos Δ' → Bool}, (rename π F).at (π.pos p) = some (.cls m') →
      ∃ m, F.at p = some (.cls m) ∧ m' = fun q => m ((inv π).pos q) := by
    intro p m' h
    rw [at_rename] at h
    obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.mp h
    cases s with
    | lit b => cases e
    | cls m => cases e; exact ⟨m, hs, rfl⟩
  constructor
  · intro p' m' h
    obtain ⟨p, rfl⟩ := π.pos_onto p'
    obtain ⟨m, hm, rfl⟩ := key h
    show m ((inv π).pos (π.pos p)) = true
    rw [inv_pos]; exact hF.own hm
  · intro p' q' m' h hq
    obtain ⟨p, rfl⟩ := π.pos_onto p'
    obtain ⟨q, rfl⟩ := π.pos_onto q'
    obtain ⟨m, hm, rfl⟩ := key h
    have hq : m ((inv π).pos (π.pos q)) = true := hq
    rw [inv_pos] at hq
    rw [at_rename, hF.closed hm hq]; rfl

/-! ## The laws -/

/-- Two forms are equal if they answer alike at every renamed place. -/
theorem ext_ren (π : Ren Δ Δ') {F G : Form Δ'} (hs : ∀ x, F.shape (π.to x) = G.shape (π.to x))
    (hf : ∀ p, F.forced (π.pos p) = G.forced (π.pos p)) (hj : ∀ p q,
        F.joined (π.pos p) (π.pos q) = G.joined (π.pos p) (π.pos q)) :
    F = G :=
  eq_of_agree ⟨fun y => π.to_back y ▸ hs (π.back y), fun p => pos_inv π p ▸ hf ((inv π).pos p),
    fun p q => pos_inv π p ▸ pos_inv π q ▸ hj ((inv π).pos p) ((inv π).pos q)⟩

theorem rename_ident (F : Form Δ) : rename ident F = F :=
  ext_ren ident (shape_rename ident F) (fun p => (forced_rename ident F p).trans (congrArg F.forced (pos_ident p).symm))
    fun p q => (joined_rename ident F p q).trans (by rw [pos_ident, pos_ident])

theorem rename_comp (π : Ren Δ Δ') (σ : Ren Δ' Δ'') (F : Form Δ) : rename (comp π σ) F = rename σ (rename π F) :=
  ext_ren (comp π σ)
    (fun x => (shape_rename _ F x).trans ((shape_rename π F x).symm.trans (shape_rename σ _ (π.to x)).symm))
    (fun p => (forced_rename _ F p).trans (by rw [pos_comp, forced_rename, forced_rename]))
    fun p q => (joined_rename _ F p q).trans (by rw [pos_comp, pos_comp, joined_rename, joined_rename])

theorem shape_inv (π : Ren Δ Δ') (F : Form Δ') (x : Var Δ .two) : (rename (inv π) F).shape x = F.shape (π.to x) := by
  have h : (rename (inv π) F).shape (π.back (π.to x)) = F.shape (π.to x) := shape_rename (inv π) F (π.to x)
  rw [π.back_to] at h; exact h

theorem forced_inv (π : Ren Δ Δ') (F : Form Δ') (p : Pos Δ) : (rename (inv π) F).forced p = F.forced (π.pos p) := by
  have h := forced_rename (inv π) F (π.pos p)
  rw [inv_pos] at h; exact h

theorem joined_inv (π : Ren Δ Δ') (F : Form Δ') (p q : Pos Δ) :
    (rename (inv π) F).joined p q = F.joined (π.pos p) (π.pos q) := by
  have h := joined_rename (inv π) F (π.pos p) (π.pos q)
  rw [inv_pos, inv_pos] at h; exact h

/-- **A renaming can be undone**, on either side. -/
theorem rename_inv (π : Ren Δ Δ') (F : Form Δ) : rename (inv π) (rename π F) = F :=
  eq_of_agree ⟨fun x => (shape_inv π _ x).trans (shape_rename π F x), fun p => (forced_inv π _ p).trans (forced_rename π F p),
    fun p q => (joined_inv π _ p q).trans (joined_rename π F p q)⟩

theorem inv_rename (π : Ren Δ Δ') (F : Form Δ') : rename π (rename (inv π) F) = F :=
  ext_ren π (fun x => (shape_rename π _ x).trans (shape_inv π F x)) (fun p => (forced_rename π _ p).trans (forced_inv π F p))
    fun p q => (joined_rename π _ p q).trans (joined_inv π F p q)

/-! ## The form follows every renaming -/

/-- **The form of a renamed pattern is the renamed form**, whatever the names of the pattern are. -/
theorem ofPat_pat (π : Ren Δ Δ') (P : Pat Δ) : ofPat (π.pat P) = rename π (ofPat P) := by
  have key : ∀ t : Term Δ, slotOf (π.pat P) (swapT π.pos t) = (slotOf P t).ren π := by
    intro t
    cases t with
    | lit b => rfl
    | name n =>
      refine congrArg Slot.cls (funext fun q' => decide_eq_decide.mpr ?_)
      obtain ⟨q, rfl⟩ := π.pos_onto q'
      rw [inv_pos]
      constructor
      · intro h
        obtain ⟨p, hp, e⟩ := π.pat_name h
        rw [hp, ← inv_pos π p, e, inv_pos]
      · intro h
        rw [π.at_pat, h]; rfl
  refine form_ext fun {κ} y => ?_
  rw [← π.to_back y, cell_rename]
  generalize π.back y = x
  show cellOf (π.pat P) ((π.pat P).get (π.to x)) = (cellOf P (P.get x)).ren π (flips π x)
  cases κ with
  | bit =>
    rw [π.pat_bit]
    cases P.get x with
    | bit t => exact congrArg Cell.bit (key t)
  | two =>
    rw [π.pat_two]
    show _ = (cellOf P (P.get x)).ren π (π.flip x)
    cases P.get x with
    | «open» | none => rfl
    | two a b => cases π.flip x <;> show Cell.two _ _ = Cell.two _ _ <;> rw [key, key]

/-- **Rename the constraints or the form: the result is the same.** -/
theorem form_ren (π : Ren Δ Δ') (cs : List (Con Δ)) : form (cs.map π.con) = (form cs).map (rename π) := by
  rw [form_normal, form_normal, normal_ren]
  cases normal cs with
  | none => rfl
  | some P => exact congrArg some ((ofPat_tidy _).trans (ofPat_pat π P))

/-- **The solutions of a renamed form** are the renamed solutions. -/
theorem holds_rename (π : Ren Δ Δ') {F : Form Δ} (hF : Valid F) (ρ : Inputs Δ') : Holds (rename π F) ρ ↔ Holds F (π.pull ρ) := by
  have hP := toPat_solved hF
  rw [← ofPat_toPat hF, ← ofPat_pat, holds_ofPat (π.pat_solved hP), holds_ofPat hP, π.fits_pat]

/-! ## Where an order still needs the names chosen again -/

/-- **Only the way back to an ordered pattern does.** -/
theorem toPat_rename (π : Ren Δ Δ') {F : Form Δ} (hF : Valid F) : toPat (rename π F) = tidy (π.pat (toPat F)) := by
  have hP := toPat_solved hF
  rw [← toPat_ofPat_tidy (π.pat_solved hP), ofPat_pat, ofPat_toPat hF]

/-- **The renamed pattern is right as it is exactly if the first place of each class stays the first.** -/
theorem toPat_commutes_iff (π : Ren Δ Δ') {F : Form Δ} (hF : Valid F) :
    toPat (rename π F) = π.pat (toPat F) ↔ ∀ p q m, F.at p = some (.cls m) → m q = true →
      (π.pos (head m p)).idx ≤ (π.pos q).idx := by
  have hP := toPat_solved hF
  rw [toPat_rename π hF]
  constructor
  · intro e p q m hp hq
    have hl : Least (π.pat (toPat F)) := e ▸ tidy_least _
    refine hl _ _ ?_
    rw [π.at_pat, at_toPat, hF.closed hp hq]
    exact congrArg (fun n => some (Term.name (π.pos n))) ((head_spec hq p).2.2 q)
  · intro h
    refine tidy_same (π.pat_solved hP) fun n q' hq => ?_
    obtain ⟨q, rfl⟩ := π.pos_onto q'
    obtain ⟨p, hp, rfl⟩ := π.pat_name hq
    obtain ⟨m, hm, rfl⟩ := toPat_name hp
    exact h q q m hm (hF.own hm)

end Cleap.REP65
