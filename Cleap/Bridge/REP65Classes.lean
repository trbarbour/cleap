import Cleap.Bridge.REP57Rename

/-!
# Cleap.Bridge.REP65Classes: a normal form that follows every renaming (step REP65)

doc/TASK-LEAN-AFTER-811.md, "REP65"; doc/DESIGN.md D24, Q22. The normal form of step REP57 names each free class by its first
place. A renaming can make another place the first one, and no other choice of a name helps. Here a class has no name: the form
holds the class itself, as a test of membership.

* `Slot`, `Cell`, `Form`: what a place, an unknown and a list of constraints say. `Form.shape`, `forced`, `joined`: the three
  questions that a client can ask. **`eq_of_agree`**: forms with the same answers are equal. `Form.same`: a test of that.
* `Holds`: the solutions of a form, without a name. `Valid`: each place is in its class, and all places of a class have it.
* `ofPat`, `toPat`: from an ordered pattern and back. **`toPat_ofPat`**, **`ofPat_toPat`**: they are inverses, between solved
  patterns with least names and valid forms. Only `toPat` uses the order of the places.
* `form cs`: the form of a list of constraints, or none. **`form_iff`**: equal exactly if the solutions are.
  **`valid_unique`**: a valid form is determined by its solutions.
-/

namespace Cleap.REP65

open Cleap.REP37 (Two Kind Inputs Var)
open Cleap.REP48 Cleap.REP57

variable {Δ : List Kind}

/-! ## The form -/

/-- **What is known about a bit**: it is given, or it is free and equal to the bits of its class. -/
inductive Slot (Δ : List Kind) : Type
  | lit (b : Bool)
  | cls (mem : Pos Δ → Bool)

/-- What is known about an unknown. -/
inductive Cell (Δ : List Kind) : Kind → Type
  | bit (s : Slot Δ) : Cell Δ .bit
  | «open» : Cell Δ .two
  | none : Cell Δ .two
  | two (a b : Slot Δ) : Cell Δ .two

/-- **The form**: a cell for each unknown. No order and no name is in it. -/
structure Form (Δ : List Kind) where
  cell : ∀ {κ : Kind}, Var Δ κ → Cell Δ κ

theorem form_ext {F G : Form Δ} (h : ∀ {κ : Kind} (x : Var Δ κ), F.cell x = G.cell x) : F = G := by
  obtain ⟨f⟩ := F; obtain ⟨g⟩ := G
  have : @f = @g := by funext κ x; exact h x
  cases this; rfl

def Form.at (F : Form Δ) : Pos Δ → Option (Slot Δ)
  | .bit x => match F.cell x with
    | .bit s => some s
  | .fst x => match F.cell x with
    | .two a _ => some a
    | _ => none
  | .snd x => match F.cell x with
    | .two _ b => some b
    | _ => none

/-! ## What a client can ask -/

inductive Shape
  | «open» | none | two
  deriving DecidableEq

/-- Is an unknown open, `none` or `two`? -/
def Form.shape (F : Form Δ) (x : Var Δ .two) : Shape := match F.cell x with
  | .open => .open
  | .none => .none
  | .two _ _ => .two

/-- Which bit is a place forced to have? -/
def Form.forced (F : Form Δ) (p : Pos Δ) : Option Bool := match F.at p with
  | some (.lit b) => some b
  | _ => none

/-- Is a place in the free class of another one? -/
def Form.joined (F : Form Δ) (p q : Pos Δ) : Bool := match F.at p with
  | some (.cls m) => m q
  | _ => false

/-- **The two forms answer every question in the same way.** -/
def Agree (F G : Form Δ) : Prop :=
  (∀ x, F.shape x = G.shape x) ∧ (∀ p, F.forced p = G.forced p) ∧ ∀ p q, F.joined p q = G.joined p q

theorem slot_eq {s s' : Slot Δ}
    (h₁ : (match some s with | some (.lit b) => some b | _ => none)
      = (match some s' with | some (.lit b) => some b | _ => none))
    (h₂ : ∀ q, (match some s with | some (.cls m) => m q | _ => false)
      = (match some s' with | some (.cls m) => m q | _ => false)) :
    s = s' := by
  cases s <;> cases s' <;> first
    | (cases h₁; done)
    | (cases h₁; rfl)
    | exact congrArg _ (funext h₂)

/-- **Forms with the same answers are equal.** -/
theorem eq_of_agree {F G : Form Δ} (h : Agree F G) : F = G := by
  obtain ⟨hs, hf, hj⟩ := h
  refine form_ext fun {κ} x => ?_
  cases κ with
  | bit =>
    have h₁ := hf (.bit x)
    have h₂ := hj (.bit x)
    simp only [Form.forced, Form.joined, Form.at] at h₁ h₂
    cases he : F.cell x; cases hg : G.cell x
    rw [he, hg] at h₁ h₂
    exact congrArg _ (slot_eq h₁ h₂)
  | two =>
    have h₀ := hs x
    have h₁ := hf (.fst x)
    have h₂ := hj (.fst x)
    have h₃ := hf (.snd x)
    have h₄ := hj (.snd x)
    simp only [Form.shape, Form.forced, Form.joined, Form.at] at h₀ h₁ h₂ h₃ h₄
    cases he : F.cell x <;> cases hg : G.cell x <;> rw [he, hg] at h₀ <;> first
      | rfl
      | (cases h₀; done)
      | (rw [he, hg] at h₁ h₂ h₃ h₄; rw [slot_eq h₁ h₂, slot_eq h₃ h₄])

/-- **A test of equality** that asks each question once. -/
def Form.same (F G : Form Δ) : Bool :=
  (wholes Δ).all (fun x => decide (F.shape x = G.shape x)) && (places Δ).all fun p =>
    decide (F.forced p = G.forced p) && (places Δ).all fun q => F.joined p q == G.joined p q

theorem same_iff (F G : Form Δ) : F.same G = true ↔ F = G := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    have hp := fun p => Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₂ p (mem_places p))
    exact eq_of_agree ⟨fun x => of_decide_eq_true (List.all_eq_true.mp h₁ x (mem_wholes x)), fun p => of_decide_eq_true (hp p).1,
      fun p q => eq_of_beq (List.all_eq_true.mp (hp p).2 q (mem_places q))⟩
  · rintro rfl
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun _ _ => decide_eq_true rfl, List.all_eq_true.mpr fun _ _ =>
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, List.all_eq_true.mpr fun _ _ => beq_self_eq_true _⟩⟩

instance : DecidableEq (Form Δ) := fun F G => decidable_of_iff _ (same_iff F G)

/-! ## The solutions of a form -/

/-- A bit is as the slot says: the given one, or that of every place of the class. -/
def Slot.Says (ρ : Inputs Δ) : Slot Δ → Bool → Prop
  | .lit b, v => v = b
  | .cls m, v => ∀ q, m q = true → REP48.read ρ q = some v

def Cell.Says (ρ : Inputs Δ) : {κ : Kind} → Cell Δ κ → κ.Val → Prop
  | _, .bit s, v => s.Says ρ v
  | _, .open, _ => True
  | _, .none, v => v = Two.none
  | _, .two a b, v => ∃ v₁ v₂, v = Two.two v₁ v₂ ∧ a.Says ρ v₁ ∧ b.Says ρ v₂

/-- **The inputs are a solution of the form.** -/
def Holds (F : Form Δ) (ρ : Inputs Δ) : Prop := ∀ {κ : Kind} (x : Var Δ κ), (F.cell x).Says ρ (ρ.get x)

/-- **Each place is in its class, and every place of a class has that class.** -/
structure Valid (F : Form Δ) : Prop where
  own : ∀ {p m}, F.at p = some (.cls m) → m p = true
  closed : ∀ {p q m}, F.at p = some (.cls m) → m q = true → F.at q = some (.cls m)

/-! ## From an ordered pattern -/

/-- A name becomes the test for the places that have it. Which name it is doesn't matter. -/
def slotOf (P : Pat Δ) : Term Δ → Slot Δ
  | .lit b => .lit b
  | .name n => .cls fun q => decide (P.at q = some (.name n))

def cellOf (P : Pat Δ) : {κ : Kind} → Entry Δ κ → Cell Δ κ
  | _, .bit t => .bit (slotOf P t)
  | _, .open => .open
  | _, .none => .none
  | _, .two a b => .two (slotOf P a) (slotOf P b)

/-- **The form of a pattern.** -/
def ofPat (P : Pat Δ) : Form Δ := ⟨fun x => cellOf P (P.get x)⟩

theorem at_ofPat (P : Pat Δ) (q : Pos Δ) : (ofPat P).at q = (P.at q).map (slotOf P) := by
  cases q with
  | bit x => simp only [Form.at, ofPat, Row.at]; cases P.get x; rfl
  | fst x | snd x => simp only [Form.at, ofPat, Row.at]; cases P.get x <;> rfl

theorem ofPat_cls {P : Pat Δ} {p : Pos Δ} {m : Pos Δ → Bool} (h : (ofPat P).at p = some (.cls m)) :
    ∃ n, P.at p = some (.name n) ∧ m = fun q => decide (P.at q = some (.name n)) := by
  rw [at_ofPat] at h
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp h
  cases t with
  | lit b => cases e
  | name n => cases e; exact ⟨n, ht, rfl⟩

theorem ofPat_valid (P : Pat Δ) : Valid (ofPat P) where
  own h := by obtain ⟨n, hn, rfl⟩ := ofPat_cls h; exact decide_eq_true hn
  closed h hq := by
    obtain ⟨n, _, rfl⟩ := ofPat_cls h
    rw [at_ofPat, of_decide_eq_true hq]; rfl

/-- **Another choice of the names gives the same form.** -/
theorem ofPat_tidy (P : Pat Δ) : ofPat (tidy P) = ofPat P := by
  have key : ∀ {q : Pos Δ} {t : Term Δ}, P.at q = some t → slotOf (tidy P) (swapT (first P) t) = slotOf P t := by
    intro q t ht
    cases t with
    | lit b => rfl
    | name n =>
      refine congrArg _ (funext fun r => decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [at_tidy, h]; rfl⟩)
      obtain ⟨m, hm, e⟩ := at_tidy_name h
      have h₁ := (first_spec ht).1
      rw [e, (first_spec hm).1] at h₁
      exact hm.trans h₁
  refine form_ext fun {κ} x => ?_
  show cellOf (tidy P) ((tidy P).get x) = cellOf P (P.get x)
  rw [get_tidy]
  cases κ with
  | bit =>
    have h := @key (.bit x)
    simp only [Row.at] at h
    cases he : P.get x with
    | bit t => rw [he] at h; exact congrArg _ (h rfl)
  | two =>
    have h := @key (.fst x)
    have h' := @key (.snd x)
    simp only [Row.at] at h h'
    cases he : P.get x with
    | «open» | none => rfl
    | two a b => rw [he] at h h'; show Cell.two _ _ = Cell.two _ _; rw [h rfl, h' rfl]

/-- **The form of a solved pattern has the solutions of the pattern.** -/
theorem holds_ofPat {P : Pat Δ} (hP : Solved P) (ρ : Inputs Δ) : Holds (ofPat P) ρ ↔ Fits P ρ := by
  -- A slot says of a bit what the term does, if that bit is what the inputs have at its place.
  have to : ∀ {p : Pos Δ} {t : Term Δ} {v : Bool}, P.at p = some t → (slotOf P t).Says ρ v → v = t.val (envOf ρ) := by
    intro p t v ht h
    cases t with
    | lit b => exact h
    | name n =>
      have h : REP48.read ρ n = some v := h n (decide_eq_true (hP n p ht))
      show v = (REP48.read ρ n).getD false
      rw [h]; rfl
  have back : ∀ {t : Term Δ}, Fits P ρ → (slotOf P t).Says ρ (t.val (envOf ρ)) := by
    intro t hf
    cases t with
    | lit b => exact rfl
    | name n => exact fun q hq => read_fits hf (of_decide_eq_true hq)
  constructor
  · intro h κ x
    have hx : (cellOf P (P.get x)).Says ρ (ρ.get x) := h x
    unfold Entry.Holds
    cases κ with
    | bit =>
      have h := @to (.bit x)
      simp only [Row.at] at h
      cases he : P.get x with
      | bit t => rw [he] at h hx; exact h rfl hx
    | two =>
      have h := @to (.fst x)
      have h' := @to (.snd x)
      simp only [Row.at] at h h'
      cases he : P.get x with
      | «open» => rfl
      | none => rw [he] at hx; exact hx
      | two a b =>
        rw [he] at h h' hx
        obtain ⟨v₁, v₂, e, h₁, h₂⟩ := hx
        rw [e, h rfl h₁, h' rfl h₂]; rfl
  · intro hf κ x
    have hx : ρ.get x = (P.get x).val (envOf ρ) x := hf x
    show (cellOf P (P.get x)).Says ρ (ρ.get x)
    rw [hx]
    cases P.get x with
    | bit t => exact back hf
    | «open» => exact trivial
    | none => exact rfl
    | two a b => exact ⟨_, _, rfl, back hf, back hf⟩

/-! ## Back to an ordered pattern -/

/-- **The first place of a class**, in the order of step REP57. The default is never used in a valid form. -/
def head (m : Pos Δ → Bool) (p : Pos Δ) : Pos Δ := ((places Δ).find? m).getD p

theorem head_spec {m : Pos Δ → Bool} {q : Pos Δ} (h : m q = true) (p : Pos Δ) :
    m (head m p) = true ∧ (head m p).idx ≤ q.idx ∧ ∀ p', head m p' = head m p := by
  obtain ⟨r, h₁, h₂, h₃⟩ := find_first (places_sorted Δ) (mem_places q) h
  unfold head
  simp only [h₁, Option.getD_some]
  exact ⟨h₂, h₃, fun _ => trivial⟩

def termOf (p : Pos Δ) : Slot Δ → Term Δ
  | .lit b => .lit b
  | .cls m => .name (head m p)

def entryOf : {κ : Kind} → Var Δ κ → Cell Δ κ → Entry Δ κ
  | _, x, .bit s => .bit (termOf (.bit x) s)
  | _, _, .open => .open
  | _, _, .none => .none
  | _, x, .two a b => .two (termOf (.fst x) a) (termOf (.snd x) b)

/-- **The ordered pattern of a form**: each class gets the name of its first place. -/
def toPat (F : Form Δ) : Pat Δ := tab fun x => entryOf x (F.cell x)

theorem get_toPat (F : Form Δ) {κ : Kind} (x : Var Δ κ) : (toPat F).get x = entryOf x (F.cell x) := get_tab _ x

theorem at_toPat (F : Form Δ) (q : Pos Δ) : (toPat F).at q = (F.at q).map (termOf q) := by
  cases q with
  | bit x => simp only [Row.at, get_toPat, Form.at]; cases F.cell x; rfl
  | fst x | snd x => simp only [Row.at, get_toPat, Form.at]; cases F.cell x <;> rfl

theorem toPat_name {F : Form Δ} {n q : Pos Δ} (h : (toPat F).at q = some (.name n)) :
    ∃ m, F.at q = some (.cls m) ∧ n = head m q := by
  rw [at_toPat] at h
  obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.mp h
  cases s with
  | lit b => cases e
  | cls m => cases e; exact ⟨m, hs, rfl⟩

theorem toPat_solved {F : Form Δ} (hF : Valid F) : Solved (toPat F) := fun n q h => by
  obtain ⟨m, hm, rfl⟩ := toPat_name h
  obtain ⟨h₁, _, h₃⟩ := head_spec (hF.own hm) q
  rw [at_toPat, hF.closed hm h₁]
  exact congrArg (some <| Term.name ·) (h₃ _)

theorem toPat_least {F : Form Δ} (hF : Valid F) : Least (toPat F) := fun n q h => by
  obtain ⟨m, hm, rfl⟩ := toPat_name h
  exact (head_spec (hF.own hm) q).2.1

/-- **There and back**, from a valid form. -/
theorem ofPat_toPat {F : Form Δ} (hF : Valid F) : ofPat (toPat F) = F := by
  have key : ∀ {q : Pos Δ} {s : Slot Δ}, F.at q = some s → slotOf (toPat F) (termOf q s) = s := by
    intro q s hs
    cases s with
    | lit b => rfl
    | cls m =>
      refine congrArg Slot.cls (funext fun r => ?_)
      obtain ⟨h₁, _, h₃⟩ := head_spec (hF.own hs) q
      cases hr : m r with
      | true =>
        refine decide_eq_true ?_
        rw [at_toPat, hF.closed hs hr]
        exact congrArg (some <| Term.name ·) (h₃ r)
      | false =>
        refine decide_eq_false fun h => ?_
        obtain ⟨m', hm', e⟩ := toPat_name h
        have h' := hF.closed hm' (head_spec (hF.own hm') r).1
        rw [← e, hF.closed hs h₁] at h'
        cases h'
        rw [hF.own hm'] at hr; cases hr
  refine form_ext fun {κ} x => ?_
  show cellOf (toPat F) ((toPat F).get x) = F.cell x
  rw [get_toPat]
  cases κ with
  | bit =>
    have h := @key (.bit x)
    simp only [Form.at] at h
    cases he : F.cell x with
    | bit s => rw [he] at h; exact congrArg _ (h rfl)
  | two =>
    have h := @key (.fst x)
    have h' := @key (.snd x)
    simp only [Form.at] at h h'
    cases he : F.cell x with
    | «open» | none => rfl
    | two a b => rw [he] at h h'; show Cell.two _ _ = Cell.two _ _; rw [h rfl, h' rfl]

/-- **And from a pattern: the way back chooses the least names.** -/
theorem toPat_ofPat_tidy {P : Pat Δ} (hP : Solved P) : toPat (ofPat P) = tidy P := by
  have hv := ofPat_valid P
  refine solved_unique (toPat_solved hv) (tidy_solved P) (fun ρ => ?_) (toPat_least hv) (tidy_least P)
  rw [← holds_ofPat (toPat_solved hv), ofPat_toPat hv, holds_ofPat hP, tidy_fits hP]

/-- **There and back**, from a solved pattern with least names. -/
theorem toPat_ofPat {P : Pat Δ} (hP : Solved P) (hL : Least P) : toPat (ofPat P) = P :=
  (toPat_ofPat_tidy hP).trans (tidy_same hP hL)

/-- **A valid form is determined by its solutions.** -/
theorem valid_unique {F G : Form Δ} (hF : Valid F) (hG : Valid G) (h : ∀ ρ, Holds F ρ ↔ Holds G ρ) : F = G := by
  have hP := toPat_solved hF
  have hQ := toPat_solved hG
  have : toPat F = toPat G := solved_unique hP hQ (fun ρ => by
    rw [← holds_ofPat hP, ← holds_ofPat hQ, ofPat_toPat hF, ofPat_toPat hG]; exact h ρ) (toPat_least hF) (toPat_least hG)
  rw [← ofPat_toPat hF, this, ofPat_toPat hG]

/-! ## The form of a list of constraints -/

/-- **The form of a list of constraints, or none if they contradict each other.** It is read off REP48's pattern, whose names
depend on the order of the constraints. The form doesn't, and no least place is looked for. -/
def form (cs : List (Con Δ)) : Option (Form Δ) := (normalise cs).map ofPat

/-- It is also the form of REP57's normal form. -/
theorem form_normal (cs : List (Con Δ)) : form cs = (normal cs).map ofPat := by
  unfold form normal
  cases normalise cs with
  | none => rfl
  | some P => exact congrArg some (ofPat_tidy P).symm

/-- And REP57's normal form is read off this one. -/
theorem normal_form (cs : List (Con Δ)) : normal cs = (form cs).map toPat := by
  unfold form normal
  cases h : normalise cs with
  | none => rfl
  | some P => exact congrArg some (toPat_ofPat_tidy (normalise_solved h)).symm

theorem form_some {cs : List (Con Δ)} {F : Form Δ} (h : form cs = some F) :
    Valid F ∧ ∀ ρ, cs.all (sat ρ) = true ↔ Holds F ρ := by
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ofPat_valid P, fun ρ => (normalise_fits hP ρ).trans (holds_ofPat (normalise_solved hP) ρ).symm⟩

/-- **No form exactly if nothing satisfies the constraints.** -/
theorem form_none_iff (cs : List (Con Δ)) : form cs = none ↔ ∀ ρ, cs.all (sat ρ) = false :=
  Option.map_eq_none_iff.trans (normalise_none cs)

/-- **The forms are equal exactly if the solutions are**, contradictions included. -/
theorem form_iff (cs cs' : List (Con Δ)) : form cs = form cs' ↔ ∀ ρ, cs.all (sat ρ) = cs'.all (sat ρ) := by
  rw [← normal_iff]
  exact ⟨fun h => by rw [normal_form, normal_form, h], fun h => by rw [form_normal, form_normal, h]⟩

end Cleap.REP65
