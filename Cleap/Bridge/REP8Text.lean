import Cleap.Bridge.REP7Text
library_module bridge

/-!
# Cleap.Bridge.REP8Text: written declarations with a `match` on a pair, as a source term (step REP8)

doc/TASK-LEAN-AFTER-476.md, REP8; doc/DESIGN.md D24, D27, D33, Q22. It extends the written language of step REP7
(`Cleap/Bridge/REP7Text.lean`) by one form,

`match e with | (l, r) => x`

where `e` is a pair of bits, `l` and `r` are names or wildcards, and `x` is a name that the pattern binds.

* **What is written is kept.** `MText.matchPair` has the place of the keyword, both binders with their places, and the
  name in the arm with its place. That it is a projection is said by the rules (`Binds`, `MStands.matchPair`), and
  isn't decided by the reader. `MBlock.occurrences` lists the `match`es, as `MBlock.origins` lists the choices.
* **The theorem of step REP7 with this form** (`MBlock.candidate_iff`): if no two choices were written at one place, the
  candidate is the only term that stands for the text. The premise is needed (`needs_nodup` in `Cleap/Tests/REP8Read.lean`).
* **The projections of the term are the `match`es of the text**, in order, each at the field that its arm names
  (`MBlock.occurrences_proj`). So a term with one projection has it from the one `match`.
* **Nothing changes for the old language** (`Text.resolve_toM`).

The theory takes any number of `match`es, also inside one another. The command `#logic_written_match`
(`Cleap/Bridge/REP8Read.lean`) takes one.
-/

namespace Cleap.Trace

/-! ## The written language -/

/-- One part of the pattern: a name or a wildcard, and how many bytes from the start of the body it stands. -/
inductive Slot where
  | wild (offset : Nat)
  | named (x : String) (offset : Nat)
  deriving DecidableEq, Repr

/-- The name that a part binds, if it binds one. -/
def Slot.name? : Slot → Option String
  | .wild _ => none
  | .named x _ => some x

def Slot.offset : Slot → Nat
  | .wild p => p
  | .named _ p => p

/-- A field of a pair. -/
inductive Side where
  | first | second
  deriving DecidableEq, Repr

/-- The field, as a function of both. -/
def Side.pick {α : Type} : Side → α → α → α
  | .first => fun x _ => x
  | .second => fun _ y => y

/-- The projection of C6's language to this field. -/
def Side.proj {Γ : Ctx} : Side → Tm Γ (.pair .bit .bit) → Tm Γ .bit
  | .first => .fst
  | .second => .snd

/-- A body as written: the forms of `Text`, and a `match` on a pair. -/
inductive MText where
  | lit (b : Bool)
  | name (x : String)
  | choice (offset : Nat) (l r : MText)
  | pair (l r : MText)
  | letIn (x : String) (e body : MText)
  /-- `match e with | (l, r) => x`: the keyword at the byte `offset`, and the `x` of the arm at `arm`. -/
  | matchPair (offset : Nat) (e : MText) (l r : Slot) (x : String) (arm : Nat)
  deriving DecidableEq, Repr

structure MDecl where
  name : String
  type : Ty
  body : MText
  deriving DecidableEq, Repr

/-- The declarations of a block, the query last. -/
structure MBlock where
  defs : List MDecl
  query : MDecl
  deriving DecidableEq, Repr

def MBlock.decls (b : MBlock) : List MDecl := b.defs ++ [b.query]

/-- The offsets of the choices, in the order of the text. -/
def MText.offsets : MText → List Nat
  | .lit _ => []
  | .name _ => []
  | .choice p l r => l.offsets ++ p :: r.offsets
  | .pair l r => l.offsets ++ r.offsets
  | .letIn _ e b => e.offsets ++ b.offsets
  | .matchPair _ e _ _ _ _ => e.offsets

def MText.count : MText → Nat
  | .lit _ => 0
  | .name _ => 0
  | .choice _ l r => l.count + (r.count + 1)
  | .pair l r => l.count + r.count
  | .letIn _ e b => e.count + b.count
  | .matchPair _ e _ _ _ _ => e.count

def moriginsFrom (d : Nat) : List MDecl → List Pos
  | [] => []
  | c :: ds => c.body.offsets.map (Pos.mk d) ++ moriginsFrom (d + 1) ds

/-- **The record of origins** of the choices, in the order of the text. -/
def MBlock.origins (b : MBlock) : List Pos := moriginsFrom 0 b.decls

/-- **Where the choice with the label `s` was written.** Labels begin at 1. -/
def MBlock.originOf (b : MBlock) : Nat → Option Pos
  | 0 => none
  | s + 1 => nth b.origins s

/-! ### The `match`es -/

/-- One written `match`: where it stands, its binders, and what its arm returns. -/
structure Occurrence where
  /-- The declaration and the keyword. -/
  place : Pos
  left : Slot
  right : Slot
  /-- The name in the arm, and its byte. -/
  arm : String
  armAt : Nat
  deriving DecidableEq, Repr

/-- **Which field a name means in the arm**: the innermost binder of the pattern with this name, the right one being
bound last. The reader refuses a pattern that binds a name twice, so the order shows nowhere. -/
inductive Binds : Slot → Slot → String → Side → Prop
  | second {l : Slot} {x : String} {p : Nat} : Binds l (.named x p) x .second
  | first {r : Slot} {x : String} {p : Nat} (h : r.name? ≠ some x) : Binds (.named x p) r x .first

/-- The search for it. -/
def field? (l r : Slot) (x : String) : Option Side :=
  if r.name? = some x then some .second else if l.name? = some x then some .first else none

theorem field?_binds {l r : Slot} {x : String} {σ : Side} (h : field? l r x = some σ) : Binds l r x σ := by
  unfold field? at h
  split at h
  · rename_i hr
    cases h
    cases r with
    | wild => cases hr
    | named y p => cases hr; exact .second
  · rename_i hr
    split at h
    · rename_i hl
      cases h
      cases l with
      | wild => cases hl
      | named y p => cases hl; exact .first hr
    · cases h

theorem Binds.field? {l r : Slot} {x : String} {σ : Side} (h : Binds l r x σ) : field? l r x = some σ := by
  unfold Cleap.Trace.field?
  cases h with
  | second => exact ite_eq_left rfl
  | first h => rw [ite_eq_right h]; exact ite_eq_left rfl

def Occurrence.side? (o : Occurrence) : Option Side := field? o.left o.right o.arm

/-- The `match`es of a body in the declaration `d`, one that is in the scrutinee of another before that other. The
generator numbers its functions `M1`, `M2`, … in this order. That is tested and not proved, and nothing rests on it. -/
def MText.occurrences (d : Nat) : MText → List Occurrence
  | .lit _ => []
  | .name _ => []
  | .choice _ l r => l.occurrences d ++ r.occurrences d
  | .pair l r => l.occurrences d ++ r.occurrences d
  | .letIn _ e b => e.occurrences d ++ b.occurrences d
  | .matchPair p e l r x q => e.occurrences d ++ [⟨⟨d, p⟩, l, r, x, q⟩]

def occurrencesFrom (d : Nat) : List MDecl → List Occurrence
  | [] => []
  | c :: ds => c.body.occurrences d ++ occurrencesFrom (d + 1) ds

/-- **The record of the `match`es** of a block. -/
def MBlock.occurrences (b : MBlock) : List Occurrence := occurrencesFrom 0 b.decls

/-! ## From text to a typed term -/

/-- Why a block has no candidate. -/
inductive MRefusal where
  | unbound (x : String)
  | operands (offset : Nat)
  | declared (name : String)
  /-- What the `match` at this offset takes apart isn't a pair of bits. -/
  | scrutinee (offset : Nat)
  /-- The arm at this offset returns a name from outside the `match`. -/
  | capture (x : String) (offset : Nat)
  deriving DecidableEq, Repr

/-- **The candidate of a body**, its choices numbered from `n` on in the order of the text. -/
def MText.resolve : MText → {Γ : Ctx} → Scope Γ → Nat → Except MRefusal (Typed Γ)
  | .lit b, _, _, _ => .ok ⟨.lit b⟩
  | .name x, _, ρ, _ => match ρ.find? x with
    | none => .error (.unbound x)
    | some ⟨(v : Var _ (.shared _))⟩ => .ok ⟨.var v⟩
    | some ⟨(v : Var _ (.code _))⟩ => .ok ⟨.call v⟩
  | .choice p l r, _, ρ, n => match l.resolve ρ n with
    | .error e => .error e
    | .ok t => match r.resolve ρ (n + l.count + 1) with
      | .error e => .error e
      | .ok u => if h : u.ty = t.ty then .ok ⟨.choice (n + l.count) t.tm (h ▸ u.tm)⟩ else .error (.operands p)
  | .pair l r, _, ρ, n => match l.resolve ρ n with
    | .error e => .error e
    | .ok t => match r.resolve ρ (n + l.count) with
      | .error e => .error e
      | .ok u => .ok ⟨.pair t.tm u.tm⟩
  | .letIn x e b, _, ρ, n => match e.resolve ρ n with
    | .error e => .error e
    | .ok t => match b.resolve (.cons x (.shared t.ty) ρ) (n + e.count) with
      | .error e => .error e
      | .ok u => .ok ⟨.letS t.tm u.tm⟩
  | .matchPair p e l r x q, _, ρ, n => match e.resolve ρ n with
    | .error e => .error e
    | .ok t => if h : t.ty = .pair .bit .bit then
        match field? l r x with
        | some σ => .ok ⟨σ.proj (h ▸ t.tm)⟩
        | none => match ρ.find? x with
          | some _ => .error (.capture x q)
          | none => .error (.unbound x)
      else .error (.scrutinee p)

/-- The candidate of a body that has to be of the declared type. -/
def MDecl.resolve (c : MDecl) {Γ : Ctx} (ρ : Scope Γ) (n : Nat) : Except MRefusal (Tm Γ c.type) :=
  match c.body.resolve ρ n with
  | .error e => .error e
  | .ok t => if h : t.ty = c.type then .ok (h ▸ t.tm) else .error (.declared c.name)

def mresolveFrom (q : MDecl) : List MDecl → {Γ : Ctx} → Scope Γ → Nat → Except MRefusal (Tm Γ q.type)
  | [], _, ρ, n => q.resolve ρ n
  | c :: ds, _, ρ, n => match c.resolve ρ n with
    | .error e => .error e
    | .ok t => match mresolveFrom q ds (.cons c.name (.code c.type) ρ) (n + c.body.count) with
      | .error e => .error e
      | .ok u => .ok (.letN t u)

/-- **The candidate of a block**: a closed term of the query's declared type. -/
def MBlock.candidate (b : MBlock) : Except MRefusal (Tm [] b.query.type) := mresolveFrom b.query b.defs .nil 1

def MBlock.reads (b : MBlock) : Bool := match b.candidate with
  | .ok _ => true
  | .error _ => false

/-- The candidate of a block that has one. The proof is by computation. -/
def MBlock.source (b : MBlock) (h : b.reads = true := by rfl) : Tm [] b.query.type :=
  match hc : b.candidate with
  | .ok t => t
  | .error _ => nomatch (show false = true by rw [MBlock.reads, hc] at h; exact h)

theorem MBlock.source_eq (b : MBlock) (h : b.reads = true) : b.candidate = .ok (b.source h) := by
  unfold MBlock.source
  split
  · assumption
  · rename_i hc; rw [MBlock.reads, hc] at h; cases h

/-! ## What a term must be to stand for a text -/

/-- **`t` stands for the body `w`** of the declaration `d`. As `Stands` of step REP7, with a rule for a `match`. -/
inductive MStands (origin : Nat → Option Pos) (d : Nat) : {Γ : Ctx} → {a : Ty} → Scope Γ → MText → Tm Γ a → Prop
  | lit {Γ : Ctx} {ρ : Scope Γ} (b : Bool) : MStands origin d ρ (.lit b) (.lit b)
  | shared {Γ : Ctx} {ρ : Scope Γ} {a : Ty} {x : String} {v : Var Γ (.shared a)} (h : Refers ρ x v) :
      MStands origin d ρ (.name x) (.var v)
  | run {Γ : Ctx} {ρ : Scope Γ} {a : Ty} {x : String} {v : Var Γ (.code a)} (h : Refers ρ x v) :
      MStands origin d ρ (.name x) (.call v)
  | choice {Γ : Ctx} {ρ : Scope Γ} {a : Ty} {p s : Nat} {l r : MText} {t u : Tm Γ a} (hs : origin s = some ⟨d, p⟩)
      (hl : MStands origin d ρ l t) (hr : MStands origin d ρ r u) :
      MStands origin d ρ (.choice p l r) (.choice s t u)
  | pair {Γ : Ctx} {ρ : Scope Γ} {a b : Ty} {l r : MText} {t : Tm Γ a} {u : Tm Γ b}
      (hl : MStands origin d ρ l t) (hr : MStands origin d ρ r u) : MStands origin d ρ (.pair l r) (.pair t u)
  | letIn {Γ : Ctx} {ρ : Scope Γ} {a b : Ty} {x : String} {e w : MText} {t : Tm Γ a} {u : Tm (.shared a :: Γ) b}
      (he : MStands origin d ρ e t) (hw : MStands origin d (.cons x (.shared a) ρ) w u) :
      MStands origin d ρ (.letIn x e w) (.letS t u)
  /-- **The projection to the field that the arm names.** The scrutinee doesn't see the names of the pattern, and in
  the arm they hide those from outside. -/
  | matchPair {Γ : Ctx} {ρ : Scope Γ} {p q : Nat} {e : MText} {l r : Slot} {x : String} {σ : Side}
      {t : Tm Γ (.pair .bit .bit)} (he : MStands origin d ρ e t) (hx : Binds l r x σ) :
      MStands origin d ρ (.matchPair p e l r x q) (σ.proj t)

inductive MStandsAll (origin : Nat → Option Pos) (q : MDecl) :
    Nat → {Γ : Ctx} → Scope Γ → List MDecl → Tm Γ q.type → Prop
  | query {Γ : Ctx} {ρ : Scope Γ} {d : Nat} {t : Tm Γ q.type} (h : MStands origin d ρ q.body t) :
      MStandsAll origin q d ρ [] t
  | defn {Γ : Ctx} {ρ : Scope Γ} {d : Nat} {c : MDecl} {ds : List MDecl} {t : Tm Γ c.type}
      {u : Tm (.code c.type :: Γ) q.type} (h : MStands origin d ρ c.body t)
      (hs : MStandsAll origin q (d + 1) (.cons c.name (.code c.type) ρ) ds u) :
      MStandsAll origin q d ρ (c :: ds) (.letN t u)

/-- **A term stands for a block**, with the block's own record of origins. -/
def MBlock.StandsFor (b : MBlock) (t : Tm [] b.query.type) : Prop :=
  MStandsAll b.originOf b.query 0 .nil b.defs t

/-! ## The candidate stands for the text, and nothing else does -/

theorem MText.length_offsets : ∀ w : MText, w.offsets.length = w.count
  | .lit _ => rfl
  | .name _ => rfl
  | .choice _ l r => by
    rw [offsets, List.length_append, List.length_cons, l.length_offsets, r.length_offsets, count]
  | .pair l r => by rw [offsets, List.length_append, l.length_offsets, r.length_offsets, count]
  | .letIn _ e b => by rw [offsets, List.length_append, e.length_offsets, b.length_offsets, count]
  | .matchPair _ e _ _ _ _ => e.length_offsets

def MText.places (d : Nat) (w : MText) : List Pos := w.offsets.map (Pos.mk d)

theorem MText.length_places (d : Nat) (w : MText) : (w.places d).length = w.count := by
  rw [places, List.length_map, w.length_offsets]

section Preservation

variable {origin : Nat → Option Pos} {d : Nat}

/-- **What the resolver returns stands for the text.** -/
theorem MText.resolve_stands : ∀ (w : MText) {Γ : Ctx} (ρ : Scope Γ) (n : Nat) {t : Typed Γ},
    LeadsTo origin n (w.places d) → w.resolve ρ n = .ok t → MStands origin d ρ w t.tm
  | .lit b, _, _, _, _, _, h => by cases h; exact .lit b
  | .name x, _, ρ, _, _, _, h => by
    unfold resolve at h
    split at h
    · cases h
    · rename_i hf; cases h; exact .shared (ρ.find?_refers hf)
    · rename_i hf; cases h; exact .run (ρ.find?_refers hf)
  | .choice p l r, _, ρ, n, _, ho, h => by
    rw [places, offsets, List.map_append, List.map_cons] at ho
    have hr := ho.right (l.length_places d)
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    split at h
    · rename_i hty
      cases h
      obtain ⟨t⟩ := t
      obtain ⟨u⟩ := u
      cases hty
      exact .choice (hr 0 _ rfl) (l.resolve_stands ρ n ho.left hl) (r.resolve_stands ρ _ hr.tail hu)
    · cases h
  | .pair l r, _, ρ, n, _, ho, h => by
    rw [places, offsets, List.map_append] at ho
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    cases h
    exact .pair (l.resolve_stands ρ n ho.left hl) (r.resolve_stands ρ _ (ho.right (l.length_places d)) hu)
  | .letIn x e b, _, ρ, n, _, ho, h => by
    rw [places, offsets, List.map_append] at ho
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    cases h
    exact .letIn (e.resolve_stands ρ n ho.left hl) (b.resolve_stands _ _ (ho.right (e.length_places d)) hu)
  | .matchPair p e l r x q, _, ρ, n, _, ho, h => by
    unfold resolve at h
    split at h
    · cases h
    rename_i t ht
    split at h
    · rename_i hty
      split at h
      · rename_i hx
        cases h
        have := e.resolve_stands ρ n ho ht
        obtain ⟨t⟩ := t
        cases hty
        exact .matchPair this (field?_binds hx)
      · split at h <;> cases h
    · cases h

/-- **A term that stands for the text is what the resolver returns**, if no two labels lead to one place. -/
theorem MStands.resolve (hinj : ∀ s s' p, origin s = some p → origin s' = some p → s = s') {Γ : Ctx} {a : Ty}
    {ρ : Scope Γ} {w : MText} {t : Tm Γ a} (h : MStands origin d ρ w t) :
    ∀ n, LeadsTo origin n (w.places d) → w.resolve ρ n = .ok ⟨t⟩ := by
  induction h with
  | lit b => intro _ _; rfl
  | shared h => intro _ _; unfold MText.resolve; rw [h.find?]
  | run h => intro _ _; unfold MText.resolve; rw [h.find?]
  | @choice _ _ _ p s l r _ _ hs _ _ ihl ihr =>
    intro n ho
    rw [MText.places, MText.offsets, List.map_append, List.map_cons] at ho
    have hr := ho.right (l.length_places d)
    cases hinj _ _ _ hs (hr 0 _ rfl)
    unfold MText.resolve
    rw [ihl n ho.left]
    dsimp only
    rw [ihr _ hr.tail]
    exact dite_eq_left rfl
  | @pair _ _ _ _ l r _ _ _ _ ihl ihr =>
    intro n ho
    rw [MText.places, MText.offsets, List.map_append] at ho
    unfold MText.resolve
    rw [ihl n ho.left]
    dsimp only
    rw [ihr _ (ho.right (l.length_places d))]
  | @letIn _ _ _ _ x e w _ _ _ _ ihe ihw =>
    intro n ho
    rw [MText.places, MText.offsets, List.map_append] at ho
    unfold MText.resolve
    rw [ihe n ho.left]
    dsimp only
    rw [ihw _ (ho.right (e.length_places d))]
  | matchPair _ hx ih =>
    intro n ho
    unfold MText.resolve
    rw [ih n ho]
    dsimp only
    rw [hx.field?]
    exact dite_eq_left rfl

theorem MDecl.resolve_iff (hinj : ∀ s s' p, origin s = some p → origin s' = some p → s = s') (c : MDecl) {Γ : Ctx}
    (ρ : Scope Γ) (n : Nat) (ho : LeadsTo origin n (c.body.places d)) (t : Tm Γ c.type) :
    c.resolve ρ n = .ok t ↔ MStands origin d ρ c.body t := by
  constructor
  · intro h
    unfold MDecl.resolve at h
    split at h
    · cases h
    rename_i u hu
    split at h
    · rename_i hty
      cases h
      have := c.body.resolve_stands ρ n ho hu
      obtain ⟨u⟩ := u
      cases hty
      exact this
    · cases h
  · intro h
    unfold MDecl.resolve
    rw [h.resolve hinj n ho]
    exact dite_eq_left rfl

theorem mresolveFrom_iff (hinj : ∀ s s' p, origin s = some p → origin s' = some p → s = s') (q : MDecl) :
    ∀ (ds : List MDecl) (d : Nat) {Γ : Ctx} (ρ : Scope Γ) (n : Nat), LeadsTo origin n (moriginsFrom d (ds ++ [q])) →
      ∀ t : Tm Γ q.type, mresolveFrom q ds ρ n = .ok t ↔ MStandsAll origin q d ρ ds t
  | [], d, _, ρ, n, ho, t => (q.resolve_iff hinj ρ n ho.left t).trans
      ⟨.query, fun h => by cases h with | query h => exact h⟩
  | c :: ds, d, _, ρ, n, ho, t => by
    have hc := c.resolve_iff hinj ρ n ho.left
    have hs := mresolveFrom_iff hinj q ds (d + 1) (.cons c.name (.code c.type) ρ) _
      (ho.right (c.body.length_places d))
    unfold mresolveFrom
    constructor
    · intro h
      split at h
      · cases h
      rename_i u hu
      split at h
      · cases h
      rename_i v hv
      cases h
      exact .defn ((hc u).mp hu) ((hs v).mp hv)
    · intro h
      cases h with
      | defn h h' => rw [(hc _).mpr h]; dsimp only; rw [(hs _).mpr h']

end Preservation

/-- **The preservation lemma, with `match`es in the text.** If no two choices of a block were written at one place, then
the candidate is the term that stands for the block, and the only one. No premise speaks of the places of the `match`es:
C6's projections carry no label, so a term can't be wrong about them. -/
theorem MBlock.candidate_iff (b : MBlock) (h : b.origins.Nodup) (t : Tm [] b.query.type) :
    b.candidate = .ok t ↔ b.StandsFor t := by
  refine mresolveFrom_iff ?_ b.query b.defs 0 .nil 1 ?_ t
  · intro s s' p hs hs'
    cases s with
    | zero => cases hs
    | succ s => cases s' with
      | zero => cases hs'
      | succ s' => exact congrArg (· + 1) (nth_inj h hs hs')
  · intro i p hp
    rw [Nat.add_comm]
    exact hp

/-! ## The projections of the term are the `match`es of the text -/

/-- The projections of a term, one inside another before that other. -/
def Tm.projections : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Side
  | _, _, .lit _ => []
  | _, _, .choice _ e₀ e₁ => e₀.projections ++ e₁.projections
  | _, _, .ite c e₀ e₁ => c.projections ++ (e₀.projections ++ e₁.projections)
  | _, _, .pair e₁ e₂ => e₁.projections ++ e₂.projections
  | _, _, .fst e => e.projections ++ [.first]
  | _, _, .snd e => e.projections ++ [.second]
  | _, _, .var _ => []
  | _, _, .call _ => []
  | _, _, .letS e e' => e.projections ++ e'.projections
  | _, _, .letN e e' => e.projections ++ e'.projections

theorem Side.projections_proj {Γ : Ctx} (σ : Side) (t : Tm Γ (.pair .bit .bit)) :
    (σ.proj t).projections = t.projections ++ [σ] := by cases σ <;> rfl

theorem MStands.occurrences {origin : Nat → Option Pos} {d : Nat} {Γ : Ctx} {a : Ty} {ρ : Scope Γ} {w : MText}
    {t : Tm Γ a} (h : MStands origin d ρ w t) :
    (w.occurrences d).map Occurrence.side? = t.projections.map some := by
  induction h with
  | lit | shared | run => rfl
  | choice _ _ _ ihl ihr => rw [MText.occurrences, Tm.projections, List.map_append, List.map_append, ihl, ihr]
  | pair _ _ ihl ihr => rw [MText.occurrences, Tm.projections, List.map_append, List.map_append, ihl, ihr]
  | letIn _ _ ihl ihr => rw [MText.occurrences, Tm.projections, List.map_append, List.map_append, ihl, ihr]
  | @matchPair _ _ p q _ l r x σ _ _ hx ih =>
    have hs : Occurrence.side? ⟨⟨d, p⟩, l, r, x, q⟩ = some σ := hx.field?
    rw [MText.occurrences, σ.projections_proj, List.map_append, List.map_append, ih, List.map_cons, hs]
    rfl

theorem MStandsAll.occurrences {origin : Nat → Option Pos} {q : MDecl} {d : Nat} {Γ : Ctx} {ρ : Scope Γ}
    {ds : List MDecl} {t : Tm Γ q.type} (h : MStandsAll origin q d ρ ds t) :
    (occurrencesFrom d (ds ++ [q])).map Occurrence.side? = t.projections.map some := by
  induction h with
  | query h =>
    rw [List.nil_append, occurrencesFrom, occurrencesFrom, List.append_nil]
    exact h.occurrences
  | defn h _ ih =>
    rw [List.cons_append, occurrencesFrom, Tm.projections, List.map_append, List.map_append, h.occurrences, ih]

/-- **Each `match` of the text is one projection of the term, at the field that its arm names**, and the term has no
other. -/
theorem MBlock.occurrences_proj (b : MBlock) {t : Tm [] b.query.type} (h : b.StandsFor t) :
    b.occurrences.map Occurrence.side? = t.projections.map some := MStandsAll.occurrences h

/-! ## The old language is a part of this one -/

/-- A text of step REP7, unchanged. -/
def Text.toM : Text → MText
  | .lit b => .lit b
  | .name x => .name x
  | .choice p l r => .choice p l.toM r.toM
  | .pair l r => .pair l.toM r.toM
  | .letIn x e b => .letIn x e.toM b.toM

def Decl.toM (c : Decl) : MDecl := ⟨c.name, c.type, c.body.toM⟩

def Block.toM (b : Block) : MBlock := ⟨b.defs.map Decl.toM, b.query.toM⟩

def Refusal.toM : Refusal → MRefusal
  | .unbound x => .unbound x
  | .operands p => .operands p
  | .declared x => .declared x

theorem Text.count_toM : ∀ w : Text, w.toM.count = w.count
  | .lit _ => rfl
  | .name _ => rfl
  | .choice _ l r => by rw [toM, MText.count, l.count_toM, r.count_toM, count]
  | .pair l r => by rw [toM, MText.count, l.count_toM, r.count_toM, count]
  | .letIn _ e b => by rw [toM, MText.count, e.count_toM, b.count_toM, count]

/-- **The same answer for a text without a `match`**: the same term with the same labels, or the same refusal. -/
theorem Text.resolve_toM : ∀ (w : Text) {Γ : Ctx} (ρ : Scope Γ) (n : Nat),
    w.toM.resolve ρ n = (w.resolve ρ n).mapError Refusal.toM
  | .lit _, _, _, _ => rfl
  | .name x, _, ρ, _ => by
    unfold toM MText.resolve resolve
    cases ρ.find? x with
    | none => rfl
    | some r => obtain @⟨b, _⟩ := r; cases b <;> rfl
  | .choice p l r, _, ρ, n => by
    unfold toM MText.resolve resolve
    rw [l.resolve_toM ρ n, l.count_toM]
    cases l.resolve ρ n with
    | error => rfl
    | ok t =>
      dsimp only [Except.mapError]
      rw [r.resolve_toM]
      cases r.resolve ρ (n + l.count + 1) with
      | error => rfl
      | ok u => dsimp only [Except.mapError]; split <;> rfl
  | .pair l r, _, ρ, n => by
    unfold toM MText.resolve resolve
    rw [l.resolve_toM ρ n, l.count_toM]
    cases l.resolve ρ n with
    | error => rfl
    | ok t =>
      dsimp only [Except.mapError]
      rw [r.resolve_toM]
      cases r.resolve ρ (n + l.count) <;> rfl
  | .letIn x e b, _, ρ, n => by
    unfold toM MText.resolve resolve
    rw [e.resolve_toM ρ n, e.count_toM]
    cases e.resolve ρ n with
    | error => rfl
    | ok t =>
      dsimp only [Except.mapError]
      rw [b.resolve_toM]
      cases b.resolve (.cons x (.shared t.ty) ρ) (n + e.count) <;> rfl

theorem Decl.resolve_toM (c : Decl) {Γ : Ctx} (ρ : Scope Γ) (n : Nat) :
    c.toM.resolve ρ n = (c.resolve ρ n).mapError Refusal.toM := by
  unfold MDecl.resolve Decl.resolve toM
  dsimp only
  rw [c.body.resolve_toM]
  cases c.body.resolve ρ n with
  | error => rfl
  | ok t => dsimp only [Except.mapError]; split <;> rfl

theorem resolveFrom_toM (q : Decl) : ∀ (ds : List Decl) {Γ : Ctx} (ρ : Scope Γ) (n : Nat),
    mresolveFrom q.toM (ds.map Decl.toM) ρ n = (resolveFrom q ds ρ n).mapError Refusal.toM
  | [], _, ρ, n => q.resolve_toM ρ n
  | c :: ds, _, ρ, n => by
    rw [List.map_cons]
    unfold mresolveFrom resolveFrom
    rw [c.resolve_toM]
    cases c.resolve ρ n with
    | error => rfl
    | ok t =>
      dsimp only [Except.mapError]
      rw [show c.toM.body.count = c.body.count from c.body.count_toM, show c.toM.name = c.name from rfl]
      have : mresolveFrom q.toM (ds.map Decl.toM) (.cons c.name (.code c.toM.type) ρ) (n + c.body.count) = _ :=
        resolveFrom_toM q ds (.cons c.name (.code c.type) ρ) (n + c.body.count)
      rw [this]
      cases resolveFrom q ds (.cons c.name (.code c.type) ρ) (n + c.body.count) <;> rfl

/-- **A block of step REP7 has the candidate that it had there.** -/
theorem Block.candidate_toM (b : Block) : b.toM.candidate = b.candidate.mapError Refusal.toM :=
  resolveFrom_toM b.query b.defs .nil 1

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.MBlock.candidate' does not depend on any axioms -/
#guard_msgs in #print axioms MBlock.candidate
/-- info: 'Cleap.Trace.MBlock.candidate_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms MBlock.candidate_iff
/-- info: 'Cleap.Trace.MBlock.occurrences_proj' depends on axioms: [propext] -/
#guard_msgs in #print axioms MBlock.occurrences_proj
/-- info: 'Cleap.Trace.Block.candidate_toM' does not depend on any axioms -/
#guard_msgs in #print axioms Block.candidate_toM

end Cleap.Trace
