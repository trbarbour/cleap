import Cleap.Bridge.TraceGenerated
library_module bridge

/-!
# Cleap.Bridge.REP7Text: from written declarations to a source term, with the place of each choice (step REP7)

doc/TASK-LEAN-AFTER-451.md, REP7; doc/DESIGN.md D24, D27, D33, Q22. `#logic_follows` (step REP2) compares a
generated query with a term that the user supplies. This module makes such a term from the **text** of the query, and
says for each of its choices where it was written.

* `Text`, `Decl`, `Block` are the small written language, names and positions included. A `Block` is what
  `Cleap/Bridge/REP7Read.lean` reads from the syntax; nothing here knows of Lean's syntax or of the lift.
* `Block.candidate` resolves the names and gives a typed term `Tm [] a`. `Block.origins` is the record beside it: the
  positions of the choices in the order of the text. The label of a choice is its number in that list, from 1.
* **The preservation lemma** (`Block.candidate_iff`): the candidate is the only term that stands for the text by the
  rules of `Stands`. A name stands for its innermost binder, the operands keep their order, and the label of a choice
  leads through the record to that very choice. `Text.resolve_rename`: names don't matter otherwise.

Three things are kept apart here, by their types. A `Pos` is a place in the text. An `Invocation` is one run of a
place in one run of the program. A `KicsLean.ID` is the number under which the search keeps a decision. One place
may have several identities (code that runs twice), and which of them runs first may depend on the run.

**Places that are fixed by hand.** `agreesOn sites e d` compares, for every trace of `e`, the events with the
decisions, at the places that `sites` gives. `sites` is the oracle, and is to be written by hand: a table that is read
off `e` agrees with every mistake of `e` (`Cleap/Tests/REP2Labels.lean`). `frozen_events` carries the check over to
every answer of the generated query, at every level.
-/

namespace Cleap.Trace

/-! ## The written language -/

/-- A place in the text: which declaration of the block, from 0, and how many bytes from the first character of
its body to the operator `<|>`. -/
structure Pos where
  decl : Nat
  offset : Nat
  deriving DecidableEq, Repr

/-- A body as written. Parentheses are gone; names are still names. -/
inductive Text where
  | lit (b : Bool)
  | name (x : String)
  /-- `l <|> r`, with the operator at the byte `offset` of the body. -/
  | choice (offset : Nat) (l r : Text)
  | pair (l r : Text)
  /-- `let x := e; body`. -/
  | letIn (x : String) (e body : Text)
  deriving DecidableEq, Repr

/-- `@[logic] def name : type := body`. -/
structure Decl where
  name : String
  type : Ty
  body : Text
  deriving DecidableEq, Repr

/-- The declarations of a block: definitions, in the order of the text, and the query, which comes last. So a block
is never empty. -/
structure Block where
  defs : List Decl
  query : Decl
  deriving DecidableEq, Repr

/-- The offsets of the choices, **in the order of the text**: an operator stands between its operands. -/
def Text.offsets : Text → List Nat
  | .lit _ => []
  | .name _ => []
  | .choice p l r => l.offsets ++ p :: r.offsets
  | .pair l r => l.offsets ++ r.offsets
  | .letIn _ e b => e.offsets ++ b.offsets

/-- How many choices are written in a body. -/
def Text.count : Text → Nat
  | .lit _ => 0
  | .name _ => 0
  | .choice _ l r => l.count + (r.count + 1)
  | .pair l r => l.count + r.count
  | .letIn _ e b => e.count + b.count

/-- The origins of the declarations `ds`, the first of which is number `d`. -/
def originsFrom (d : Nat) : List Decl → List Pos
  | [] => []
  | c :: ds => c.body.offsets.map (Pos.mk d) ++ originsFrom (d + 1) ds

/-- **The record of origins**: the places of all choices of a block, in the order of the text. -/
def Block.origins (b : Block) : List Pos := originsFrom 0 (b.defs ++ [b.query])

/-- The entry of a list with a number. Written out, as `cellAt` is: this one rests on nothing. -/
def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, i + 1 => nth l i

/-- **Where the choice with the label `s` was written.** Labels begin at 1. -/
def Block.originOf (b : Block) : Nat → Option Pos
  | 0 => none
  | s + 1 => nth b.origins s

/-! ## Names -/

/-- The names in scope, innermost first, each with what it is bound as. -/
inductive Scope : Ctx → Type where
  | nil : Scope []
  | cons {Γ : Ctx} (x : String) (b : Bind) (ρ : Scope Γ) : Scope (b :: Γ)

/-- **What a name means**: its innermost binder. -/
inductive Refers : {Γ : Ctx} → Scope Γ → String → {b : Bind} → Var Γ b → Prop
  | here {Γ : Ctx} {ρ : Scope Γ} {x : String} {b : Bind} : Refers (.cons x b ρ) x .here
  | there {Γ : Ctx} {ρ : Scope Γ} {x y : String} {b c : Bind} {v : Var Γ b} (hne : y ≠ x) (h : Refers ρ y v) :
      Refers (.cons x c ρ) y (.there v)

/-- A variable of the context, with what it is bound as. -/
structure Ref (Γ : Ctx) where
  {b : Bind}
  var : Var Γ b

/-- The search for a name, from the inside out. -/
def Scope.find? : {Γ : Ctx} → Scope Γ → String → Option (Ref Γ)
  | _, .nil, _ => none
  | _, .cons x _ ρ, y => if y = x then some ⟨.here⟩ else match ρ.find? y with
    | some r => some ⟨.there r.var⟩
    | none => none

theorem Scope.find?_refers : ∀ {Γ : Ctx} (ρ : Scope Γ) {x : String} {r : Ref Γ}, ρ.find? x = some r →
    Refers ρ x r.var
  | _, .nil, _, _, h => nomatch h
  | _, .cons x b ρ, y, r, h => by
    unfold find? at h
    split at h
    · rename_i hy; cases h; cases hy; exact .here
    · rename_i hy
      split at h
      · rename_i r' hr; cases h; exact .there hy (ρ.find?_refers hr)
      · cases h

theorem Refers.find? {Γ : Ctx} {ρ : Scope Γ} {x : String} {b : Bind} {v : Var Γ b} (h : Refers ρ x v) :
    ρ.find? x = some ⟨v⟩ := by
  induction h with
  | here => unfold Scope.find?; split; · rfl
            · rename_i h; exact absurd rfl h
  | there hne _ ih => unfold Scope.find?; split; · rename_i h; exact absurd h hne
                      · rw [ih]

/-! ## From text to a typed term -/

/-- Why a block has no candidate. -/
inductive Refusal where
  /-- No binder and no earlier declaration of the block has this name. -/
  | unbound (x : String)
  /-- The two operands of the choice at this offset have different types. -/
  | operands (offset : Nat)
  /-- The body of this declaration isn't of the declared type. -/
  | declared (name : String)
  deriving DecidableEq, Repr

/-- A term with its type. -/
structure Typed (Γ : Ctx) where
  {ty : Ty}
  tm : Tm Γ ty

/-- **The candidate of a body**, its choices numbered from `n` on in the order of the text. -/
def Text.resolve : Text → {Γ : Ctx} → Scope Γ → Nat → Except Refusal (Typed Γ)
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

/-- The candidate of a body that has to be of the declared type. -/
def Decl.resolve (c : Decl) {Γ : Ctx} (ρ : Scope Γ) (n : Nat) : Except Refusal (Tm Γ c.type) :=
  match c.body.resolve ρ n with
  | .error e => .error e
  | .ok t => if h : t.ty = c.type then .ok (h ▸ t.tm) else .error (.declared c.name)

/-- The candidate of a block's declarations: each definition is named code, which runs at every use. -/
def resolveFrom (q : Decl) : List Decl → {Γ : Ctx} → Scope Γ → Nat → Except Refusal (Tm Γ q.type)
  | [], _, ρ, n => q.resolve ρ n
  | c :: ds, _, ρ, n => match c.resolve ρ n with
    | .error e => .error e
    | .ok t => match resolveFrom q ds (.cons c.name (.code c.type) ρ) (n + c.body.count) with
      | .error e => .error e
      | .ok u => .ok (.letN t u)

/-- **The candidate of a block**: a closed term of the query's declared type. -/
def Block.candidate (b : Block) : Except Refusal (Tm [] b.query.type) := resolveFrom b.query b.defs .nil 1

/-- Whether there is a candidate. -/
def Block.reads (b : Block) : Bool := match b.candidate with
  | .ok _ => true
  | .error _ => false

/-- The candidate of a block that has one. The proof is by computation, so it is found where it is needed. -/
def Block.source (b : Block) (h : b.reads = true := by rfl) : Tm [] b.query.type :=
  match hc : b.candidate with
  | .ok t => t
  | .error _ => nomatch (show false = true by rw [Block.reads, hc] at h; exact h)

theorem Block.source_eq (b : Block) (h : b.reads = true) : b.candidate = .ok (b.source h) := by
  unfold Block.source
  split
  · assumption
  · rename_i hc; rw [Block.reads, hc] at h; cases h

/-! ## What a term must be to stand for a text

No numbering and no search here: a label counts only for where it leads. -/

/-- **`t` stands for the body `w`** of the declaration `d`, with the names of `ρ`. `origin` says where a label
was written. -/
inductive Stands (origin : Nat → Option Pos) (d : Nat) : {Γ : Ctx} → {a : Ty} → Scope Γ → Text → Tm Γ a → Prop
  | lit {Γ : Ctx} {ρ : Scope Γ} (b : Bool) : Stands origin d ρ (.lit b) (.lit b)
  /-- A name bound by `let` is a use of the one shared value. -/
  | shared {Γ : Ctx} {ρ : Scope Γ} {a : Ty} {x : String} {v : Var Γ (.shared a)} (h : Refers ρ x v) :
      Stands origin d ρ (.name x) (.var v)
  /-- The name of a definition is a new run of its body. -/
  | run {Γ : Ctx} {ρ : Scope Γ} {a : Ty} {x : String} {v : Var Γ (.code a)} (h : Refers ρ x v) :
      Stands origin d ρ (.name x) (.call v)
  /-- **The label leads to this operator**, and the left operand is the first alternative. -/
  | choice {Γ : Ctx} {ρ : Scope Γ} {a : Ty} {p s : Nat} {l r : Text} {t u : Tm Γ a} (hs : origin s = some ⟨d, p⟩)
      (hl : Stands origin d ρ l t) (hr : Stands origin d ρ r u) : Stands origin d ρ (.choice p l r) (.choice s t u)
  | pair {Γ : Ctx} {ρ : Scope Γ} {a b : Ty} {l r : Text} {t : Tm Γ a} {u : Tm Γ b}
      (hl : Stands origin d ρ l t) (hr : Stands origin d ρ r u) : Stands origin d ρ (.pair l r) (.pair t u)
  /-- The bound term doesn't see the name; the rest does, as a shared value. -/
  | letIn {Γ : Ctx} {ρ : Scope Γ} {a b : Ty} {x : String} {e w : Text} {t : Tm Γ a} {u : Tm (.shared a :: Γ) b}
      (he : Stands origin d ρ e t) (hw : Stands origin d (.cons x (.shared a) ρ) w u) :
      Stands origin d ρ (.letIn x e w) (.letS t u)

/-- The same for the declarations of a block, the first being number `d`. -/
inductive StandsAll (origin : Nat → Option Pos) (q : Decl) :
    Nat → {Γ : Ctx} → Scope Γ → List Decl → Tm Γ q.type → Prop
  | query {Γ : Ctx} {ρ : Scope Γ} {d : Nat} {t : Tm Γ q.type} (h : Stands origin d ρ q.body t) :
      StandsAll origin q d ρ [] t
  | defn {Γ : Ctx} {ρ : Scope Γ} {d : Nat} {c : Decl} {ds : List Decl} {t : Tm Γ c.type}
      {u : Tm (.code c.type :: Γ) q.type} (h : Stands origin d ρ c.body t)
      (hs : StandsAll origin q (d + 1) (.cons c.name (.code c.type) ρ) ds u) :
      StandsAll origin q d ρ (c :: ds) (.letN t u)

/-- **A term stands for a block**, with the block's own record of origins. -/
def Block.StandsFor (b : Block) (t : Tm [] b.query.type) : Prop :=
  StandsAll b.originOf b.query 0 .nil b.defs t

/-! ## The candidate stands for the text, and nothing else does -/

theorem nth_append_left {α : Type} {x : α} : ∀ {l : List α} (l' : List α) {i : Nat}, nth l i = some x →
    nth (l ++ l') i = some x
  | _ :: _, _, 0, h => h
  | _ :: l, l', _ + 1, h => nth_append_left (l := l) l' h

theorem nth_append_right {α : Type} : ∀ (l l' : List α) (i : Nat), nth (l ++ l') (l.length + i) = nth l' i
  | [], l', i => congrArg (nth l') (Nat.zero_add i)
  | x :: l, l', i => by
    rw [show (x :: l).length + i = l.length + i + 1 from Nat.succ_add _ _]
    exact nth_append_right l l' i

theorem Text.length_offsets : ∀ w : Text, w.offsets.length = w.count
  | .lit _ => rfl
  | .name _ => rfl
  | .choice _ l r => by
    rw [offsets, List.length_append, List.length_cons, l.length_offsets, r.length_offsets, count]
  | .pair l r => by rw [offsets, List.length_append, l.length_offsets, r.length_offsets, count]
  | .letIn _ e b => by rw [offsets, List.length_append, e.length_offsets, b.length_offsets, count]

/-- The labels from `n` on lead to the places `l`, in order. -/
def LeadsTo (origin : Nat → Option Pos) (n : Nat) (l : List Pos) : Prop :=
  ∀ i p, nth l i = some p → origin (n + i) = some p

theorem LeadsTo.left {origin : Nat → Option Pos} {n : Nat} {l l' : List Pos} (h : LeadsTo origin n (l ++ l')) :
    LeadsTo origin n l := fun i p hp => h i p (nth_append_left l' hp)

theorem LeadsTo.right {origin : Nat → Option Pos} {n k : Nat} {l l' : List Pos} (h : LeadsTo origin n (l ++ l'))
    (hk : l.length = k) : LeadsTo origin (n + k) l' := fun i p hp => by
  subst hk
  rw [Nat.add_assoc]
  exact h _ p ((nth_append_right l l' i).trans hp)

theorem LeadsTo.tail {origin : Nat → Option Pos} {n : Nat} {x : Pos} {l : List Pos}
    (h : LeadsTo origin n (x :: l)) : LeadsTo origin (n + 1) l := fun i p hp => by
  rw [Nat.add_assoc, Nat.add_comm 1 i]
  exact h (i + 1) p hp

/-- The places of a body in the declaration `d`. -/
def Text.places (d : Nat) (w : Text) : List Pos := w.offsets.map (Pos.mk d)

theorem Text.length_places (d : Nat) (w : Text) : (w.places d).length = w.count := by
  rw [places, List.length_map, w.length_offsets]

section Preservation

variable {origin : Nat → Option Pos} {d : Nat}

/-- **What the resolver returns stands for the text.** -/
theorem Text.resolve_stands : ∀ (w : Text) {Γ : Ctx} (ρ : Scope Γ) (n : Nat) {t : Typed Γ},
    LeadsTo origin n (w.places d) → w.resolve ρ n = .ok t → Stands origin d ρ w t.tm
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

/-- **A term that stands for the text is what the resolver returns**, if no two labels lead to one place. So
nothing that the rules allow is refused. -/
theorem Stands.resolve (hinj : ∀ s s' p, origin s = some p → origin s' = some p → s = s') {Γ : Ctx} {a : Ty}
    {ρ : Scope Γ} {w : Text} {t : Tm Γ a} (h : Stands origin d ρ w t) :
    ∀ n, LeadsTo origin n (w.places d) → w.resolve ρ n = .ok ⟨t⟩ := by
  induction h with
  | lit b => intro _ _; rfl
  | shared h => intro _ _; unfold Text.resolve; rw [h.find?]
  | run h => intro _ _; unfold Text.resolve; rw [h.find?]
  | @choice _ _ _ p s l r _ _ hs _ _ ihl ihr =>
    intro n ho
    rw [Text.places, Text.offsets, List.map_append, List.map_cons] at ho
    have hr := ho.right (l.length_places d)
    cases hinj _ _ _ hs (hr 0 _ rfl)
    unfold Text.resolve
    rw [ihl n ho.left]
    dsimp only
    rw [ihr _ hr.tail]
    exact dite_eq_left rfl
  | @pair _ _ _ _ l r _ _ _ _ ihl ihr =>
    intro n ho
    rw [Text.places, Text.offsets, List.map_append] at ho
    unfold Text.resolve
    rw [ihl n ho.left]
    dsimp only
    rw [ihr _ (ho.right (l.length_places d))]
  | @letIn _ _ _ _ x e w _ _ _ _ ihe ihw =>
    intro n ho
    rw [Text.places, Text.offsets, List.map_append] at ho
    unfold Text.resolve
    rw [ihe n ho.left]
    dsimp only
    rw [ihw _ (ho.right (e.length_places d))]

theorem Decl.resolve_iff (hinj : ∀ s s' p, origin s = some p → origin s' = some p → s = s') (c : Decl) {Γ : Ctx}
    (ρ : Scope Γ) (n : Nat) (ho : LeadsTo origin n (c.body.places d)) (t : Tm Γ c.type) :
    c.resolve ρ n = .ok t ↔ Stands origin d ρ c.body t := by
  constructor
  · intro h
    unfold Decl.resolve at h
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
    unfold Decl.resolve
    rw [h.resolve hinj n ho]
    exact dite_eq_left rfl

theorem resolveFrom_iff (hinj : ∀ s s' p, origin s = some p → origin s' = some p → s = s') (q : Decl) :
    ∀ (ds : List Decl) (d : Nat) {Γ : Ctx} (ρ : Scope Γ) (n : Nat), LeadsTo origin n (originsFrom d (ds ++ [q])) →
      ∀ t : Tm Γ q.type, resolveFrom q ds ρ n = .ok t ↔ StandsAll origin q d ρ ds t
  | [], d, _, ρ, n, ho, t => (q.resolve_iff hinj ρ n ho.left t).trans
      ⟨.query, fun h => by cases h with | query h => exact h⟩
  | c :: ds, d, _, ρ, n, ho, t => by
    have hc := c.resolve_iff hinj ρ n ho.left
    have hs := resolveFrom_iff hinj q ds (d + 1) (.cons c.name (.code c.type) ρ) _
      (ho.right (c.body.length_places d))
    unfold resolveFrom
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

/-- No entry twice, read through `nth`. -/
theorem nth_mem {α : Type} {x : α} : ∀ {l : List α} {i : Nat}, nth l i = some x → x ∈ l
  | _ :: _, 0, h => by cases h; exact .head _
  | _ :: _, _ + 1, h => .tail _ (nth_mem h)

theorem nth_inj {α : Type} {x : α} : ∀ {l : List α}, l.Nodup → ∀ {i j : Nat}, nth l i = some x → nth l j = some x →
    i = j
  | _ :: _, _, 0, 0, _, _ => rfl
  | y :: l, h, 0, j + 1, hi, hj => by
    cases hi
    cases h with
    | cons h _ => exact absurd rfl (h _ (nth_mem hj))
  | y :: l, h, i + 1, 0, hi, hj => by
    cases hj
    cases h with
    | cons h _ => exact absurd rfl (h _ (nth_mem hi))
  | _ :: _, h, i + 1, j + 1, hi, hj => by
    cases h with
    | cons _ h => exact congrArg (· + 1) (nth_inj h hi hj)

/-- **The preservation lemma.** If no two choices of a block were written at one place, then the candidate is the
term that stands for the block, and the only one. -/
theorem Block.candidate_iff (b : Block) (h : b.origins.Nodup) (t : Tm [] b.query.type) :
    b.candidate = .ok t ↔ b.StandsFor t := by
  refine resolveFrom_iff ?_ b.query b.defs 0 .nil 1 ?_ t
  · intro s s' p hs hs'
    cases s with
    | zero => cases hs
    | succ s => cases s' with
      | zero => cases hs'
      | succ s' => exact congrArg (· + 1) (nth_inj h hs hs')
  · intro i p hp
    rw [Nat.add_comm]
    exact hp

/-! ## Names don't matter -/

/-- A body with its names replaced, those of binders included. -/
def Text.rename (f : String → String) : Text → Text
  | .lit b => .lit b
  | .name x => .name (f x)
  | .choice p l r => .choice p (l.rename f) (r.rename f)
  | .pair l r => .pair (l.rename f) (r.rename f)
  | .letIn x e b => .letIn (f x) (e.rename f) (b.rename f)

def Scope.rename (f : String → String) : {Γ : Ctx} → Scope Γ → Scope Γ
  | _, .nil => .nil
  | _, .cons x b ρ => .cons (f x) b (ρ.rename f)

theorem Text.count_rename (f : String → String) : ∀ w : Text, (w.rename f).count = w.count
  | .lit _ => rfl
  | .name _ => rfl
  | .choice _ l r => by rw [rename, count, l.count_rename f, r.count_rename f, count]
  | .pair l r => by rw [rename, count, l.count_rename f, r.count_rename f, count]
  | .letIn _ e b => by rw [rename, count, e.count_rename f, b.count_rename f, count]

theorem Scope.find?_rename {f : String → String} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {Γ : Ctx} (ρ : Scope Γ) (x : String), (ρ.rename f).find? (f x) = ρ.find? x
  | _, .nil, _ => rfl
  | _, .cons y b ρ, x => by
    rw [rename, find?, find?, ρ.find?_rename hf x]
    rcases Decidable.em (x = y) with h | h
    · rw [ite_eq_left h, ite_eq_left (congrArg f h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hf _ _ h')]

/-- **Renaming changes nothing**, as long as different names stay different: the same term, labels included. -/
theorem Text.resolve_rename {f : String → String} (hf : ∀ x y, f x = f y → x = y) :
    ∀ (w : Text) {Γ : Ctx} (ρ : Scope Γ) (n : Nat) {t : Typed Γ}, w.resolve ρ n = .ok t →
      (w.rename f).resolve (ρ.rename f) n = .ok t
  | .lit _, _, _, _, _, h => h
  | .name x, _, ρ, _, _, h => by
    unfold resolve at h
    unfold rename resolve
    rw [ρ.find?_rename hf]
    split at h
    · cases h
    · exact h
    · exact h
  | .choice p l r, _, ρ, n, t, h => by
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    unfold rename resolve
    rw [l.resolve_rename hf ρ n hl]
    dsimp only
    rw [l.count_rename f, r.resolve_rename hf ρ _ hu]
    exact h
  | .pair l r, _, ρ, n, t, h => by
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    unfold rename resolve
    rw [l.resolve_rename hf ρ n hl]
    dsimp only
    rw [l.count_rename f, r.resolve_rename hf ρ _ hu]
    exact h
  | .letIn x e b, _, ρ, n, t, h => by
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    unfold rename resolve
    rw [e.resolve_rename hf ρ n hl]
    dsimp only
    rw [e.count_rename f]
    have := b.resolve_rename hf (.cons x (.shared t.ty) ρ) _ hu
    rw [Scope.rename] at this
    rw [this]
    exact h

/-! ## One run of a place -/

/-- **A run of a place**: the label of the choice, and how many times it had run before in this run of the
program. -/
structure Invocation where
  site : Nat
  before : Nat
  deriving DecidableEq, Repr

/-- The events of a run as invocations, each with the alternative taken. -/
def invocations (es : List Event) : List (Invocation × Bool) := go [] es
where
  go (seen : List Nat) : List Event → List (Invocation × Bool)
    | [] => []
    | e :: es => (⟨e.site, seen.count e.site⟩, e.alt) :: go (e.site :: seen) es

/-! ## Against places that are fixed by hand -/

section Frozen

open KicsLean

variable {a : Ty}

/-- **For every trace of `e`, of at most `d` choices, the events are the decisions, in order, at the places that
`sites` gives to their identities.** False as well when a trace is longer. -/
def agreesOn (sites : ID → Option Nat) (e : Tm [] a) (d : Nat) : Bool := match traces e d with
  | none => false
  | some l => l.all fun x =>
    decide ((events e x.1).map eventView = ((derivationAt e 0 x.2 x.1).map.map (decisionView sites)).reverse)

/-- **Then every answer of a generated query that follows `e` makes its decisions at those places**, in the order of
the source's events, the first one included. At every level, and without a word about `placeOf e`. -/
theorem frozen_events {α : Type} [Normalize α] {o : Outputs α a} {t : α} {e : Tm [] a} {lvl d : Nat}
    {sites : ID → Option Nat} (h : Follows o t e lvl) (hc : agreesOn sites e d = true) {v : Val a} {x : Answer α}
    (hx : Derives o t v x) : (events e (altsOf x.map)).map eventView = (x.map.map (decisionView sites)).reverse := by
  obtain ⟨hv, hd⟩ := altsOf_spec (h.to_reference hx).2
  unfold agreesOn at hc
  split at hc
  · cases hc
  rename_i l hl
  have := of_decide_eq_true (List.all_eq_true.mp hc (altsOf x.map, v) ((traces_mem hl _).mpr hv))
  rw [derivationAt_level hv 0 lvl, hd] at this
  exact this

end Frozen

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Block.candidate' does not depend on any axioms -/
#guard_msgs in #print axioms Block.candidate
/-- info: 'Cleap.Trace.Block.candidate_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Block.candidate_iff
/-- info: 'Cleap.Trace.Text.resolve_rename' does not depend on any axioms -/
#guard_msgs in #print axioms Text.resolve_rename
/-- info: 'Cleap.Trace.frozen_events' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms frozen_events

end Cleap.Trace
