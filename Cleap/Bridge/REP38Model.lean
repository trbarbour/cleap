/-!
# Cleap.Bridge.REP38Model: pieces and environments as trees of coins (step REP38)

doc/TASK-LEAN-AFTER-654.md; doc/DESIGN.md D24, Q22. A small model of a part of step C6's language, in which necessity
is cheap to check. An environment has four coins of its own. A field reads some of them (`Field`). A piece asks for
fields and tosses coins (`Piece`). All coins have one place, so all that a client sees of a run is the tree of the
choices, with the values at its leaves.

* `obs F e g t`: that tree, for the client that asks for the fields `g`, the result, and the fields `t`.
* **`hide_iff`**: from two pieces and a field `i` with a coin of its own come two pieces that a client tells apart
  exactly if it asks for `i` before the result and tells the first two apart. This is the construction of step REP29,
  proved once for all pieces.
* `obs_map`: the names of the fields don't matter.

`Cleap/Bridge/REP38Link.lean` shows that the trees say what the programs of the language do.
-/

namespace Cleap.Trace.Obs.Coins

/-- The trees of choices with results. -/
inductive Tree (β : Type) : Type where
  | leaf (y : β)
  | node (t₀ t₁ : Tree β)
  deriving DecidableEq

namespace Tree

variable {β γ : Type}

def bind : Tree β → (β → Tree γ) → Tree γ
  | leaf y, f => f y
  | node t₀ t₁, f => node (t₀.bind f) (t₁.bind f)

/-- The results. -/
def All (p : β → Prop) : Tree β → Prop
  | leaf y => p y
  | node t₀ t₁ => t₀.All p ∧ t₁.All p

theorem All.imp {p q : β → Prop} (h : ∀ y, p y → q y) : ∀ {t : Tree β}, t.All p → t.All q
  | leaf _, ht => h _ ht
  | node _ _, ht => ⟨ht.1.imp h, ht.2.imp h⟩

theorem All.and {p q : β → Prop} : ∀ {t : Tree β}, t.All p → t.All q → t.All fun y => p y ∧ q y
  | leaf _, h, h' => ⟨h, h'⟩
  | node _ _, h, h' => ⟨h.1.and h'.1, h.2.and h'.2⟩

theorem All.bind {p : β → Prop} {q : γ → Prop} {f : β → Tree γ} (hf : ∀ y, p y → (f y).All q) :
    ∀ {t : Tree β}, t.All p → (t.bind f).All q
  | leaf _, h => hf _ h
  | node _ _, h => ⟨h.1.bind hf, h.2.bind hf⟩

/-- What comes after a tree is the same exactly if it is the same at each of its results. -/
theorem bind_eq_iff {f f' : β → Tree γ} : ∀ {t : Tree β}, t.bind f = t.bind f' ↔ t.All fun y => f y = f' y
  | leaf _ => Iff.rfl
  | node t₀ t₁ => by
    show node _ _ = node _ _ ↔ _ ∧ _
    rw [Tree.node.injEq, bind_eq_iff, bind_eq_iff]

theorem All.congr {p q : β → Prop} : ∀ {t : Tree β}, (t.All fun y => p y ↔ q y) → (t.All p ↔ t.All q)
  | leaf _, h => h
  | node _ _, h => and_congr h.1.congr h.2.congr

/-- Two trees with related results. -/
def Rel (r : β → γ → Prop) : Tree β → Tree γ → Prop
  | leaf y, leaf z => r y z
  | node t₀ t₁, node s₀ s₁ => t₀.Rel r s₀ ∧ t₁.Rel r s₁
  | _, _ => False

theorem Rel.bind {δ ε : Type} {r : β → γ → Prop} {q : δ → ε → Prop} {f : β → Tree δ} {f' : γ → Tree ε}
    (hf : ∀ y z, r y z → (f y).Rel q (f' z)) : ∀ {t : Tree β} {s : Tree γ}, t.Rel r s → (t.bind f).Rel q (s.bind f')
  | leaf _, leaf _, h => hf _ _ h
  | node _ _, node _ _, h => ⟨h.1.bind hf, h.2.bind hf⟩

theorem Rel.eq : ∀ {t s : Tree β}, t.Rel Eq s → t = s
  | leaf _, leaf _, h => congrArg _ h
  | node _ _, node _ _, h => by rw [h.1.eq, h.2.eq]

/-- The run for a list of alternatives: the result with the alternatives left, or `none` if the list ends before. -/
def run : Tree β → List Bool → Option (β × List Bool)
  | leaf y, ks => some (y, ks)
  | node _ _, [] => none
  | node t₀ _, false :: ks => t₀.run ks
  | node _ t₁, true :: ks => t₁.run ks

/-- Trees with the same runs are the same. -/
theorem run_ext : ∀ {t s : Tree β}, (∀ ks, t.run ks = s.run ks) → t = s
  | leaf _, leaf _, h => congrArg _ (congrArg Prod.fst (Option.some.inj (h [])))
  | leaf _, node _ _, h => nomatch h []
  | node _ _, leaf _, h => nomatch h []
  | node _ _, node _ _, h => by
    rw [run_ext fun ks => h (false :: ks), run_ext fun ks => h (true :: ks)]

end Tree

/-! ## Fields and pieces -/

/-- What is known of the environment's four coins. -/
abbrev St : Type := Fin 4 → Option Bool

def St.none : St := fun _ => .none
def St.set (S : St) (j : Fin 4) (k : Bool) : St := fun i => if i = j then some k else S i

/-- A field: its value, or a look at one of the coins, with what follows for `false` and for `true`. -/
inductive Field : Type where
  | out (b : Bool)
  | see (j : Fin 4) (f₀ f₁ : Field)
  deriving DecidableEq

/-- A piece, over fields with the names `α`. It ignores the value of a field that it asks for. -/
inductive Piece (α : Type) : Type where
  | out (b : Bool)
  | ask (i : α) (e : Piece α)
  | toss (e₀ e₁ : Piece α)

def Piece.map {α β : Type} (f : α → β) : Piece α → Piece β
  | .out b => .out b
  | .ask i e => .ask (f i) (e.map f)
  | .toss e₀ e₁ => .toss (e₀.map f) (e₁.map f)

/-- The value of a field, and what is known then. -/
def Field.read : Field → St → Tree (Bool × St)
  | .out b, S => .leaf (b, S)
  | .see j f₀ f₁, S => match S j with
    | some false => f₀.read S
    | some true => f₁.read S
    | none => .node (f₀.read (S.set j false)) (f₁.read (S.set j true))

section Obs

variable {α β : Type}

def Piece.read (F : α → Field) : Piece α → St → Tree (Bool × St)
  | .out b, S => .leaf (b, S)
  | .ask i e, S => ((F i).read S).bind fun x => e.read F x.2
  | .toss e₀ e₁, S => .node (e₀.read F S) (e₁.read F S)

/-- Several fields, one after another. -/
def reads (F : α → Field) : List α → St → Tree (List Bool × St)
  | [], S => .leaf ([], S)
  | i :: g, S => ((F i).read S).bind fun x => (reads F g x.2).bind fun y => .leaf (x.1 :: y.1, y.2)

/-- The result and the fields `t`, from what is known. -/
def later (F : α → Field) (e : Piece α) (t : List α) (S : St) : Tree (List Bool) :=
  (e.read F S).bind fun x => (reads F t x.2).bind fun y => .leaf (x.1 :: y.1)

/-- **What a client sees** that asks for the fields `g`, the result, and the fields `t`. -/
def obs (F : α → Field) (e : Piece α) (g t : List α) : Tree (List Bool) :=
  (reads F g St.none).bind fun x => (later F e t x.2).bind fun y => .leaf (x.1 ++ y)

/-- **The names of the fields don't matter.** -/
theorem read_map (F : β → Field) (f : α → β) : ∀ (e : Piece α) (S : St),
    (e.map f).read F S = e.read (fun i => F (f i)) S
  | .out _, _ => rfl
  | .ask _ e, _ => congrArg _ (funext fun _ => read_map F f e _)
  | .toss e₀ e₁, S => by
    show Tree.node _ _ = Tree.node _ _
    rw [read_map F f e₀, read_map F f e₁]

theorem reads_map (F : β → Field) (f : α → β) : ∀ (g : List α) (S : St),
    reads F (g.map f) S = reads (fun i => F (f i)) g S
  | [], _ => rfl
  | _ :: g, _ => congrArg _ (funext fun _ => congrArg (Tree.bind · _) (reads_map F f g _))

theorem obs_map (F : β → Field) (f : α → β) (e : Piece α) (g t : List α) :
    obs F (e.map f) (g.map f) (t.map f) = obs (fun i => F (f i)) e g t := by
  unfold obs later
  simp only [read_map, reads_map]

end Obs

/-! ## A field with a coin of its own -/

section Hide

variable {α : Type} {F : α → Field} {i : α} {κ : Fin 4}

/-- The field never looks at the coin `κ`. -/
def Field.Avoids (κ : Fin 4) : Field → Prop
  | .out _ => True
  | .see j f₀ f₁ => j ≠ κ ∧ f₀.Avoids κ ∧ f₁.Avoids κ

instance Field.decAvoids (κ : Fin 4) : (f : Field) → Decidable (f.Avoids κ)
  | .out _ => .isTrue trivial
  | .see j f₀ f₁ =>
    have := decAvoids κ f₀
    have := decAvoids κ f₁
    inferInstanceAs (Decidable (j ≠ κ ∧ _ ∧ _))

/-- The field waits for one coin and shows nothing. -/
abbrev Field.wait (κ : Fin 4) : Field := .see κ (.out true) (.out true)

/-- **The field `i` has the coin `κ` of its own.** -/
structure Own (F : α → Field) (i : α) (κ : Fin 4) : Prop where
  mine : F i = .wait κ
  others : ∀ j, j ≠ i → (F j).Avoids κ

/-- The same is known but for the value of `κ`, which is known in both or in neither. -/
def Alike (κ : Fin 4) (S S' : St) : Prop := (∀ j, j ≠ κ → S j = S' j) ∧ (S κ = none ↔ S' κ = none)

theorem Alike.set {S S' : St} (h : Alike κ S S') (j : Fin 4) (k : Bool) : Alike κ (S.set j k) (S'.set j k) := by
  constructor
  · intro l hl
    unfold St.set
    rw [h.1 l hl]
  · unfold St.set
    by_cases hj : κ = j
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]; exact h.2

theorem Alike.set_own (S : St) (k k' : Bool) : Alike κ (S.set κ k) (S.set κ k') :=
  ⟨fun j hj => by unfold St.set; rw [ite_eq_right hj, ite_eq_right hj], by unfold St.set; rw [ite_eq_left rfl, ite_eq_left rfl]; exact ⟨nofun, nofun⟩⟩

/-- Two readings with one value, that end alike. -/
abbrev Both (κ : Fin 4) {β : Type} : Tree (β × St) → Tree (β × St) → Prop := Tree.Rel fun x y => x.1 = y.1 ∧ Alike κ x.2 y.2

theorem Field.alike : ∀ (f : Field), f.Avoids κ → ∀ {S S' : St}, Alike κ S S' → Both κ (f.read S) (f.read S')
  | .out _, _, _, _, h => ⟨rfl, h⟩
  | .see j f₀ f₁, ⟨hj, h₀, h₁⟩, S, S', h => by
    unfold Field.read
    rw [← h.1 j hj]
    cases S j with
    | none => exact ⟨f₀.alike h₀ (h.set j _), f₁.alike h₁ (h.set j _)⟩
    | some k => cases k with
      | false => exact f₀.alike h₀ h
      | true => exact f₁.alike h₁ h

variable (o : Own F i κ)
include o

theorem wait_open {S : St} (h : S κ = none) :
    (F i).read S = .node (.leaf (true, S.set κ false)) (.leaf (true, S.set κ true)) := by
  rw [o.mine]
  unfold Field.wait Field.read
  rw [h]
  rfl

theorem wait_known {S : St} (h : S κ ≠ none) : (F i).read S = .leaf (true, S) := by
  rw [o.mine]
  unfold Field.wait Field.read
  cases hk : S κ with
  | none => exact (h hk).elim
  | some k => cases k <;> rfl

theorem field_alike [DecidableEq α] (j : α) {S S' : St} (h : Alike κ S S') : Both κ ((F j).read S) ((F j).read S') := by
  by_cases hj : j = i
  · subst hj
    by_cases hS : S κ = none
    · rw [wait_open o hS, wait_open o (h.2.mp hS)]
      exact ⟨⟨rfl, h.set κ _⟩, ⟨rfl, h.set κ _⟩⟩
    · rw [wait_known o hS, wait_known o fun h' => hS (h.2.mpr h')]
      exact ⟨rfl, h⟩
  · exact (F j).alike (o.others j hj) h

theorem piece_alike [DecidableEq α] : ∀ (e : Piece α) {S S' : St}, Alike κ S S' → Both κ (e.read F S) (e.read F S')
  | .out _, _, _, h => ⟨rfl, h⟩
  | .ask j e, _, _, h => (field_alike o j h).bind fun _ _ h => piece_alike e h.2
  | .toss e₀ e₁, _, _, h => ⟨piece_alike e₀ h, piece_alike e₁ h⟩

theorem reads_alike [DecidableEq α] : ∀ (g : List α) {S S' : St}, Alike κ S S' → Both κ (reads F g S) (reads F g S')
  | [], _, _, h => ⟨rfl, h⟩
  | j :: g, _, _, h => (field_alike o j h).bind fun _ _ h => (reads_alike g h.2).bind fun x y h' => by
      refine And.intro ?_ h'.2
      show _ :: _ = _ :: _
      rw [h.1, h'.1]

theorem later_alike [DecidableEq α] (e : Piece α) (t : List α) {S S' : St} (h : Alike κ S S') :
    later F e t S = later F e t S' :=
  Tree.Rel.eq ((piece_alike o e h).bind fun _ _ h => (reads_alike o t h.2).bind fun _ _ h' => by
    show _ :: _ = _ :: _
    rw [h.1, h'.1])

/-- The coin `κ` is known after the fields `g` exactly if `i` is one of them. -/
theorem known_after [DecidableEq α] : ∀ (g : List α) (S : St),
    (reads F g S).All fun x => x.2 κ = none ↔ S κ = none ∧ i ∉ g
  | [], S => ⟨fun h => ⟨h, List.not_mem_nil⟩, fun h => h.1⟩
  | j :: g, S => by
    have one : ((F j).read S).All fun x => x.2 κ = none ↔ S κ = none ∧ i ≠ j := by
      by_cases hj : j = i
      · subst hj
        by_cases hS : S κ = none
        · rw [wait_open o hS]
          have : ∀ k, S.set κ k κ = none ↔ S κ = none ∧ j ≠ j := fun k => by
            unfold St.set
            rw [ite_eq_left rfl]
            exact ⟨nofun, fun h => (h.2 rfl).elim⟩
          exact ⟨this _, this _⟩
        · rw [wait_known o hS]
          exact ⟨fun h => (hS h).elim, fun h => (hS h.1).elim⟩
      · exact (avoid (F j) (o.others j hj) S).imp fun x h => by
          rw [h]
          exact ⟨fun h => ⟨h, Ne.symm hj⟩, fun h => h.1⟩
    refine one.bind fun x hx => (known_after g x.2).bind fun y hy => ?_
    show y.2 κ = none ↔ _
    rw [hy, hx, List.mem_cons, not_or, and_assoc]
where
  avoid : ∀ (f : Field), f.Avoids κ → ∀ S, (f.read S).All fun (x : Bool × St) => x.2 κ = S κ
    | .out _, _, S => Eq.refl (S κ)
    | .see j f₀ f₁, ⟨hj, h₀, h₁⟩, S => by
      have : ∀ k, S.set j k κ = S κ := fun k => by unfold St.set; exact ite_eq_right (Ne.symm hj)
      unfold Field.read
      cases S j with
      | none => exact ⟨(avoid f₀ h₀ _).imp fun _ h => h.trans (this _), (avoid f₁ h₁ _).imp fun _ h => h.trans (this _)⟩
      | some k => cases k with
        | false => exact avoid f₀ h₀ S
        | true => exact avoid f₁ h₁ S

omit o in
/-- Ask for `i`, toss twice, and go on by the first toss. -/
def first (i : α) (e e' : Piece α) : Piece α := .ask i (.toss (.toss e e) (.toss e' e'))
omit o in
/-- Toss twice, ask for `i`, and go on by the second toss. -/
def last (i : α) (e e' : Piece α) : Piece α := .toss (.toss (.ask i e) (.ask i e')) (.toss (.ask i e) (.ask i e'))

/-- **A difference that only those see who ask for `i` before the result.** -/
theorem hide_iff [DecidableEq α] (e e' : Piece α) (g t : List α) :
    obs F (first i e e') g t = obs F (last i e e') g t ↔ (i ∈ g → obs F e g t = obs F e' g t) := by
  have cancel : ∀ (vs : List Bool) {t s : Tree (List Bool)},
      (t.bind fun y => .leaf (vs ++ y)) = (s.bind fun y => .leaf (vs ++ y)) ↔ t = s := by
    intro vs t
    induction t with
    | leaf y =>
      intro s
      cases s with
      | leaf z => exact ⟨fun h => congrArg _ (List.append_cancel_left (Tree.leaf.inj h)), fun h => by rw [h]⟩
      | node s₀ s₁ => exact ⟨nofun, nofun⟩
    | node t₀ t₁ h₀ h₁ =>
      intro s
      cases s with
      | leaf z => exact ⟨nofun, nofun⟩
      | node s₀ s₁ =>
        show Tree.node _ _ = Tree.node _ _ ↔ _
        rw [Tree.node.injEq, Tree.node.injEq, h₀, h₁]
  unfold obs
  rw [Tree.bind_eq_iff, Tree.bind_eq_iff]
  have known := known_after o g St.none
  by_cases hi : i ∈ g
  · refine Iff.trans (Tree.All.congr (known.imp fun x hx => ?_)) ⟨fun h _ => h, fun h => h hi⟩
    have hx : x.2 κ ≠ none := fun h => (hx.mp h).2 hi
    rw [cancel, cancel]
    have f : later F (first i e e') t x.2 = .node (.node (later F e t x.2) (later F e t x.2))
        (.node (later F e' t x.2) (later F e' t x.2)) := by
      show (((F i).read x.2).bind _).bind _ = _
      rw [wait_known o hx]
      rfl
    have l : later F (last i e e') t x.2 = .node (.node (later F e t x.2) (later F e' t x.2))
        (.node (later F e t x.2) (later F e' t x.2)) := by
      show Tree.node (.node ((((F i).read x.2).bind _).bind _) ((((F i).read x.2).bind _).bind _))
        (.node ((((F i).read x.2).bind _).bind _) ((((F i).read x.2).bind _).bind _)) = _
      rw [wait_known o hx]
      rfl
    rw [f, l]
    exact ⟨fun h => (Tree.node.inj (Tree.node.inj h).1).2, fun h => by rw [h]⟩
  · refine ⟨fun _ h => (hi h).elim, fun _ => known.imp fun x hx => ?_⟩
    have hx : x.2 κ = none := hx.mpr ⟨rfl, hi⟩
    rw [cancel]
    have f : later F (first i e e') t x.2 = .node
        (.node (.node (later F e t (x.2.set κ false)) (later F e t (x.2.set κ false)))
          (.node (later F e' t (x.2.set κ false)) (later F e' t (x.2.set κ false))))
        (.node (.node (later F e t (x.2.set κ true)) (later F e t (x.2.set κ true)))
          (.node (later F e' t (x.2.set κ true)) (later F e' t (x.2.set κ true)))) := by
      show (((F i).read x.2).bind _).bind _ = _
      rw [wait_open o hx]
      rfl
    have l : later F (last i e e') t x.2 = .node
        (.node (.node (later F e t (x.2.set κ false)) (later F e t (x.2.set κ true)))
          (.node (later F e' t (x.2.set κ false)) (later F e' t (x.2.set κ true))))
        (.node (.node (later F e t (x.2.set κ false)) (later F e t (x.2.set κ true)))
          (.node (later F e' t (x.2.set κ false)) (later F e' t (x.2.set κ true)))) := by
      show Tree.node (.node ((((F i).read x.2).bind _).bind _) ((((F i).read x.2).bind _).bind _))
        (.node ((((F i).read x.2).bind _).bind _) ((((F i).read x.2).bind _).bind _)) = _
      rw [wait_open o hx]
      rfl
    rw [f, l, later_alike o e t (Alike.set_own x.2 true false), later_alike o e' t (Alike.set_own x.2 true false)]

end Hide



end Cleap.Trace.Obs.Coins
