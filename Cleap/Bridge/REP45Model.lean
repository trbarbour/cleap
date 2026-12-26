import Cleap.Bridge.REP38Model

/-!
# Cleap.Bridge.REP45Model: the trees of coins, with any number of coins (step REP45)

doc/TASK-LEAN-AFTER-692.md; doc/DESIGN.md D24, Q22. `Cleap/Bridge/REP38Model.lean` gives an environment four coins. The
witnesses for five fields need six. This module has the same definitions and laws for `n` coins; only the number is
new. The trees (`Tree`) and the pieces (`Piece`, `first`, `last`) are those of step REP38, which stays as it is.

* `obs F e g t`: what a client sees that asks for the fields `g`, the result, and the fields `t`.
* `hide_iff`: a difference that only those see who ask for a certain field before the result.
* `obs_map`: the names of the fields don't matter.
-/

namespace Cleap.Trace.Obs.Coins.Any

variable {n : Nat}

/-! ## Fields and pieces -/

/-- What is known of the environment's `n` coins. -/
abbrev St (n : Nat) : Type := Fin n → Option Bool

def St.none : St n := fun _ => .none
def St.set (S : St n) (j : Fin n) (k : Bool) : St n := fun i => if i = j then some k else S i

/-- A field: its value, or a look at one of the coins, with what follows for `false` and for `true`. -/
inductive Field (n : Nat) : Type where
  | out (b : Bool)
  | see (j : Fin n) (f₀ f₁ : Field n)
  deriving DecidableEq

/-- The value of a field, and what is known then. -/
def Field.read : Field n → St n → Tree (Bool × St n)
  | .out b, S => .leaf (b, S)
  | .see j f₀ f₁, S => match S j with
    | some false => f₀.read S
    | some true => f₁.read S
    | none => .node (f₀.read (S.set j false)) (f₁.read (S.set j true))

section Obs

variable {α β : Type}

/-- The result of a piece, and what is known then. -/
def pread (F : α → Field n) : Piece α → St n → Tree (Bool × St n)
  | .out b, S => .leaf (b, S)
  | .ask i e, S => ((F i).read S).bind fun x => pread F e x.2
  | .toss e₀ e₁, S => .node (pread F e₀ S) (pread F e₁ S)

/-- Several fields, one after another. -/
def reads (F : α → Field n) : List α → St n → Tree (List Bool × St n)
  | [], S => .leaf ([], S)
  | i :: g, S => ((F i).read S).bind fun x => (reads F g x.2).bind fun y => .leaf (x.1 :: y.1, y.2)

/-- The result and the fields `t`, from what is known. -/
def later (F : α → Field n) (e : Piece α) (t : List α) (S : St n) : Tree (List Bool) :=
  (pread F e S).bind fun x => (reads F t x.2).bind fun y => .leaf (x.1 :: y.1)

/-- **What a client sees** that asks for the fields `g`, the result, and the fields `t`. -/
def obs (F : α → Field n) (e : Piece α) (g t : List α) : Tree (List Bool) :=
  (reads F g St.none).bind fun x => (later F e t x.2).bind fun y => .leaf (x.1 ++ y)

/-- **The names of the fields don't matter.** -/
theorem read_map (F : β → Field n) (f : α → β) : ∀ (e : Piece α) (S : St n),
    pread F (e.map f) S = pread (fun i => F (f i)) e S
  | .out _, _ => rfl
  | .ask _ e, _ => congrArg _ (funext fun _ => read_map F f e _)
  | .toss e₀ e₁, S => by
    show Tree.node _ _ = Tree.node _ _
    rw [read_map F f e₀, read_map F f e₁]

theorem reads_map (F : β → Field n) (f : α → β) : ∀ (g : List α) (S : St n),
    reads F (g.map f) S = reads (fun i => F (f i)) g S
  | [], _ => rfl
  | _ :: g, _ => congrArg _ (funext fun _ => congrArg (Tree.bind · _) (reads_map F f g _))

theorem obs_map (F : β → Field n) (f : α → β) (e : Piece α) (g t : List α) :
    obs F (e.map f) (g.map f) (t.map f) = obs (fun i => F (f i)) e g t := by
  unfold obs later
  simp only [read_map, reads_map]

end Obs

/-- The same beginning of all results can be left out. -/
theorem cancel (vs : List Bool) : ∀ {t s : Tree (List Bool)},
    (t.bind fun y => .leaf (vs ++ y)) = (s.bind fun y => .leaf (vs ++ y)) ↔ t = s
  | .leaf _, .leaf _ => ⟨fun h => congrArg _ (List.append_cancel_left (Tree.leaf.inj h)), fun h => by rw [h]⟩
  | .leaf _, .node _ _ => ⟨nofun, nofun⟩
  | .node _ _, .leaf _ => ⟨nofun, nofun⟩
  | .node t₀ t₁, .node s₀ s₁ => by
    show Tree.node _ _ = Tree.node _ _ ↔ _
    rw [Tree.node.injEq, Tree.node.injEq, cancel vs, cancel vs]

/-! ## A field with a coin of its own -/

section Hide

variable {α : Type} {F : α → Field n} {i : α} {κ : Fin n}

/-- The field never looks at the coin `κ`. -/
def Field.Avoids (κ : Fin n) : Field n → Prop
  | .out _ => True
  | .see j f₀ f₁ => j ≠ κ ∧ f₀.Avoids κ ∧ f₁.Avoids κ

instance Field.decAvoids (κ : Fin n) : (f : Field n) → Decidable (f.Avoids κ)
  | .out _ => .isTrue trivial
  | .see j f₀ f₁ =>
    have := decAvoids κ f₀
    have := decAvoids κ f₁
    inferInstanceAs (Decidable (j ≠ κ ∧ _ ∧ _))

/-- The field waits for one coin and shows nothing. -/
abbrev Field.wait (κ : Fin n) : Field n := .see κ (.out true) (.out true)

/-- **The field `i` has the coin `κ` of its own.** -/
structure Own (F : α → Field n) (i : α) (κ : Fin n) : Prop where
  mine : F i = .wait κ
  others : ∀ j, j ≠ i → (F j).Avoids κ

/-- The same is known but for the value of `κ`, which is known in both or in neither. -/
def Alike (κ : Fin n) (S S' : St n) : Prop := (∀ j, j ≠ κ → S j = S' j) ∧ (S κ = none ↔ S' κ = none)

theorem Alike.set {S S' : St n} (h : Alike κ S S') (j : Fin n) (k : Bool) : Alike κ (S.set j k) (S'.set j k) := by
  constructor
  · intro l hl
    unfold St.set
    rw [h.1 l hl]
  · unfold St.set
    by_cases hj : κ = j
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]; exact h.2

theorem Alike.set_own (S : St n) (k k' : Bool) : Alike κ (S.set κ k) (S.set κ k') :=
  ⟨fun j hj => by unfold St.set; rw [ite_eq_right hj, ite_eq_right hj], by unfold St.set; rw [ite_eq_left rfl, ite_eq_left rfl]; exact ⟨nofun, nofun⟩⟩

/-- Two readings with one value, that end alike. -/
abbrev Both (κ : Fin n) {β : Type} : Tree (β × St n) → Tree (β × St n) → Prop := Tree.Rel fun x y => x.1 = y.1 ∧ Alike κ x.2 y.2

theorem Field.alike : ∀ (f : Field n), f.Avoids κ → ∀ {S S' : St n}, Alike κ S S' → Both κ (f.read S) (f.read S')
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

theorem wait_open {S : St n} (h : S κ = none) :
    (F i).read S = .node (.leaf (true, S.set κ false)) (.leaf (true, S.set κ true)) := by
  rw [o.mine]
  unfold Field.wait Field.read
  rw [h]
  rfl

theorem wait_known {S : St n} (h : S κ ≠ none) : (F i).read S = .leaf (true, S) := by
  rw [o.mine]
  unfold Field.wait Field.read
  cases hk : S κ with
  | none => exact (h hk).elim
  | some k => cases k <;> rfl

theorem field_alike [DecidableEq α] (j : α) {S S' : St n} (h : Alike κ S S') : Both κ ((F j).read S) ((F j).read S') := by
  by_cases hj : j = i
  · subst hj
    by_cases hS : S κ = none
    · rw [wait_open o hS, wait_open o (h.2.mp hS)]
      exact ⟨⟨rfl, h.set κ _⟩, ⟨rfl, h.set κ _⟩⟩
    · rw [wait_known o hS, wait_known o fun h' => hS (h.2.mpr h')]
      exact ⟨rfl, h⟩
  · exact (F j).alike (o.others j hj) h

theorem piece_alike [DecidableEq α] : ∀ (e : Piece α) {S S' : St n}, Alike κ S S' → Both κ (pread F e S) (pread F e S')
  | .out _, _, _, h => ⟨rfl, h⟩
  | .ask j e, _, _, h => (field_alike o j h).bind fun _ _ h => piece_alike e h.2
  | .toss e₀ e₁, _, _, h => ⟨piece_alike e₀ h, piece_alike e₁ h⟩

theorem reads_alike [DecidableEq α] : ∀ (g : List α) {S S' : St n}, Alike κ S S' → Both κ (reads F g S) (reads F g S')
  | [], _, _, h => ⟨rfl, h⟩
  | j :: g, _, _, h => (field_alike o j h).bind fun _ _ h => (reads_alike g h.2).bind fun x y h' => by
      refine And.intro ?_ h'.2
      show _ :: _ = _ :: _
      rw [h.1, h'.1]

theorem later_alike [DecidableEq α] (e : Piece α) (t : List α) {S S' : St n} (h : Alike κ S S') :
    later F e t S = later F e t S' :=
  Tree.Rel.eq ((piece_alike o e h).bind fun _ _ h => (reads_alike o t h.2).bind fun _ _ h' => by
    show _ :: _ = _ :: _
    rw [h.1, h'.1])

/-- The coin `κ` is known after the fields `g` exactly if `i` is one of them. -/
theorem known_after [DecidableEq α] : ∀ (g : List α) (S : St n),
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
  avoid : ∀ (f : Field n), f.Avoids κ → ∀ S, (f.read S).All fun (x : Bool × St n) => x.2 κ = S κ
    | .out _, _, S => Eq.refl (S κ)
    | .see j f₀ f₁, ⟨hj, h₀, h₁⟩, S => by
      have : ∀ k, S.set j k κ = S κ := fun k => by unfold St.set; exact ite_eq_right (Ne.symm hj)
      unfold Field.read
      cases S j with
      | none => exact ⟨(avoid f₀ h₀ _).imp fun _ h => h.trans (this _), (avoid f₁ h₁ _).imp fun _ h => h.trans (this _)⟩
      | some k => cases k with
        | false => exact avoid f₀ h₀ S
        | true => exact avoid f₁ h₁ S

/-- **A difference that only those see who ask for `i` before the result.** -/
theorem hide_iff [DecidableEq α] (e e' : Piece α) (g t : List α) :
    obs F (first i e e') g t = obs F (last i e e') g t ↔ (i ∈ g → obs F e g t = obs F e' g t) := by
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

/-! ## A coin of the environment and a coin of the piece, in two orders -/

section Swap

variable {α : Type}

/-- Ask for the field and toss, or toss and ask for the field. -/
def swap (i : α) : Piece α × Piece α :=
  (.ask i (.toss (.out false) (.out false)), .toss (.ask i (.out false)) (.ask i (.out false)))

/-- At each result, unless the coin `κ` is known there: do the fields `t` look the same for both of its values? -/
def blind (F : α → Field n) (κ : Fin n) (t : List α) : Tree (List Bool × St n) → Bool
  | .leaf x => (x.2 κ).isSome ||
    decide (later F (.out false) t (x.2.set κ false) = later F (.out false) t (x.2.set κ true))
  | .node t₀ t₁ => blind F κ t t₀ && blind F κ t t₁

theorem blind_iff {F : α → Field n} {κ : Fin n} {t : List α} : ∀ {r : Tree (List Bool × St n)}, blind F κ t r = true ↔
    r.All fun x => x.2 κ = none → later F (.out false) t (x.2.set κ false) = later F (.out false) t (x.2.set κ true)
  | .leaf x => by
    unfold blind
    rw [Bool.or_eq_true_iff, decide_eq_true_iff]
    show _ ↔ (x.2 κ = none → _)
    cases x.2 κ with
    | none => exact ⟨fun h _ => h.resolve_left nofun, fun h => .inr (h rfl)⟩
    | some _ => exact ⟨fun _ => nofun, fun _ => .inl rfl⟩
  | .node _ _ => Bool.and_eq_true_iff.trans (and_congr blind_iff blind_iff)

/-- **When the two pieces of `swap` agree**: exactly if, from where the coin isn't known, the later fields don't tell its
values apart. This is much less to compute than the two trees. -/
theorem swap_iff {F : α → Field n} {i : α} {κ : Fin n} (h : F i = .wait κ) (g t : List α) :
    obs F (swap i).1 g t = obs F (swap i).2 g t ↔ blind F κ t (reads F g St.none) = true := by
  unfold obs
  rw [Tree.bind_eq_iff, blind_iff]
  refine Tree.All.congr ((Tree.All.imp (p := fun _ => True) fun x _ => ?_) (all _))
  rw [cancel]
  have ask : ∀ e : Piece α, later F (.ask i e) t x.2 = ((Field.wait κ).read x.2).bind fun y => later F e t y.2 := fun e => by
    show (((F i).read x.2).bind _).bind _ = _
    rw [h]
    unfold Field.wait Field.read
    cases x.2 κ with
    | none => rfl
    | some k => cases k <;> rfl
  show later F (.ask i _) t x.2 = Tree.node (later F (.ask i _) t x.2) (later F (.ask i _) t x.2) ↔ _
  rw [ask, ask]
  unfold Field.wait Field.read
  cases hx : x.2 κ with
  | some k => cases k <;> exact ⟨fun _ => nofun, fun _ => rfl⟩
  | none =>
    show Tree.node (.node (later F (.out false) t _) (later F (.out false) t _))
      (.node (later F (.out false) t _) (later F (.out false) t _)) =
      Tree.node (.node (later F (.out false) t _) (later F (.out false) t _))
        (.node (later F (.out false) t _) (later F (.out false) t _)) ↔ _
    exact ⟨fun h _ => (Tree.node.inj (Tree.node.inj h).1).2, fun h => by rw [h rfl]⟩
where
  all {β : Type} : ∀ r : Tree β, r.All fun _ => True
    | .leaf _ => trivial
    | .node r₀ r₁ => ⟨all r₀, all r₁⟩

end Swap

end Cleap.Trace.Obs.Coins.Any
