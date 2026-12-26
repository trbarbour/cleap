import Cleap.Bridge.REP38Need

/-!
# Cleap.Bridge.REP66Shared: many differences beside one environment and one piece (step REP66)

doc/TASK-LEAN-AFTER-811.md, "REP66"; doc/DESIGN.md D24, Q22. In the witnesses of steps REP38 and REP47 each difference has its own
environment and its own two pieces. A tester that sees what the pieces do can tell these apart. Here the environment and the
left piece
stay the same.

* `hide_iff` of step REP38 makes a difference that only those see who ask for a field before the result. **`veil_iff`** makes
  one that
  only those see who don't.
* **`mix_iff`**: a piece that tosses coins and goes on as one of several pieces. A client sees a difference
  of two such mixtures exactly if it sees one of some piece.
-/

namespace Cleap.Trace.Obs.Coins

section Veil

variable {α : Type} {F : α → Field} {i : α} {κ : Fin 4}

theorem cancel (vs : List Bool) : ∀ {t s : Tree (List Bool)},
    (t.bind fun y => .leaf (vs ++ y)) = (s.bind fun y => .leaf (vs ++ y)) ↔ t = s
  | .leaf _, .leaf _ => ⟨fun h => congrArg _ (List.append_cancel_left (Tree.leaf.inj h)), fun h => by rw [h]⟩
  | .leaf _, .node _ _ => ⟨nofun, nofun⟩
  | .node _ _, .leaf _ => ⟨nofun, nofun⟩
  | .node t₀ t₁, .node s₀ s₁ => by
    show Tree.node _ _ = Tree.node _ _ ↔ _
    rw [Tree.node.injEq, Tree.node.injEq, cancel vs (t := t₀) (s := s₀), cancel vs (t := t₁) (s := s₁)]

/-- A client sees no difference exactly if there is none after any reading of the fields before the result. -/
theorem obs_eq_iff {e e' : Piece α} {g t : List α} :
    obs F e g t = obs F e' g t ↔ (reads F g St.none).All fun x : List Bool × St => later F e t x.2 = later F e' t x.2 := by
  unfold obs
  rw [Tree.bind_eq_iff]
  exact Tree.All.congr (all_of (fun x : List Bool × St => cancel x.1) _)
where
  all_of {β : Type} {p : β → Prop} (h : ∀ y, p y) : ∀ t : Tree β, t.All p
    | .leaf y => h y
    | .node t₀ t₁ => ⟨all_of h t₀, all_of h t₁⟩

theorem all_bind {β γ : Type} {p : γ → Prop} {f : β → Tree γ} : ∀ {t : Tree β}, (t.bind f).All p ↔ t.All fun y => (f y).All p
  | .leaf _ => Iff.rfl
  | .node _ _ => and_congr all_bind all_bind

theorem all_push {t : Tree (List Bool × St)} {b : Bool} {q : St → Prop} :
    ((t.bind fun y => .leaf (b :: y.1, y.2)).All fun x : List Bool × St => q x.2) ↔ t.All fun y => q y.2 := all_bind

theorem all_reads_append {p : St → Prop} (l : α) : ∀ (g : List α) (S : St),
    ((reads F (g ++ [l]) S).All fun x => p x.2) ↔ (reads F g S).All fun x => ((F l).read x.2).All fun y => p y.2
  | [], S => all_bind.trans Iff.rfl
  | _ :: g, S => by
    refine all_bind.trans (Iff.trans ?_ all_bind.symm)
    refine Tree.All.congr (obs_eq_iff.all_of (fun x => ?_) _)
    exact all_push.trans ((all_reads_append l g x.2).trans (all_push (q := fun S => ((F l).read S).All fun y => p y.2)).symm)

/-- Toss twice, ask for `i`, and go on by the first toss. `first` of step REP38 asks for `i` before it tosses. -/
def early (i : α) (e e' : Piece α) : Piece α := .toss (.toss (.ask i e) (.ask i e)) (.toss (.ask i e') (.ask i e'))

/-- **A difference that only those see who don't ask for `i` before the result.** -/
theorem veil_iff [DecidableEq α] (o : Own F i κ) (e e' : Piece α) (g t : List α) :
    obs F (first i e e') g t = obs F (early i e e') g t ↔ (i ∉ g → obs F e (g ++ [i]) t = obs F e' (g ++ [i]) t) := by
  rw [obs_eq_iff, obs_eq_iff, all_reads_append (p := fun S => later F e t S = later F e' t S)]
  have known := known_after o g St.none
  by_cases hi : i ∈ g
  · refine ⟨fun _ h => (h hi).elim, fun _ => known.imp fun x hx => ?_⟩
    have hx : x.2 κ ≠ none := fun h => (hx.mp h).2 hi
    show (((F i).read x.2).bind _).bind _ =
      Tree.node (.node ((((F i).read x.2).bind _).bind _) ((((F i).read x.2).bind _).bind _))
        (.node ((((F i).read x.2).bind _).bind _) ((((F i).read x.2).bind _).bind _))
    rw [wait_known o hx]
    rfl
  · refine Iff.trans (Tree.All.congr (known.imp fun x hx => ?_)) ⟨fun h _ => h, fun h => h hi⟩
    have hx : x.2 κ = none := hx.mpr ⟨rfl, hi⟩
    have f : later F (first i e e') t x.2 = .node
        (.node (.node (later F e t (x.2.set κ false)) (later F e t (x.2.set κ false)))
          (.node (later F e' t (x.2.set κ false)) (later F e' t (x.2.set κ false))))
        (.node (.node (later F e t (x.2.set κ true)) (later F e t (x.2.set κ true)))
          (.node (later F e' t (x.2.set κ true)) (later F e' t (x.2.set κ true)))) := by
      show (((F i).read x.2).bind _).bind _ = _
      rw [wait_open o hx]
      rfl
    have l : later F (early i e e') t x.2 = .node
        (.node (.node (later F e t (x.2.set κ false)) (later F e t (x.2.set κ true)))
          (.node (later F e t (x.2.set κ false)) (later F e t (x.2.set κ true))))
        (.node (.node (later F e' t (x.2.set κ false)) (later F e' t (x.2.set κ true)))
          (.node (later F e' t (x.2.set κ false)) (later F e' t (x.2.set κ true)))) := by
      show Tree.node (.node ((((F i).read x.2).bind _).bind _) ((((F i).read x.2).bind _).bind _))
        (.node ((((F i).read x.2).bind _).bind _) ((((F i).read x.2).bind _).bind _)) = _
      rw [wait_open o hx]
      rfl
    have a := later_alike o e t (Alike.set_own x.2 true false)
    have a' := later_alike o e' t (Alike.set_own x.2 true false)
    rw [f, l, wait_open o hx, a, a']
    constructor
    · intro h
      have h := (Tree.node.inj (Tree.node.inj (Tree.node.inj h).1).2).1
      exact ⟨h.symm, (a.trans h.symm).trans a'.symm⟩
    · intro h
      have h : later F e t (x.2.set κ false) = later F e' t (x.2.set κ false) := h.1
      rw [h]

/-- The difference of two pieces, for those who ask for none of the fields `js` before the result. -/
def veiled : List α → Piece α × Piece α → Piece α × Piece α
  | [], p => p
  | j :: js, p => (first j (veiled js p).1 (veiled js p).2, early j (veiled js p).1 (veiled js p).2)

theorem veiled_iff [DecidableEq α] {own : α → Fin 4} (p : Piece α × Piece α) (t : List α) : ∀ (js : List α),
    (∀ j ∈ js, Own F j (own j)) → js.Nodup → ∀ g : List α, obs F (veiled js p).1 g t = obs F (veiled js p).2 g t ↔
      ((∀ j ∈ js, j ∉ g) → obs F p.1 (g ++ js) t = obs F p.2 (g ++ js) t)
  | [], _, _, g => by
    rw [List.append_nil]
    exact ⟨fun h _ => h, fun h => h fun _ h => (List.not_mem_nil h).elim⟩
  | j :: js, o, hn, g => by
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    refine (veil_iff (o j List.mem_cons_self) _ _ g t).trans ?_
    rw [veiled_iff p t js (fun k hk => o k (List.mem_cons_of_mem _ hk)) hn (g ++ [j]), List.append_assoc]
    constructor
    · intro h hg
      refine h (hg j List.mem_cons_self) fun k hk hk' => ?_
      rcases List.mem_append.mp hk' with hk' | hk'
      · exact hg k (List.mem_cons_of_mem _ hk) hk'
      · exact hj (List.mem_singleton.mp hk' ▸ hk)
    · intro h hg hk
      refine h fun k hk' => ?_
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact hg
      · exact fun hg' => hk k hk' (List.mem_append_left _ hg')

end Veil

/-! ## One of several pieces -/

section Mix

variable {α : Type} {F : α → Field}

/-- Toss coins, and go on as one of the pieces. -/
def mix : List (Piece α) → Piece α
  | [] => .out false
  | e :: es => .toss e (mix es)

theorem toss_iff {e₀ e₁ e₀' e₁' : Piece α} {g t : List α} : obs F (.toss e₀ e₁) g t = obs F (.toss e₀' e₁') g t ↔
    obs F e₀ g t = obs F e₀' g t ∧ obs F e₁ g t = obs F e₁' g t := by
  rw [obs_eq_iff, obs_eq_iff, obs_eq_iff]
  refine Iff.trans (Tree.All.congr (obs_eq_iff.all_of (fun x => ?_) _)) ⟨fun h => ⟨h.imp fun _ h => h.1, h.imp fun _ h => h.2⟩,
    fun h => h.1.and h.2⟩
  show Tree.node _ _ = Tree.node _ _ ↔ _
  rw [Tree.node.injEq]
  exact Iff.rfl

/-- **A client sees a difference of the mixtures** exactly if it sees one of some piece. -/
theorem mix_iff {β : Type} {f f' : β → Piece α} {g t : List α} : ∀ xs : List β,
    obs F (mix (xs.map f)) g t = obs F (mix (xs.map f')) g t ↔ ∀ x ∈ xs, obs F (f x) g t = obs F (f' x) g t
  | [] => ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => rfl⟩
  | _ :: xs => toss_iff.trans ((and_congr Iff.rfl (mix_iff xs)).trans
      (List.forall_mem_cons (p := fun x => obs F (f x) g t = obs F (f' x) g t)).symm)

end Mix

end Cleap.Trace.Obs.Coins
