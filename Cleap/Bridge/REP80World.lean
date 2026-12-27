import Cleap.Bridge.REP70Few
import Cleap.Bridge.REP80Nine

/-!
# Cleap.Bridge.REP80World: two fields of a program as a world of trees (step REP80)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. The trees of REP80Trees and REP80Nine are used for programs.

* `Sees P Q T g`: the tree `T` is what the reading `g` does. The places are those of `P`, and `Q` links the ends.
* `trees_of_like`, `like_of_trees`: two readings go alike exactly if their trees are the same.
* `ask d P`: the tree of one field of the environment `d`, a pair of two bits, from a map of decisions.
* **`fields`**: these trees are a `World`. The law `swap` is `ends_same` of step REP70.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open KicsLean Uses
open PairEnv (Two beside_refl)
open Tr

/-! ## Readings as trees -/

section Sees

variable {β γ δ ε : Type} {P P' : ID → Option Nat}

/-- **The tree `T` is what the reading `g` does**, and `Q` holds of a result, the map there, and the leaf. -/
def Sees (P : ID → Option Nat) (Q : γ → DecisionMap → β → Prop) : Tr β → (List Bool → Walk γ) → Prop
  | .leaf y, g => ∃ v D, (∀ ks, g ks = .ok v D ks) ∧ Q v D y
  | .node p l r, g => ∃ i, g [] = .need i ∧ P i = p ∧ Sees P Q l (fun ks => g (false :: ks)) ∧
      Sees P Q r (fun ks => g (true :: ks))

variable {Q : γ → DecisionMap → β → Prop} {T : Tr β} {g : List Bool → Walk γ}

/-- What a leaf says: there is a run to it. -/
theorem Sees.imp {Q' : γ → DecisionMap → β → Prop} : ∀ {T : Tr β} {g : List Bool → Walk γ}, Sees P Q T g →
    (∀ v D y u, T.Mem y → (∀ ks, g (u ++ ks) = .ok v D ks) → Q v D y → Q' v D y) → Sees P Q' T g
  | .leaf _, _, ⟨v, D, h, q⟩, hi => ⟨v, D, h, hi v D _ [] rfl h q⟩
  | .node _ _ _, _, ⟨i, h, e, h₁, h₂⟩, hi =>
    ⟨i, h, e, h₁.imp fun v D y u hy hu => hi v D y (false :: u) (.inl hy) hu,
      h₂.imp fun v D y u hy hu => hi v D y (true :: u) (.inr hy) hu⟩

theorem Sees.mem {y : β} : ∀ {T : Tr β} {g : List Bool → Walk γ}, Sees P Q T g → T.Mem y →
    ∃ u v D, (∀ ks, g (u ++ ks) = .ok v D ks) ∧ Q v D y
  | .leaf _, _, ⟨v, D, h, q⟩, hy => by cases hy; exact ⟨[], v, D, h, q⟩
  | .node _ _ _, _, ⟨_, _, _, h₁, h₂⟩, hy => hy.elim
    (fun hy => let ⟨u, v, D, h, q⟩ := h₁.mem hy; ⟨false :: u, v, D, h, q⟩)
    fun hy => let ⟨u, v, D, h, q⟩ := h₂.mem hy; ⟨true :: u, v, D, h, q⟩

/-- Each run ends at a leaf. -/
theorem Sees.at_end {v : γ} {D : DecisionMap} {r : List Bool} : ∀ {T : Tr β} {g : List Bool → Walk γ} {u : List Bool},
    Sees P Q T g → g u = .ok v D r → ∃ y, T.Mem y ∧ Q v D y
  | .leaf y, _, _, ⟨_, _, h, q⟩, e => by rw [h] at e; cases e; exact ⟨y, rfl, q⟩
  | .node _ _ _, _, [], ⟨_, h, _⟩, e => by rw [h] at e; cases e
  | .node _ _ _, _, false :: _, ⟨_, _, _, h, _⟩, e => let ⟨y, hy, q⟩ := h.at_end e; ⟨y, .inl hy, q⟩
  | .node _ _ _, _, true :: _, ⟨_, _, _, _, h⟩, e => let ⟨y, hy, q⟩ := h.at_end e; ⟨y, .inr hy, q⟩

/-- A result without a choice is a leaf. -/
theorem Sees.leaf {v : γ} {D : DecisionMap} {r : List Bool} : ∀ {T : Tr β}, Sees P Q T g → g [] = .ok v D r →
    ∃ y, T = .leaf y ∧ Q v D y
  | .leaf y, ⟨_, _, h, q⟩, e => by rw [h] at e; cases e; exact ⟨y, rfl, q⟩
  | .node _ _ _, ⟨_, h, _⟩, e => by rw [h] at e; cases e

theorem Sees.bind {R : ε → DecisionMap → δ → Prop} {f : β → Tr δ} {h : γ → DecisionMap → List Bool → Walk ε} :
    ∀ {T : Tr β} {g : List Bool → Walk γ}, Sees P Q T g → (∀ v D y, Q v D y → Sees P R (f y) (h v D)) →
    Sees P R (T.bind f) fun ks => (g ks).bind h
  | .leaf y, g, ⟨v, D, e, q⟩, hi => by
    have : (fun ks => (g ks).bind h) = h v D := funext fun ks => by rw [e]; rfl
    rw [this]
    exact hi v D y q
  | .node _ _ _, _, ⟨i, e, p, h₁, h₂⟩, hi => ⟨i, congrArg (Walk.bind · _) e, p, h₁.bind hi, h₂.bind hi⟩

theorem Sees.map {R : ε → DecisionMap → δ → Prop} {f : β → δ} {h : γ → ε} (s : Sees P Q T g)
    (hi : ∀ v D y, Q v D y → R (h v) D (f y)) : Sees P R (T.map f) fun ks => (g ks).bind fun v D ks => .ok (h v) D ks :=
  s.bind fun v D y q => ⟨h v, D, fun _ => rfl, hi v D y q⟩

/-- Alternatives that are left over stay. -/
def Goes (g : List Bool → Walk γ) : Prop := ∀ {w v D r}, g w = .ok v D r → ∀ ks, g (w ++ ks) = .ok v D (r ++ ks)

theorem goes_of_ends {o : DecisionMap → List Bool → Walk γ} {D : DecisionMap}
    (h : ∀ {ks v D' r}, o D ks = .ok v D' r → Ends o D ks v D' r) : Goes (o D) := fun {w v D' r} e ks => by
  obtain ⟨⟨u, rfl, m⟩, _, _⟩ := h e
  rw [List.append_assoc]
  exact m _

/-- A reading that goes alike has the same tree. -/
theorem Sees.like {N : ID → ID → Prop} {R : γ → DecisionMap → ε → DecisionMap → Prop} (hN : ∀ i j, N i j → P i = P' j) :
    ∀ {T : Tr β} {g : List Bool → Walk γ} {g' : List Bool → Walk ε}, Sees P Q T g →
    (∀ ks, Like N R (g ks) (g' ks)) → Goes g' → Sees P' (fun v' D' y => ∃ v D, Q v D y ∧ R v D v' D') T g'
  | .leaf y, g, g', ⟨v, D, h, q⟩, l, hg => by
    have l₀ := l []
    rw [h] at l₀
    cases e : g' [] with
    | need i => rw [e] at l₀; exact l₀.elim
    | bad => rw [e] at l₀; exact l₀.elim
    | ok v' D' r =>
      rw [e] at l₀
      cases l₀.1
      exact ⟨v', D', fun ks => hg e ks, v, D, q, l₀.2⟩
  | .node _ _ _, _, g', ⟨i, h, p, h₁, h₂⟩, l, hg => by
    have l₀ := l []
    rw [h] at l₀
    cases e : g' [] with
    | ok _ _ _ => rw [e] at l₀; exact l₀.elim
    | bad => rw [e] at l₀; exact l₀.elim
    | need j =>
      rw [e] at l₀
      exact ⟨j, e, (hN i j l₀).symm.trans p, h₁.like hN (fun ks => l _) fun e => hg e,
        h₂.like hN (fun ks => l _) fun e => hg e⟩

/-- **Readings that go alike have the same tree.** -/
theorem trees_of_like {β' : Type} {Q' : γ → DecisionMap → β' → Prop} {f : β → γ} {f' : β' → γ}
    (hf : ∀ v D y, Q v D y → v = f y) (hf' : ∀ v D y, Q' v D y → v = f' y) :
    ∀ {T : Tr β} {T' : Tr β'} {g g' : List Bool → Walk γ}, Sees P Q T g → Sees P' Q' T' g' →
    (∀ ks, LikeLog P P' (g ks) (g' ks)) → T.map f = T'.map f'
  | .leaf _, .leaf _, _, _, ⟨_, _, h, q⟩, ⟨_, _, h', q'⟩, l => by
    have l := l []
    rw [h, h'] at l
    exact congrArg Tr.leaf ((hf _ _ _ q).symm.trans (l.2.1.trans (hf' _ _ _ q')))
  | .leaf _, .node _ _ _, _, _, ⟨_, _, h, _⟩, ⟨_, h', _⟩, l => by have l := l []; rw [h, h'] at l; exact l.elim
  | .node _ _ _, .leaf _, _, _, ⟨_, h, _⟩, ⟨_, _, h', _⟩, l => by have l := l []; rw [h, h'] at l; exact l.elim
  | .node _ _ _, .node _ _ _, _, _, ⟨_, h, p, h₁, h₂⟩, ⟨_, h', p', h₁', h₂'⟩, l => by
    have l₀ := l []
    rw [h, h'] at l₀
    show Tr.node _ _ _ = Tr.node _ _ _
    rw [← p, ← p', show P _ = P' _ from l₀]
    exact both₂ _ (trees_of_like hf hf' h₁ h₁' fun ks => l _) (trees_of_like hf hf' h₂ h₂' fun ks => l _)

/-- **Readings with the same tree go alike.** -/
theorem shapes_of_trees {β' : Type} {Q : List Bool → DecisionMap → β → Prop} {Q' : List Bool → DecisionMap → β' → Prop}
    {f : β → List Bool} {f' : β' → List Bool}
    (hf : ∀ v D y, Q v D y → v = f y) (hf' : ∀ v D y, Q' v D y → v = f' y) :
    ∀ {T : Tr β} {T' : Tr β'} {s s' : Shape (List Bool)}, Sees P Q T s.run → Sees P' Q' T' s'.run →
    T.map f = T'.map f' → Shape.like P P' (fun _ _ => true) s s' = true
  | .leaf _, .leaf _, s, s', ⟨_, _, h, q⟩, ⟨_, _, h', q'⟩, e => by
    have h := h []
    have h' := h' []
    cases s with
    | bad => cases h
    | need _ _ _ => cases h
    | ok _ _ =>
      cases s' with
      | bad => cases h'
      | need _ _ _ => cases h'
      | ok _ _ =>
        cases h
        cases h'
        injection e with e
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ((hf _ _ _ q).trans (e.trans (hf' _ _ _ q').symm)), rfl⟩
  | .leaf _, .node _ _ _, _, _, _, _, e => nomatch e
  | .node _ _ _, .leaf _, _, _, _, _, e => nomatch e
  | .node _ _ _, .node _ _ _, s, s', ⟨_, h, p, h₁, h₂⟩, ⟨_, h', p', h₁', h₂'⟩, e => by
    injection e with e₀ e₁ e₂
    cases s with
    | bad => cases h
    | ok _ _ => cases h
    | need _ _ _ =>
      cases s' with
      | bad => cases h'
      | ok _ _ => cases h'
      | need _ _ _ =>
        cases h
        cases h'
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (p.trans (e₀.trans p'.symm)), Bool.and_eq_true_iff.mpr
          ⟨shapes_of_trees hf hf' h₁ h₁' e₁, shapes_of_trees hf hf' h₂ h₂' e₂⟩⟩

theorem like_of_trees {β' : Type} {Q : List Bool → DecisionMap → β → Prop} {Q' : List Bool → DecisionMap → β' → Prop}
    {f : β → List Bool} {f' : β' → List Bool} {a a' : Ty} {ls : List (Leaf a)} {ls' : List (Leaf a')} {x : L a}
    {x' : L a'} {T : Tr β} {T' : Tr β'}
    (hf : ∀ v D y, Q v D y → v = f y) (hf' : ∀ v D y, Q' v D y → v = f' y)
    (h : Sees P Q T (demands ls x [])) (h' : Sees P' Q' T' (demands ls' x' []))
    (e : T.map f = T'.map f') (ks : List Bool) :
    LikeLog P P' (demands ls x [] ks) (demands ls' x' [] ks) := by
  rw [show demands ls x [] = _ from funext (demands_run ls x [])] at h ⊢
  rw [show demands ls' x' [] = _ from funext (demands_run ls' x' [])] at h' ⊢
  exact ((Shape.like_iff (P := P) (P' := P') (allRuns_honest ls x []) (allRuns_honest ls' x' []) rfl).mp
    (shapes_of_trees hf hf' h h' e) ks).1

/-- The number of runs of a kind is the number of leaves of that kind. -/
theorem Sees.count {o : DecisionMap → List Bool → Walk γ} (ho : Reading o) : ∀ {T : Tr β} {D : DecisionMap},
    Sees P Q T (o D) → ∃ m, ∀ n, m ≤ n → Within o n D ∧ ∀ (p : γ → Bool) (q : β → Bool),
      (∀ v D y, Q v D y → p v = q y) → ends p o n D = T.sum fun y => if q y then 1 else 0
  | .leaf y, D, ⟨v, D', h, q⟩ => ⟨0, fun n _ => by
      have d : Done o D := ⟨v, ho.done (h []) (Ext.refl D)⟩
      refine ⟨Within.le (n := 0) d (Nat.zero_le n), fun p q' e => ?_⟩
      rw [ends_ok (h []), e v D' y q]
      rfl⟩
  | .node _ l r, D, ⟨i, h, _, h₁, h₂⟩ => by
    have s := (ho.step h).2
    rw [show (fun ks => o D (false :: ks)) = o ((i, dec false) :: D) from funext fun ks => s false ks] at h₁
    rw [show (fun ks => o D (true :: ks)) = o ((i, dec true) :: D) from funext fun ks => s true ks] at h₂
    obtain ⟨m₁, h₁⟩ := h₁.count ho
    obtain ⟨m₂, h₂⟩ := h₂.count ho
    refine ⟨max m₁ m₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h₁ := h₁ n (by omega)
    have h₂ := h₂ n (by omega)
    refine ⟨.inr ⟨i, h, fun k => match k with | false => h₁.1 | true => h₂.1⟩, fun p q e => ?_⟩
    rw [ends_need h, h₁.2 p q e, h₂.2 p q e]
    rfl

end Sees

/-- **Trees with equally many leaves of each kind** have the same sum of anything that depends on the kind. -/
theorem sum_kinds {β γ : Type} {T : Tr β} {T' : Tr γ} (k : β → Bool × Bool) (k' : γ → Bool × Bool) {f : β → Nat}
    {f' : γ → Nat} (hc : ∀ p, (T.sum fun x => if decide (k x = p) then 1 else 0) =
      T'.sum fun x => if decide (k' x = p) then 1 else 0)
    (hf : ∀ x y, T.Mem x → T'.Mem y → k x = k' y → f x = f' y) : T.sum f = T'.sum f' := by
  have kind : ∀ {β : Type} {T : Tr β} {k : β → Bool × Bool} {f : β → Nat} {p c}, (∀ x, T.Mem x → k x = p → f x = c) →
      (T.sum fun x => if decide (k x = p) then f x else 0) =
        (T.sum fun x => if decide (k x = p) then 1 else 0) * c := by
    intro β T k f p c h
    induction T with
    | leaf y =>
      show (if decide (k y = p) then f y else 0) = (if decide (k y = p) then 1 else 0) * c
      by_cases e : k y = p
      · rw [decide_eq_true e, ite_eq_left rfl, ite_eq_left rfl, h y rfl e, Nat.one_mul]
      · rw [decide_eq_false e]
        exact (Nat.zero_mul c).symm
    | node _ _ _ h₁ h₂ =>
      show _ + _ = (_ + _) * c
      rw [h₁ fun x hx => h x (.inl hx), h₂ fun x hx => h x (.inr hx), Nat.add_mul]
  have none : ∀ {β : Type} {T : Tr β} {k : β → Bool × Bool} {p}, (∀ x, T.Mem x → ¬ k x = p) →
      ∀ g : β → Nat, (T.sum fun x => if decide (k x = p) then g x else 0) = 0 := fun h g =>
    zero_sum fun x hx => by rw [decide_eq_false (h x hx)]; rfl
  have some_ : ∀ {β : Type} {T : Tr β} {k : β → Bool × Bool} {p x}, T.Mem x → k x = p →
      (T.sum fun x => if decide (k x = p) then 1 else 0) ≠ 0 := by
    intro β T k p x hx e
    induction T with
    | leaf y =>
      cases hx
      show (if decide (k x = p) then 1 else 0) ≠ 0
      rw [decide_eq_true e]
      exact Nat.one_ne_zero
    | node _ _ _ h₁ h₂ =>
      intro h
      have h := Nat.add_eq_zero_iff.mp h
      exact hx.elim (fun hx => h₁ hx h.1) fun hx => h₂ hx h.2
  have here : ∀ {β : Type} (T : Tr β) (k : β → Bool × Bool) p, (∀ x, T.Mem x → ¬ k x = p) ∨ ∃ x, T.Mem x ∧ k x = p :=
    fun T k p => (all_or (fun x => ¬ k x = p) T).imp id fun ⟨x, hx, h⟩ => ⟨x, hx, Decidable.of_not_not h⟩
  have each : ∀ p, (T.sum fun x => if decide (k x = p) then f x else 0) =
      T'.sum fun x => if decide (k' x = p) then f' x else 0 := fun p => by
    rcases here T k p with h | ⟨x, hx, ex⟩
    · rcases here T' k' p with h' | ⟨y, hy, ey⟩
      · rw [none h, none h']
      · exact absurd ((hc p).symm.trans (none h _)) (some_ hy ey)
    · rcases here T' k' p with h' | ⟨y, hy, ey⟩
      · exact absurd ((hc p).trans (none h' _)) (some_ hx ex)
      · have same := hf x y hx hy (ex.trans ey.symm)
        rw [kind (c := f x) fun z hz ez => (hf z y hz hy (ez.trans ey.symm)).trans same.symm,
          kind (c := f x) fun z hz ez => (hf x z hx hz (ex.trans ez.symm)).symm, hc]
  have split : ∀ {β : Type} (T : Tr β) (k : β → Bool × Bool) (f : β → Nat), T.sum f =
      ((T.sum fun x => if decide (k x = (false, false)) then f x else 0) +
        T.sum fun x => if decide (k x = (false, true)) then f x else 0) +
      ((T.sum fun x => if decide (k x = (true, false)) then f x else 0) +
        T.sum fun x => if decide (k x = (true, true)) then f x else 0) := by
    intro β T k f
    induction T with
    | leaf y =>
      show f y =
        ((if decide (k y = (false, false)) then f y else 0) + if decide (k y = (false, true)) then f y else 0) +
        ((if decide (k y = (true, false)) then f y else 0) + if decide (k y = (true, true)) then f y else 0)
      rcases k y with ⟨_ | _, _ | _⟩ <;> simp
    | node _ _ _ h₁ h₂ =>
      show _ + _ = ((_ + _) + (_ + _)) + ((_ + _) + (_ + _))
      rw [h₁, h₂]
      omega
  rw [split T k f, split T' k' f', each, each, each, each]

/-! ## The two fields -/

/-- A pair of two bits. -/
abbrev Duo : Ty := .pair .bit .bit
/-- The fields of the environment: `x₁` is `false`, `x₂` is `true`. -/
def fld : Bool → Leaf Duo
  | false => .fst .bit
  | true => .snd .bit

/-- A map whose decisions are between two alternatives. -/
abbrev State : Type := {D : DecisionMap // TwoMap D}
def State.take (s : State) (i : ID) (k : Bool) : State := ⟨(i, dec k) :: s.1, s.2.cons i k⟩

variable {β : Type}

/-- The tree of all runs, with the maps at the leaves. -/
def view (P : ID → Option Nat) (z : β) : Shape β → State → Tr (β × State)
  | .ok y _, s => .leaf (y, s)
  | .need i a b, s => .node (P i) (view P z a (s.take i false)) (view P z b (s.take i true))
  | .bad, s => .leaf (z, s)

/-- The leaf is the result and the map. -/
def At (v : β) (D : DecisionMap) (y : β × State) : Prop := v = y.1 ∧ D = y.2.1

theorem view_sees {P : ID → Option Nat} {z : β} : ∀ {h : Shape β} {s : State}, h.Honest s.1 → (∀ ks, h.run ks ≠ .bad) →
    Sees P At (view P z h s) h.run
  | .ok y _, s, e, _ => ⟨y, s.1, fun _ => by cases e; rfl, rfl, rfl⟩
  | .need i _ _, _, ⟨h₁, h₂⟩, b =>
    ⟨i, rfl, rfl, view_sees (s := State.take _ i false) h₁ fun ks => b (false :: ks),
      view_sees (s := State.take _ i true) h₂ fun ks => b (true :: ks)⟩
  | .bad, _, _, b => (b [] rfl).elim

variable (d : Tm [] Duo) (P : ID → Option Nat)

/-- The reading of a field. -/
abbrev readF (l : Bool) : DecisionMap → List Bool → Walk Bool := demand (fld l) (envOf d)

/-- **The tree of a field.** -/
def askF (l : Bool) (s : State) : Tr (Bool × State) := view P false (bitOf (fld l) (envOf d) s.1) s

variable {d P} {l m : Bool} {s : State} {x : Bool × State}

theorem readF_like {D E : DecisionMap} (hD : TwoMap D) (h : LookOn (OfEnv d) D E) (ks : List Bool) :
    Like (fun i j => i = j ∧ OfEnv d i) (fun v D' v' E' => v = v' ∧ Beside (OfEnv d) D E D' E') (readF d l D ks)
      (readF d l E ks) := copy_local d 0 [] hD h _ D E (beside_refl ..) ks

theorem askF_sees (l : Bool) (s : State) : Sees P At (askF d P l s) (readF d l s.1) := by
  have e : readF d l s.1 = (bitOf (fld l) (envOf d) s.1).run := funext fun ks => demand_run ..
  have b : ∀ ks, readF d l s.1 ks ≠ .bad := fun ks => (readF_like s.2 (fun _ _ => rfl) ks).left
  rw [e] at b ⊢
  exact view_sees (Shape.Honest.bind (under_honest _) (head_honest ..)) b

theorem askF_leaf {v : Bool} {r : List Bool} {D : DecisionMap} (h : readF d l s.1 [] = .ok v D r) :
    askF d P l s = .leaf (v, s) := by
  have h := (demand_reading (fld l) (envOf d)).done h (Ext.refl _) []
  obtain ⟨⟨_, _⟩, e, q₁, q₂⟩ := (askF_sees (P := P) l s).leaf h
  cases q₁
  cases Subtype.ext q₂
  exact e

theorem askF_read {v : Bool} {t : State} (h : askF d P l s = .leaf (v, t)) :
    t = s ∧ ∀ ks, readF d l s.1 ks = .ok v s.1 ks := by
  have k := askF_sees (d := d) (P := P) l s
  rw [h] at k
  obtain ⟨_, _, k, rfl, rfl⟩ := k
  have k' := (demand_reading (fld l) (envOf d)).done (k []) (Ext.refl _)
  have := (Walk.ok.inj ((k []).symm.trans (k' []))).2.1
  exact ⟨Subtype.ext this, k'⟩

theorem askF_mem (h : (askF d P l s).Mem x) :
    Ext s.1 x.2.1 ∧ ∀ E, Ext x.2.1 E → ∀ ks, readF d l E ks = .ok x.1 E ks := by
  obtain ⟨u, v, D, e, q₁, q₂⟩ := (askF_sees l s).mem h
  obtain ⟨_, a, b⟩ := demand_ends _ _ (e [])
  rw [← q₁, ← q₂]
  exact ⟨a, b⟩

theorem askF_again (h : (askF d P l s).Mem x) : askF d P l x.2 = .leaf x :=
  askF_leaf ((askF_mem h).2 _ (Ext.refl _) [])

theorem askF_keep {v : Bool} (h : askF d P l s = .leaf (v, s)) (hx : (askF d P m s).Mem x) :
    askF d P l x.2 = .leaf (v, x.2) :=
  askF_leaf ((demand_reading (fld l) (envOf d)).done ((askF_read h).2 []) (askF_mem hx).1 [])

/-- One field after another, with their values. -/
def pairF (d : Tm [] Duo) (P : ID → Option Nat) (l m : Bool) (s : State) : Tr ((Bool × Bool) × State) :=
  (askF d P l s).bind fun x => (askF d P m x.2).map fun y => ((x.1, y.1), y.2)

theorem pairF_sees (l m : Bool) (s : State) : Sees P (fun vs D z => vs = [z.1.1, z.1.2] ∧ D = z.2.1) (pairF d P l m s)
    (demands [fld l, fld m] (envOf d) s.1) := by
  refine (askF_sees l s).bind (h := fun v D ks => ((readF d m D ks).bind fun v D ks => .ok [v] D ks).bind
    fun vs D ks => .ok (v :: vs) D ks) fun v D y q => ?_
  obtain ⟨rfl, rfl⟩ := q
  have a := ((askF_sees (d := d) (P := P) m y.2).map (R := fun vs D z => vs = [y.1, z.1.2] ∧ z.1.1 = y.1 ∧ D = z.2.1)
    (h := fun v => [y.1, v]) (f := fun z => ((y.1, z.1), z.2)) fun v D z q => ⟨by rw [q.1], rfl, q.2⟩).imp
      (Q' := fun vs D z => vs = [z.1.1, z.1.2] ∧ D = z.2.1) fun _ _ _ _ _ _ q => ⟨by rw [q.1, q.2.1], q.2.2⟩
  refine (congrArg (Sees P _ _) (funext fun ks => ?_)).mp a
  rw [Walk.bind_assoc]
  rfl

theorem pairF_mem {z : (Bool × Bool) × State} (h : (pairF d P l m s).Mem z) :
    askF d P l z.2 = .leaf (z.1.1, z.2) ∧ askF d P m z.2 = .leaf (z.1.2, z.2) := by
  obtain ⟨x, hx, h⟩ := mem_bind.mp h
  obtain ⟨y, hy, rfl⟩ := mem_map.mp h
  exact ⟨askF_keep (askF_again hx) hy, askF_again hy⟩

theorem dec_same : ∀ a b p q : Bool, decide ([a, b] = [p, q]) = decide ((a, b) = (p, q)) := by decide
theorem dec_flip : ∀ a b p q : Bool, decide ([a, b] = [q, p]) = decide ((b, a) = (p, q)) := by decide

/-- **The two orders of the fields have equally many runs with given values.** -/
theorem pairF_count (s : State) (p : Bool × Bool) : ((pairF d P l m s).sum fun z => if decide (z.1 = p) then 1 else 0) =
    (pairF d P m l s).sum fun z => if decide ((z.1.2, z.1.1) = p) then 1 else 0 := by
  obtain ⟨n₁, h₁⟩ := (pairF_sees (d := d) (P := P) l m s).count (demands_reading ..)
  obtain ⟨n₂, h₂⟩ := (pairF_sees (d := d) (P := P) m l s).count (demands_reading ..)
  obtain ⟨w₁, c₁⟩ := h₁ (max n₁ n₂) (Nat.le_max_left ..)
  obtain ⟨w₂, c₂⟩ := h₂ (max n₁ n₂) (Nat.le_max_right ..)
  let q : List Bool → Bool := fun vs => decide (vs = [p.1, p.2])
  let q' : List Bool → Bool := fun vs => decide (vs = [p.2, p.1])
  have a := c₁ q (fun z => decide (z.1 = p)) fun v D y h => by
    show decide (v = _) = _
    rw [h.1]
    exact dec_same ..
  have b := c₂ q' (fun z => decide ((z.1.2, z.1.1) = p)) fun v D y h => by
    show decide (v = _) = _
    rw [h.1]
    exact dec_flip ..
  have known : ∀ {g t : List (Leaf Duo)}, (∀ l ∈ t, l ∈ g) →
      ∀ E, Done (demands g (envOf d)) E → Done (demands t (envOf d)) E :=
    fun h _ ⟨_, hd⟩ => demands_known fun l hl => settled_of_ok (hd []) l (h l hl)
  have to : ∀ {a b : Leaf Duo}, ∀ l ∈ [a, b], l ∈ [b, a] := fun l hl => by
    rcases List.mem_cons.mp hl with h | h
    · exact h ▸ List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_singleton.mp h ▸ List.mem_cons_self
  have e := ends_same (p := q) (p' := q') (demands_reading ..) (demands_reading ..) (Reruns.two_of s.2) w₁ w₂
    (fun E _ _ => known to E) (fun E y y' _ _ hy hy' => by
      show decide (_ = _) = decide (_ = _)
      rw [known_values hy, known_values hy']
      exact (dec_same ..).trans (dec_flip ..).symm) fun E _ _ => known to E
  exact a.symm.trans (e.trans b)

variable (d P)

/-- **The two fields of an environment**, as trees that are shared. -/
def fields : World State where
  ask := askF d P
  again := askF_again
  keep := askF_keep
  still h := (askF_read (v := _) (t := _) h).1
  swap l s F hF := by
    have e : ∀ l m, ((askF d P l s).sum fun x => (askF d P m x.2).sum fun y => F y.2) =
        (pairF d P l m s).sum fun z => F z.2 := fun l m => by
      unfold pairF
      rw [sum_bind]
      exact sum_congr fun x _ => (sum_map (fun z : (Bool × Bool) × State => F z.2)
        (fun y : Bool × State => ((x.1, y.1), y.2)) _).symm
    rw [e, e]
    refine sum_kinds Prod.fst (fun z => (z.1.2, z.1.1)) (pairF_count s) fun x y hx hy h => ?_
    have h₁ := pairF_mem hx
    have h₂ := pairF_mem hy
    rw [show x.1 = _ from h] at h₁
    exact hF h₁.1 h₁.2 h₂.2 h₂.1

end Cleap.Trace.Obs.FieldsEnv.Nine
