import Cleap.Bridge.REP18Pack
library_module bridge

/-!
# Cleap.Bridge.REP27Follow: the bits of a shared value in another order (step REP27)

doc/TASK-LEAN-AFTER-562.md; doc/DESIGN.md D24, D33, Q22. A demand of a bit makes the decisions that the bit needs. This
module says that they don't depend on the order of the demands.

* `Traced o`: four laws of a reading `o`: what a finished reading says (`Ends`); with no alternatives left it decides
  nothing; it can **follow** a larger map in which it is settled, and then decides only what that map has; and two
  readings that both follow one map are the same reading.
* `demand_traced`, `demands_traced`: demands of the bits of a lifted value are traced.
* **`demands_swap`**: two bits asked for in one order, with a result, can be asked for in the other order, with the
  same two values and the same decisions, in another order.
-/

namespace Cleap.Trace.Obs.PairEnv

open KicsLean

/-- All that a map says is one of two alternatives. -/
def Two (E : DecisionMap) : Prop := ∀ i d, E.lookup i = some d → ∃ k, d = dec k

/-- **A reading whose decisions are its own needs.** -/
structure Traced {β : Type} (o : DecisionMap → List Bool → Walk β) : Prop where
  ends : ∀ {D D' ks ks' y}, o D ks = .ok y D' ks' → Ends o D ks y D' ks'
  still : ∀ {E E' r y}, o E [] = .ok y E' r → E' = E ∧ r = []
  follow : ∀ {D E y}, Two E → Ext D E → (∀ ks, o D ks ≠ .bad) → o E [] = .ok y E [] →
    ∃ u D', Ext D' E ∧ ∀ more, o D (u ++ more) = .ok y D' more
  same : ∀ {D E D₁ D₂ ks₁ ks₂ r₁ r₂ y₁ y₂}, o D ks₁ = .ok y₁ D₁ r₁ → o D ks₂ = .ok y₂ D₂ r₂ →
    Ext D₁ E → Ext D₂ E →
    y₁ = y₂ ∧ D₁ = D₂

theorem dec_inj {k k' : Bool} (h : dec k = dec k') : k = k' := by cases k <;> cases k' <;> first | rfl | cases h

theorem Traced.ok {β : Type} (z : β) : Traced fun D ks => .ok z D ks where
  ends h := .of_ok h
  still h := by cases h; exact ⟨rfl, rfl⟩
  follow _ hD _ h := by cases h; exact ⟨[], _, hD, fun _ => rfl⟩
  same h h' _ _ := by cases h; cases h'; exact ⟨rfl, rfl⟩

/-- A reading with no result at all. -/
theorem Traced.bad {β : Type} : Traced fun _ _ => (.bad : Walk β) where
  ends h := nomatch h
  still h := nomatch h
  follow _ _ _ h := nomatch h
  same h := nomatch h

theorem Traced.atChoice {β : Type} {i : ID} {ars : List Nat} {go : Nat → DecisionMap → List Bool → Walk β}
    (h : ∀ k, Traced (go k)) : Traced fun D ks => Trace.atChoice i ars D ks go where
  ends h' := .atChoice (fun k _ _ => (h k).ends) h'
  still {E E' r y} h' := by
    unfold Trace.atChoice at h'
    cases hl : E.lookup i with
    | some d =>
      rw [hl] at h'
      dsimp only at h'
      cases hp : d.pick ars with
      | none => rw [hp] at h'; cases h'
      | some k => rw [hp] at h'; exact (h k).still h'
    | none =>
      rw [hl] at h'
      dsimp only at h'
      cases ht : isTwo ars <;> rw [ht] at h' <;> cases h'
  follow {D E y} hT hD hb h' := by
    cases hl : D.lookup i with
    | some d =>
      cases hp : d.pick ars with
      | none => exact (hb [] (by simp only [Trace.atChoice, hl, hp])).elim
      | some k =>
        have hb' : ∀ ks, go k D ks ≠ .bad := fun ks e => hb ks (by simp only [Trace.atChoice, hl, hp]; exact e)
        simp only [Trace.atChoice, hD _ _ hl, hp] at h'
        obtain ⟨u, D', hD', hu⟩ := (h k).follow hT hD hb' h'
        exact ⟨u, D', hD', fun m => by simp only [Trace.atChoice, hl, hp]; exact hu m⟩
    | none =>
      cases ht : isTwo ars with
      | false => exact (hb [] (by simp only [Trace.atChoice, hl, ht])).elim
      | true =>
        have ha := isTwo_eq ht
        subst ha
        cases he : E.lookup i with
        | none => simp only [Trace.atChoice, he, ht] at h'; cases h'
        | some d =>
          obtain ⟨k, rfl⟩ := hT i d he
          simp only [Trace.atChoice, he, pick_dec] at h'
          have hb' : ∀ ks, go (altIx k) ((i, dec k) :: D) ks ≠ .bad := fun ks e =>
            hb (k :: ks) (by simp only [Trace.atChoice, hl, ht]; exact e)
          have hD₁ : Ext ((i, dec k) :: D) E := fun j d hj => by
            by_cases hij : j = i
            · subst hij
              exact he.trans ((Grows.lookup_cons_self ..).symm.trans hj)
            · exact hD j d ((Grows.lookup_cons_ne hij _ _).symm.trans hj)
          obtain ⟨u, D', hD', hu⟩ := (h _).follow hT hD₁ hb' h'
          exact ⟨k :: u, D', hD', fun m => by simp only [Trace.atChoice, hl, ht, List.cons_append]; exact hu m⟩
  same {D E D₁ D₂ ks₁ ks₂ r₁ r₂ y₁ y₂} h₁ h₂ e₁ e₂ := by
    cases hl : D.lookup i with
    | some d =>
      cases hp : d.pick ars with
      | none => simp only [Trace.atChoice, hl, hp] at h₁; cases h₁
      | some k =>
        simp only [Trace.atChoice, hl, hp] at h₁ h₂
        exact (h k).same h₁ h₂ e₁ e₂
    | none =>
      cases ht : isTwo ars with
      | false => simp only [Trace.atChoice, hl, ht] at h₁; cases h₁
      | true =>
        simp only [Trace.atChoice, hl, ht] at h₁ h₂
        cases ks₁ with
        | nil => cases h₁
        | cons k₁ ks₁ =>
          cases ks₂ with
          | nil => cases h₂
          | cons k₂ ks₂ =>
            have a₁ := e₁ _ _ (((h _).ends h₁).ext _ _ (Grows.lookup_cons_self ..))
            have a₂ := e₂ _ _ (((h _).ends h₂).ext _ _ (Grows.lookup_cons_self ..))
            cases dec_inj (Option.some.inj (a₁.symm.trans a₂))
            exact (h _).same h₁ h₂ e₁ e₂

/-- **One traced reading after another.** -/
theorem Traced.bind {β γ : Type} {o : DecisionMap → List Bool → Walk β} {f : β → DecisionMap → List Bool → Walk γ}
    (ho : Traced o) (hf : ∀ y, Traced (f y)) : Traced fun D ks => (o D ks).bind f where
  ends h := .bind ho.ends (hf _).ends h
  still {E E' r y} h := by
    cases hr : o E [] with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok z E₁ r₁ =>
      obtain ⟨rfl, rfl⟩ := ho.still hr
      rw [hr] at h
      exact (hf z).still h
  follow {D E y} hT hD hb h := by
    cases hr : o E [] with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok z E₁ r₁ =>
      obtain ⟨rfl, rfl⟩ := ho.still hr
      rw [hr] at h
      obtain ⟨u, D₁, hD₁, hu⟩ := ho.follow hT hD (fun ks => bind_not_bad (hb ks)) hr
      have hb' : ∀ ks, f z D₁ ks ≠ .bad := fun ks e => hb (u ++ ks) (by rw [hu]; exact e)
      obtain ⟨w, D₂, hD₂, hw⟩ := (hf z).follow hT hD₁ hb' h
      exact ⟨u ++ w, D₂, hD₂, fun m => by rw [List.append_assoc, hu]; exact hw m⟩
  same {D E D₁ D₂ ks₁ ks₂ r₁ r₂ y₁ y₂} h₁ h₂ e₁ e₂ := by
    cases hr₁ : o D ks₁ with
    | need i => rw [hr₁] at h₁; cases h₁
    | bad => rw [hr₁] at h₁; cases h₁
    | ok z₁ C₁ s₁ =>
      cases hr₂ : o D ks₂ with
      | need i => rw [hr₂] at h₂; cases h₂
      | bad => rw [hr₂] at h₂; cases h₂
      | ok z₂ C₂ s₂ =>
        rw [hr₁] at h₁
        rw [hr₂] at h₂
        obtain ⟨rfl, rfl⟩ := ho.same hr₁ hr₂ (((hf _).ends h₁).ext.trans e₁) (((hf _).ends h₂).ext.trans e₂)
        exact (hf _).same h₁ h₂ e₁ e₂

/-! ## Demands are traced -/

theorem walkBit_traced : ∀ x : Bool.L, Traced (walkBit x)
  | .false => .ok _
  | .true => .ok _
  | .choice _ _ alts => .atChoice fun k => walkBit_traced (alts k)
  | .fail => .bad
  | .hole _ => .bad
  | .guard _ _ _ => .bad
  | .cut => .bad

theorem walkPair_traced {α β : Type} : ∀ x : Pair.L α β, Traced (walkPair x)
  | .mk _ _ => .ok _
  | .choice _ _ alts => .atChoice fun k => walkPair_traced (alts k)
  | .fail => .bad
  | .hole _ => .bad
  | .guard _ _ _ => .bad
  | .cut => .bad

theorem walk_traced : (a : Ty) → (x : L a) → Traced (walk a x)
  | .bit, x => walkBit_traced x
  | .pair _ _, x => walkPair_traced x

theorem under_traced : {a : Ty} → (l : Leaf a) → (y : Head a) → Traced (under l y)
  | _, .bit, _ => .ok _
  | .pair a _, .fst l, y => .bind (walk_traced a y.1) (under_traced l)
  | .pair _ b, .snd l, y => .bind (walk_traced b y.2) (under_traced l)

theorem demand_traced {a : Ty} (l : Leaf a) (x : L a) : Traced (demand l x) :=
  .bind (walk_traced a x) (under_traced l)

theorem demands_traced {a : Ty} : ∀ (ls : List (Leaf a)) (x : L a), Traced (demands ls x)
  | [], _ => .ok _
  | l :: ls, x => .bind (demand_traced l x) fun _ => .bind (demands_traced ls x) fun _ => .ok _

/-! ## Two bits in the other order -/

/-- Two demands with a result, as two steps. -/
theorem demands_two {a : Ty} {l m : Leaf a} {x : L a} {D D' : DecisionMap} {ks r : List Bool} {vs : List Bool}
    (h : demands [l, m] x D ks = .ok vs D' r) : ∃ v w D₁ r₁, vs = [v, w] ∧ demand l x D ks = .ok v D₁ r₁ ∧
      demand m x D₁ r₁ = .ok w D' r := by
  change (demand l x D ks).bind _ = _ at h
  cases hr : demand l x D ks with
  | need i => rw [hr] at h; cases h
  | bad => rw [hr] at h; cases h
  | ok v D₁ r₁ =>
    rw [hr] at h
    change ((demand m x D₁ r₁).bind _).bind _ = _ at h
    cases hr' : demand m x D₁ r₁ with
    | need i => rw [hr'] at h; cases h
    | bad => rw [hr'] at h; cases h
    | ok w D₂ r₂ =>
      rw [hr'] at h
      cases h
      exact ⟨v, w, D₁, r₁, rfl, rfl, hr'⟩

/-- When both bits are known, both orders are there for nothing. -/
theorem demands_settled {a : Ty} {l m : Leaf a} {x : L a} {D : DecisionMap} {v w : Bool}
    (h : ∀ r, demand l x D r = .ok v D r) (h' : ∀ r, demand m x D r = .ok w D r) (r : List Bool) :
    demands [l, m] x D r = .ok [v, w] D r := by
  show (demand l x D r).bind _ = _
  rw [h]
  show ((demand m x D r).bind _).bind _ = _
  rw [h']
  rfl

/-- **Two bits in the other order**: from no decisions, with a result in one order, there is a run in the other order
with the same two values, and its map says the same of every choice. -/
theorem demands_swap {a : Ty} {l m : Leaf a} {x : L a} (hb : ∀ ks, demands [m, l] x [] ks ≠ .bad)
    (hb' : ∀ ks, demands [l, m] x [] ks ≠ .bad) {D : DecisionMap} {ks r : List Bool} {vs : List Bool}
    (hT : Two D) (h : demands [l, m] x [] ks = .ok vs D r) :
    ∃ v w u D', vs = [v, w] ∧ demands [m, l] x [] u = .ok [w, v] D' [] ∧ (∀ i, D'.lookup i = D.lookup i) := by
  obtain ⟨v, w, D₁, r₁, rfl, h₁, h₂⟩ := demands_two h
  have k₁ := (demand_ends l x h₁).settled D (demand_ends m x h₂).ext
  have k₂ := (demand_ends m x h₂).settled D (Ext.refl D)
  have nil : ∀ E : DecisionMap, Ext [] E := fun _ _ _ h => nomatch h
  obtain ⟨u, D', hD', hu⟩ := (demands_traced [m, l] x).follow hT (nil D) hb (demands_settled k₂ k₁ [])
  have hu₀ := hu []
  rw [List.append_nil] at hu₀
  obtain ⟨w', v', E₁, s₁, hv, g₁, g₂⟩ := demands_two hu₀
  cases hv
  have j₁ := (demand_ends m x g₁).settled D' (demand_ends l x g₂).ext
  have j₂ := (demand_ends l x g₂).settled D' (Ext.refl D')
  -- From the smaller map the first order can be run again, and it is the same run.
  obtain ⟨u', D'', hD'', hu'⟩ := (demands_traced [l, m] x).follow (fun i d hi => hT i d (hD' i d hi)) (nil D') hb'
    (demands_settled j₂ j₁ [])
  obtain ⟨_, rfl⟩ := (demands_traced [l, m] x).same h (hu' []) (Ext.refl D) (hD''.trans hD')
  refine ⟨_, _, u, D', rfl, hu₀, fun i => ?_⟩
  cases hi : D'.lookup i with
  | some d => exact (hD' i d hi).symm
  | none =>
    cases hj : D.lookup i with
    | none => rfl
    | some d => rw [hD'' i d hj] at hi; cases hi

end Cleap.Trace.Obs.PairEnv
