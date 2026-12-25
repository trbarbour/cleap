import Cleap.Bridge.REP10Branch

/-!
# Cleap.Bridge.REP22Alias: maps that record the same equations, whichever way each is written (step REP22)

doc/TASK-LEAN-AFTER-526.md, "REP22". An equation `x = y` between two unknowns is one entry of a decision map, `x := alias y` or
`y := alias x`. Which one it is decides the representative, and with it the names of everything below.

* `Known D E`: **`E` already records every entry of `D`**. An alias of `D` joins two names that have one representative in `E`,
  and a constructor of `D` is `E`'s decision for the same name. It can be computed. It is stronger than "every model of `E` is a
  model of `D`" (`Known.sat`): two unknowns that are both zero have equal values, but no representative in common.
* `Twin D E`: well-scoped maps that know each other's entries. So they have the same models (`Twin.same`).
* **Adding bindings keeps it, with any of the aliases written the other way round** (`Twin.turned`): both maps refuse, or both
  accept and are twins again. This includes the merging of two decided unknowns, argument by argument.
-/

namespace Cleap.REP22

open KicsLean KicsLean.DecisionMap
open Cleap.Tests.REP4Map (SameModels Both)

variable {D E F : DecisionMap}

/-! ## What one map records of the other -/

/-- `E` records the decision `d` for `x`. -/
def Records (E : DecisionMap) (x : ID) : Decision → Prop
  | .alias y => E.canon x = E.canon y
  | .ctor k a => E.decision x = some (.ctor k a)

instance (E : DecisionMap) (x : ID) : ∀ d, Decidable (Records E x d)
  | .alias y => inferInstanceAs (Decidable (E.canon x = E.canon y))
  | .ctor k a => inferInstanceAs (Decidable (E.decision x = some (.ctor k a)))

/-- `E` records every entry of `D`. -/
def Known (D E : DecisionMap) : Prop := ∀ e ∈ D, Records E e.1 e.2

instance (D E : DecisionMap) : Decidable (Known D E) := inferInstanceAs (Decidable (∀ e ∈ D, Records E e.1 e.2))

/-- Equal representatives give equal representatives one place down. -/
theorem canon_child {x y : ID} (t : Nat) (h : E.canon x = E.canon y) : E.canon (.arg t x) = E.canon (.arg t y) := by
  rw [canon_arg, canon_arg, h]

namespace Known

/-- **Reading a name through `D` first changes nothing for `E`.** No premise on the maps or the name. -/
theorem canon (h : Known D E) (x : ID) : E.canon (D.canon x) = E.canon x := by
  have all : ∀ f x, E.canon (D.canonF f x) = E.canon x := by
    intro f
    induction f with
    | zero => exact fun _ => rfl
    | succ f ih =>
      have look : ∀ r, E.canon (D.canonLook (D.canonF f) r) = E.canon r := fun r => by
        unfold canonLook
        split
        · rename_i j e; exact (ih j).trans (h _ (lookup_mem e)).symm
        · rfl
      intro x
      show E.canon (D.canonStep (D.canonF f) x) = E.canon x
      induction x with
      | prog _ => exact look _
      | arg t i ih => exact (look _).trans (canon_child t ih)
  rw [canon_eq (D := D)]; exact all _ x

/-- Names joined in `D` are joined in `E`. -/
theorem joined (h : Known D E) {x y : ID} (e : D.canon x = D.canon y) : E.canon x = E.canon y := by
  rw [← h.canon x, e, h.canon y]

theorem decision (h : Known D E) {x : ID} {k a : Nat} (e : D.decision x = some (.ctor k a)) : E.decision x = some (.ctor k a) := by
  have := h _ (lookup_mem e)
  simp only [Records, DecisionMap.decision, h.canon] at this
  exact this

theorem reach (h : Known D E) : ∀ {x : ID}, D.Reach [] x → E.Reach [] x
  | .prog _, _ => trivial
  | .arg _ _, ⟨r, m⟩ => by
    refine ⟨h.reach r, ?_⟩
    rcases m with ⟨k, a, e, l⟩ | ⟨_, m, _⟩
    · exact .inl ⟨k, a, h.decision e, l⟩
    · cases m

/-- **Every model of `E` is a model of `D`.** -/
theorem sat (h : Known D E) (hD : D.WellScoped) (hE : E.WellScoped) {σ : Valuation} (c : Coherent σ) (s : σ ⊨ E) : σ ⊨ D := by
  rintro ⟨x, d⟩ m
  have r := h.reach (ScopedIn.reach hD (hD.keys _ m))
  have q := h _ m
  cases d with
  | «alias» y =>
    have r' := h.reach (ScopedIn.reach hD (hD.targets _ _ m))
    simp only [Records] at q
    simp only [Decision.holds, decide_eq_true_eq]
    rw [← Reach.canon_eq hE c s r, ← Reach.canon_eq hE c s r', q]
  | ctor k a =>
    have := s _ (lookup_mem q)
    simp only [Decision.holds] at this ⊢
    rwa [Reach.canon_eq hE c s r] at this

/-- `E` may grow. -/
theorem mono (h : Known D E) (hE : E.WellScoped) (hF : F.WellScoped) (sub : ∀ e ∈ E, e ∈ F) : Known D F := by
  rintro ⟨x, d⟩ m
  have q := h _ m
  cases d with
  | «alias» y => simp only [Records] at q ⊢; rw [← canon_extends hF sub, q, canon_extends hF sub]
  | ctor k a => exact decision_extends hE hF sub q

theorem of_sub (hE : E.WellScoped) (sub : ∀ e ∈ D, e ∈ E) : Known D E := by
  rintro ⟨x, d⟩ m
  cases d with
  | «alias» y => exact canon_alias hE (sub _ m)
  | ctor k a =>
    have m := sub _ m
    have l := lookup_of_mem hE.nodup m
    show E.lookup (E.canon x) = _
    rw [canon_fix hE (hE.keys _ m) (by rw [l]; simp)]
    exact l

end Known

/-! ## Twins -/

/-- Well-scoped maps, each of which records the other's entries. -/
structure Twin (D E : DecisionMap) : Prop where
  left : D.WellScoped
  right : E.WellScoped
  to : Known D E
  back : Known E D

namespace Twin

theorem symm (h : Twin D E) : Twin E D := ⟨h.right, h.left, h.back, h.to⟩
theorem refl (h : D.WellScoped) : Twin D D := ⟨h, h, .of_sub h fun _ m => m, .of_sub h fun _ m => m⟩

/-- **So they have the same models.** Not conversely (`Cleap.Tests.REP22Alias`). -/
theorem same (h : Twin D E) : SameModels D E :=
  ⟨h.left, h.right, fun _ c => ⟨h.back.sat h.right h.left c, h.to.sat h.left h.right c⟩⟩

theorem joined (h : Twin D E) {x y : ID} : D.canon x = D.canon y ↔ E.canon x = E.canon y := ⟨h.to.joined, h.back.joined⟩

theorem decision (h : Twin D E) (x : ID) : D.decision x = E.decision x := by
  have none' : ∀ {D E : DecisionMap}, Twin D E → E.decision x = none → D.decision x = none := fun {D E} h n => by
    cases e : D.decision x with
    | none => rfl
    | some d => cases d with
      | «alias» y => exact absurd e (lookup_canon_ne_alias h.left x y)
      | ctor k a => rw [h.to.decision e] at n; cases n
  cases e : D.decision x with
  | none => exact (none' h.symm e).symm
  | some d => cases d with
    | «alias» y => exact absurd e (lookup_canon_ne_alias h.left x y)
    | ctor k a => exact (h.to.decision e).symm

end Twin

/-! ## Joining two names -/

/-- What one join that doesn't merge gives: the map with at most one new entry, between the two representatives. -/
structure Joins (D : DecisionMap) (i j : ID) (D' : DecisionMap) : Prop where
  ws : D'.WellScoped
  sub : ∀ e ∈ D, e ∈ D'
  joined : D'.canon i = D'.canon j
  new : ∀ e ∈ D', e ∈ D ∨ e = (D.canon i, .alias (D.canon j)) ∨ e = (D.canon j, .alias (D.canon i))

theorem joins_of {f : Nat} {i j : ID} {D' : DecisionMap} (hD : D.WellScoped) (hi : D.Reach [] i) (hj : D.Reach [] j)
    (n : ¬ MergeCase D i j) (h : D.addAliasF (f + 1) i j = some D') : Joins D i j D' := by
  have ws : D'.WellScoped := (step_alias hD hi hj n).ws D' ((addAliasF_nonmerge n f D.length).symm.trans h)
  rw [addAliasF_succ] at h
  have done : ∀ {x y : ID}, (x = D.canon i ∧ y = D.canon j) ∨ (x = D.canon j ∧ y = D.canon i) →
      (x, Decision.alias y) :: D = D' → Joins D i j D' := by
    intro x y q e
    subst e
    have sub : ∀ e ∈ D, e ∈ (x, Decision.alias y) :: D := fun _ m => List.mem_cons_of_mem _ m
    have a := canon_alias ws List.mem_cons_self
    refine ⟨ws, sub, ?_, fun e m => ?_⟩
    · rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [canon_extends ws sub, canon_extends ws sub] at a
      · exact a
      · exact a.symm
    · rcases List.mem_cons.mp m with rfl | m
      · rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      · exact .inl m
  split at h
  · rename_i e; cases h; exact ⟨ws, fun _ m => m, e, fun _ m => .inl m⟩
  · rename_i ne
    split at h
    · split at h
      · cases h
      · exact done (.inl ⟨rfl, rfl⟩) (Option.some.inj h)
    · split at h
      · cases h
      · exact done (.inr ⟨rfl, rfl⟩) (Option.some.inj h)
    · rename_i a b; exact absurd ⟨ne, ⟨_, _, a⟩, ⟨_, _, b⟩⟩ n
    · cases h

/-- The two sides are asked to join the same two classes, in either order. -/
def Paired (E : DecisionMap) (i j i' j' : ID) : Prop :=
  (E.canon i = E.canon i' ∧ E.canon j = E.canon j') ∨ (E.canon i = E.canon j' ∧ E.canon j = E.canon i')

theorem Paired.turn (h : Twin D E) {i j i' j' : ID} : Paired E i j i' j' → Paired D i' j' i j := by
  have b := fun {x y} => (h.joined (x := x) (y := y)).mpr
  rintro (⟨p, q⟩ | ⟨p, q⟩)
  · exact .inl ⟨b p.symm, b q.symm⟩
  · exact .inr ⟨b q.symm, b p.symm⟩

theorem Paired.mono (hF : F.WellScoped) (sub : ∀ e ∈ E, e ∈ F) {i j i' j' : ID} : Paired E i j i' j' → Paired F i j i' j' := by
  have up : ∀ {x y : ID}, E.canon x = E.canon y → F.canon x = F.canon y := fun {x y} e => by
    rw [← canon_extends hF sub x, e, canon_extends hF sub y]
  rintro (⟨p, q⟩ | ⟨p, q⟩)
  · exact .inl ⟨up p, up q⟩
  · exact .inr ⟨up p, up q⟩

theorem known_joins (h : Known D E) (hE : E.WellScoped) {i j i' j' : ID} (p : Paired E i j i' j') {D' E' : DecisionMap}
    (d : Joins D i j D') (e : Joins E i' j' E') : Known D' E' := by
  have q := h.mono hE e.ws e.sub
  have ij : E'.canon i = E'.canon j := by
    rcases p.mono e.ws e.sub with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b, e.joined]
    · rw [a, b, e.joined]
  intro x m
  rcases d.new x m with m | rfl | rfl
  · exact q x m
  · simp only [Records, q.canon, ij]
  · simp only [Records, q.canon, ij]

theorem merge_iff (h : Twin D E) {i j i' j' : ID} (p : Paired E i j i' j') : MergeCase D i j → MergeCase E i' j' := by
  rintro ⟨n, ⟨k, a, x⟩, ⟨k', a', y⟩⟩
  have x := h.to.decision x
  have y := h.to.decision y
  have n := fun e => n (h.joined.mpr e)
  simp only [DecisionMap.decision] at x y
  rcases p with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p] at x n <;> rw [q] at y n
  · exact ⟨n, ⟨_, _, x⟩, ⟨_, _, y⟩⟩
  · exact ⟨fun e => n e.symm, ⟨_, _, y⟩, ⟨_, _, x⟩⟩

/-- Joining argument by argument, given the statement for one argument. -/
theorem twin_args {f g : Nat} {ci cj ei ej : ID}
    (one : ∀ {D E : DecisionMap} {i j i' j' : ID} {D' E' : DecisionMap}, Twin D E → D.Reach [] i → D.Reach [] j →
      E.Reach [] i' → E.Reach [] j' → Paired E i j i' j' → D.addAliasF f i j = some D' → E.addAliasF g i' j' = some E' →
      Twin D' E') : ∀ (ts : List Nat) {D E D' E' : DecisionMap}, Twin D E →
      (∀ t ∈ ts, D.Reach [] (.arg t ci) ∧ D.Reach [] (.arg t cj) ∧ E.Reach [] (.arg t ei) ∧ E.Reach [] (.arg t ej) ∧
        Paired E (.arg t ci) (.arg t cj) (.arg t ei) (.arg t ej)) →
      aliasArgs (addAliasF f) ci cj ts D = some D' → aliasArgs (addAliasF g) ei ej ts E = some E' → Twin D' E'
  | [], _, _, _, _, h, _, x, y => by cases x; cases y; exact h
  | t :: ts, D, E, D', E', h, r, x, y => by
    simp only [aliasArgs, ID.child] at x y
    split at x
    · rename_i D₁ x₁
      split at y
      · rename_i E₁ y₁
        obtain ⟨a, b, c, d, p⟩ := r t List.mem_cons_self
        have h₁ := one h a b c d p x₁ y₁
        have sD := Extends.sub (addAliasF_aliasOnly _ _ _ _ _ x₁).extends
        have sE := Extends.sub (addAliasF_aliasOnly _ _ _ _ _ y₁).extends
        refine twin_args one ts h₁ (fun t m => ?_) x y
        obtain ⟨a, b, c, d, p⟩ := r t (List.mem_cons_of_mem _ m)
        exact ⟨a.extends h.left h₁.left sD, b.extends h.left h₁.left sD, c.extends h.right h₁.right sE,
          d.extends h.right h₁.right sE, p.mono h₁.right sE⟩
      · cases y
    · cases x

/-- **Joining the same two classes keeps twins**, whichever way each side is asked, and with any fuel that suffices. -/
theorem twin_alias : ∀ (f g : Nat) {D E : DecisionMap} {i j i' j' : ID} {D' E' : DecisionMap}, Twin D E →
    D.Reach [] i → D.Reach [] j → E.Reach [] i' → E.Reach [] j' → Paired E i j i' j' →
    D.addAliasF f i j = some D' → E.addAliasF g i' j' = some E' → Twin D' E'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x, _ => by cases x
  | _ + 1, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, y => by cases y
  | f + 1, g + 1, D, E, i, j, i', j', D', E', h, a, b, c, d, p, x, y => by
    by_cases m : MergeCase D i j
    · have m' := merge_iff h p m
      obtain ⟨n, ⟨k, u, l₁⟩, ⟨k₂, u₂, l₂⟩⟩ := m
      obtain ⟨n', ⟨k', u', l₃⟩, ⟨k₄, u₄, l₄⟩⟩ := m'
      rw [addAliasF_succ, ite_eq_right n, l₁, l₂] at x
      rw [addAliasF_succ, ite_eq_right n', l₃, l₄] at y
      dsimp only at x y
      split at x
      · rename_i q
        obtain ⟨rfl, rfl⟩ := q
        split at y
        · rename_i q
          obtain ⟨rfl, rfl⟩ := q
          have same : k = k' ∧ u = u' := by
            have z := h.to.decision l₁
            simp only [DecisionMap.decision] at z
            rcases p with ⟨p, _⟩ | ⟨p, _⟩ <;> rw [p] at z
            · rw [l₃] at z; cases z; exact ⟨rfl, rfl⟩
            · rw [l₄] at z; cases z; exact ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := same
          refine twin_args (twin_alias f g) (List.range u) h (fun t r => ?_) x y
          have r := List.mem_range.mp r
          have down : ∀ {F : DecisionMap} {z : ID}, F.WellScoped → F.lookup (F.canon z) = some (.ctor k u) →
              F.Reach [] (.arg t (F.canon z)) := fun w l =>
            ScopedIn.reach w ⟨w.keys _ (lookup_mem l), k, u, lookup_mem l, r⟩
          have idem : ∀ z, E.canon (E.canon z) = E.canon z := fun z => (Known.of_sub h.right fun _ m => m).canon z
          refine ⟨down h.left l₁, down h.left l₂, down h.right l₃, down h.right l₄, ?_⟩
          rcases p with ⟨p, q⟩ | ⟨p, q⟩
          · exact .inl ⟨canon_child t (by rw [h.to.canon, idem, p]), canon_child t (by rw [h.to.canon, idem, q])⟩
          · exact .inr ⟨canon_child t (by rw [h.to.canon, idem, p]), canon_child t (by rw [h.to.canon, idem, q])⟩
        · cases y
      · cases x
    · have m' : ¬ MergeCase E i' j' := fun m' => m (merge_iff h.symm (p.turn h) m')
      have x := joins_of h.left a b m x
      have y := joins_of h.right c d m' y
      exact ⟨x.ws, y.ws, known_joins h.to h.right p x y, known_joins h.back h.left (p.turn h) y x⟩

/-! ## Deciding a name -/

theorem ctor_of {i : ID} {k a : Nat} {D' : DecisionMap} (hD : D.WellScoped) (hi : D.Reach [] i)
    (h : D.addBind (i, .ctor k a) = some D') : D'.WellScoped ∧ (∀ e ∈ D, e ∈ D') ∧ D'.decision i = some (.ctor k a) ∧
      ∀ e ∈ D', e ∈ D ∨ e = (D.canon i, .ctor k a) := by
  have ws := (step_ctor hD hi).ws D' h
  simp only [addBind] at h
  split at h
  · cases h
    have sub : ∀ e ∈ D, e ∈ (D.canon i, Decision.ctor k a) :: D := fun _ m => List.mem_cons_of_mem _ m
    refine ⟨ws, sub, ?_, fun e m => (List.mem_cons.mp m).symm⟩
    have q := Known.of_sub ws (fun _ m => m) _ List.mem_cons_self
    simp only [Records, DecisionMap.decision, canon_extends ws sub] at q
    exact q
  · rename_i k' a' l
    split at h
    · rename_i q; cases h; obtain ⟨rfl, rfl⟩ := q; exact ⟨hD, fun _ m => m, l, fun _ m => .inl m⟩
    · cases h
  · cases h

/-- **Deciding one class keeps twins**, under whichever name. -/
theorem twin_ctor (h : Twin D E) {i i' : ID} (a : D.Reach [] i) (b : E.Reach [] i') (p : E.canon i = E.canon i') {k n : Nat}
    {D' E' : DecisionMap} (x : D.addBind (i, .ctor k n) = some D') (y : E.addBind (i', .ctor k n) = some E') : Twin D' E' := by
  have one : ∀ {D E : DecisionMap} {i i' : ID} {D' E' : DecisionMap}, Twin D E → D.Reach [] i → E.Reach [] i' →
      E.canon i = E.canon i' → D.addBind (i, .ctor k n) = some D' → E.addBind (i', .ctor k n) = some E' → Known D' E' := by
    intro D E i i' D' E' h a b p x y
    obtain ⟨_, _, _, new⟩ := ctor_of h.left a x
    obtain ⟨ws, sub, dec, _⟩ := ctor_of h.right b y
    have q := h.to.mono h.right ws sub
    intro e m
    rcases new e m with m | rfl
    · exact q e m
    · simp only [Records, DecisionMap.decision, q.canon] at dec ⊢
      rwa [← canon_extends ws sub i, p, canon_extends ws sub i']
  exact ⟨(ctor_of h.left a x).1, (ctor_of h.right b y).1, one h a b p x y, one h.symm b a (h.joined.mpr p.symm) y x⟩

/-! ## Adding bindings -/

/-- The same binding, or the same equation written the other way round. -/
inductive Turned : ID × Decision → ID × Decision → Prop where
  | same (b : ID × Decision) : Turned b b
  | flip (i j : ID) : Turned (i, .alias j) (j, .alias i)

/-- Two lists of bindings that differ only in the direction of some aliases. -/
inductive TurnedList : Binds → Binds → Prop where
  | nil : TurnedList [] []
  | cons {b c : ID × Decision} {bs cs : Binds} : Turned b c → TurnedList bs cs → TurnedList (b :: bs) (c :: cs)

theorem Turned.holds {b c : ID × Decision} (h : Turned b c) (σ : Valuation) : b.2.holds σ b.1 = c.2.holds σ c.1 := by
  cases h with
  | same => rfl
  | flip i j => simp only [Decision.holds]; exact decide_eq_decide.mpr eq_comm

/-- **One binding.** -/
theorem Twin.step (h : Twin D E) {b c : ID × Decision} (t : Turned b c) (hb : D.BindOK b) (hc : E.BindOK c) :
    Both Twin (D.addBind b) (E.addBind c) := by
  have sD := step_spec h.left hb
  have sE := step_spec h.right hc
  have go : ∀ {D E : DecisionMap} {b c : ID × Decision}, Twin D E → StepSpec D b → StepSpec E c →
      (∀ σ, b.2.holds σ b.1 = c.2.holds σ c.1) → ∀ {D'}, D.addBind b = some D' → E.addBind c ≠ none := by
    intro D E b c h sD sE t D' e n
    obtain ⟨σ, k, s⟩ := exists_model (sD.ws _ e)
    have s := (sD.sat _ e σ k).mp s
    obtain ⟨_, x⟩ := sE.complete σ k ((h.same.models σ k).mp s.1) (t σ ▸ s.2)
    rw [n] at x; cases x
  cases x : D.addBind b with
  | none => cases y : E.addBind c with
    | none => trivial
    | some E' => exact absurd x (go h.symm sE sD (fun σ => (t.holds σ).symm) y)
  | some D' => cases y : E.addBind c with
    | none => exact absurd y (go h sD sE t.holds x)
    | some E' =>
      show Twin D' E'
      cases t with
      | same =>
        obtain ⟨i, d⟩ := b
        cases d with
        | ctor k a => exact twin_ctor h hb.1 hc.1 rfl x y
        | «alias» j => exact twin_alias _ _ h hb.1 (hb.2 _ rfl) hc.1 (hc.2 _ rfl) (.inl ⟨rfl, rfl⟩) x y
      | flip i j => exact twin_alias _ _ h hb.1 (hb.2 _ rfl) hc.1 (hc.2 _ rfl) (.inr ⟨rfl, rfl⟩) x y

/-- The turned list is as well-scoped as the list was. -/
theorem Twin.scoped : ∀ {bs cs : Binds} {D E : DecisionMap}, Twin D E → TurnedList bs cs → BindsWS' D bs → BindsWS' E cs
  | [], _, _, _, _, .nil, _ => trivial
  | b :: bs, c :: cs, D, E, h, .cons t ts, hb => by
    have ok : E.BindOK c := by
      cases t with
      | same => exact ⟨h.to.reach hb.1.1, fun j e => h.to.reach (hb.1.2 j e)⟩
      | flip i j => exact ⟨h.to.reach (hb.1.2 j rfl), fun k e => by cases e; exact h.to.reach hb.1.1⟩
    refine ⟨ok, fun E' y => ?_⟩
    have s := h.step t hb.1 ok
    cases x : D.addBind b with
    | none => rw [x, y] at s; exact s.elim
    | some D' => rw [x, y] at s; exact Twin.scoped s ts (hb.2 _ x)

/-- **A list of bindings, any of its aliases turned**: both maps refuse it, or both accept it and are twins again. -/
theorem Twin.turned : ∀ {bs cs : Binds} {D E : DecisionMap}, Twin D E → TurnedList bs cs → BindsWS' D bs →
    Both Twin (D.addBinds bs) (E.addBinds cs)
  | [], _, _, _, h, .nil, _ => h
  | b :: bs, c :: cs, D, E, h, .cons t ts, hb => by
    have s := h.step t hb.1 (h.scoped (.cons t ts) hb).1
    simp only [addBinds]
    split <;> rename_i x <;> rw [x] at s <;> split <;> rename_i y <;> rw [y] at s
    · exact Twin.turned s ts (hb.2 _ x)
    · exact s.elim
    · exact s.elim
    · trivial

end Cleap.REP22
