import KicsLean.Invariants
theorem CleapLibraryModule.KicsLean.Unification.runtime : True := trivial

/-!
# KicsLean.Unification: W1, U1–U3 (step 2c)

The unification specification (doc/DESIGN.md, Lifted types; doc/TASK-2c.md, U1–U3), over
well-scoped maps (G8) and coherent valuations (G3):

* **U3** (`exists_model`): every well-scoped map is satisfied by a coherent valuation.
* **W1** (`addBind_wellScoped`): adding a well-scoped binding keeps the map well-scoped.
* **U2** (`addBind_sat_iff`, `addBinds_sat_iff`): after adding bindings, the satisfying
  valuations are exactly the earlier ones that satisfy the bindings.
* **U1** (`addBind_some_iff`, `addBinds_some_iff`): adding succeeds exactly when some
  coherent valuation satisfies the map and the bindings.

All are proved for every binding. Step 2c proved them for `ctor` bindings and for
aliasing when at least one side is undecided, with the merge of two decided variables
(C2) as the hypothesis `MergeSpec`. Step 2d (doc/TASK-2d.md, M1) proves the merge case
(`aliasSpec`, `mergeSpec`), so `MergeSpec` is a theorem and no longer a hypothesis of
anything. W2 for the occurs check is `occursF_stable`; for `resolve` it is in
`Completeness.lean`.

Step 2d also adds the binding-list test of H1 (`bindingTest`), which tells an ill-scoped
binding from an inconsistent one, with its soundness (`bindingTestFrom_success`,
`bindingTestFrom_inconsistent`).

Binding lists are well-scoped in the sense of G9, read along the map they build
(`BindsWS'`): each binding's ID, and each alias target, is reachable in the map built by
the earlier bindings, which is where "an earlier binding decides it" takes effect.
-/

namespace KicsLean

namespace DecisionMap

section Facts

variable {D : DecisionMap}

theorem ID.arg_ne : ∀ (t : Nat) (c : ID), ID.arg t c ≠ c
  | _, .prog _ => fun h => by cases h
  | _, .arg t' c => fun h => by
    injection h with _ h2
    exact ID.arg_ne t' c h2

theorem anyBelow_true {p : Nat → Bool} : ∀ {a}, anyBelow p a = true → ∃ t, t < a ∧ p t = true
  | 0, h => by simp [anyBelow] at h
  | a + 1, h => by
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, Nat.lt_succ_self a, h⟩
    · obtain ⟨t, ht, hp⟩ := anyBelow_true h; exact ⟨t, by omega, hp⟩

theorem anyBelow_of {p : Nat → Bool} : ∀ {a t}, t < a → p t = true → anyBelow p a = true
  | 0, _, ht, _ => absurd ht (Nat.not_lt_zero _)
  | a + 1, t, ht, hp => by
    simp only [anyBelow, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact .inr (anyBelow_of ht hp)
    · exact .inl hp

theorem not_mem_keys {i : ID} (h : D.lookup i = none) : i ∉ D.map Prod.fst := by
  intro hm
  obtain ⟨⟨i', d⟩, hm', he⟩ := List.mem_map.mp hm
  simp only at he
  subst he
  exact lookup_none h hm'

/-- An in-scope ID is not an argument of an undecided ID. -/
theorem ScopedIn.not_arg_of_undecided (hD : D.WellScoped) {c : ID} (hc : D.lookup c = none)
    {t : Nat} : ¬ D.ScopedIn (.arg t c) := by
  rintro ⟨_, k, a, hm, _⟩
  rw [lookup_of_mem hD.nodup hm] at hc; cases hc

/-- Reachable IDs are defined under every coherent valuation satisfying the map. -/
theorem Reach.defined (hD : D.WellScoped) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D) :
    ∀ {i : ID}, D.Reach [] i → Defined σ i
  | .prog _, _ => trivial
  | .arg t p, ⟨hp, h⟩ => by
    have hdp := Reach.defined hD hc hs hp
    refine ⟨hdp, ?_⟩
    rcases h with ⟨k, a, hd, ht⟩ | ⟨a, hm, _⟩
    · have := holds_ctor (hs _ (lookup_mem hd))
      rw [(canon_agree (hD.models hc hs) hdp).2] at this
      omega
    · simp at hm

end Facts

/-! ## U3: every well-scoped map has a model -/

section Model

variable {D : DecisionMap}

/-- The term of `i` under `D`, with fuel: the constructor its canonical ID is decided to,
with argument terms built the same way; constructor 0 with no arguments where nothing is
decided. -/
def build (D : DecisionMap) : Nat → ID → GTerm
  | 0, _ => .app 0 []
  | f + 1, i => match D.lookup (D.canon i) with
    | some (.ctor k a) => .app k ((List.range a).map fun t => build D f (.arg t (D.canon i)))
    | _ => .app 0 []

theorem build_canon {f : Nat} {x y : ID} (h : D.canon x = D.canon y) :
    D.build f x = D.build f y := by
  cases f <;> simp [build, h]

theorem build_stable (hD : D.WellScoped) {r : ID → Nat} (hr : IsRank D r)
    (hb : ∀ i, r i ≤ D.length) :
    ∀ n i, r (D.canon i) < n → ∀ f, n ≤ f → D.build f i = D.build n i
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hn, f, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [build]
    split
    · rename_i k a hl
      congr 1
      apply List.map_congr_left
      intro t ht
      have ht : t < a := List.mem_range.mp ht
      have hs : D.ScopedIn (.arg t (D.canon i)) :=
        ⟨hD.keys _ (lookup_mem hl), k, a, lookup_mem hl, ht⟩
      have h1 := (canon_scoped hD hr hb hs).2.2
      have h2 := hr.2 _ _ _ (lookup_mem hl) t ht
      exact build_stable hD hr hb n _ (by omega) f' (by omega)
    · rfl

/-- The valuation of a well-scoped map. -/
def model (D : DecisionMap) : Valuation := D.build (D.length + 1)

/-- The model of a well-scoped map is coherent and satisfies the map. -/
theorem model_spec (hD : D.WellScoped) : Coherent D.model ∧ (D.model ⊨ D) := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  refine ⟨?_, ?_⟩
  · intro i t ht
    simp only [model] at ht ⊢
    rcases hl : D.lookup (D.canon i) with _ | ⟨k, a⟩ | j
    · simp [build, hl] at ht
    · have e1 : D.build (D.length + 1) i = .app k ((List.range a).map
          fun t => D.build D.length (.arg t (D.canon i))) := by simp only [build, hl]
      simp only [e1, GTerm.arity_app, List.length_map, List.length_range] at ht
      simp only [e1, GTerm.args_app, List.getElem_map, List.getElem_range]
      have ht' : t < a := ht
      have hs : D.ScopedIn (.arg t (D.canon i)) :=
        ⟨hD.keys _ (lookup_mem hl), k, a, lookup_mem hl, ht'⟩
      have h1 := (canon_scoped hD hr hb hs).2.2
      have h2 := hr.2 _ _ _ (lookup_mem hl) t ht'
      have h3 := hb (D.canon i)
      rw [build_canon (canon_arg_decided hD hl ht')]
      exact (build_stable hD hr hb D.length _ (by omega) (D.length + 1) (by omega)).symm
    · simp [build, hl] at ht
  · intro e he
    obtain ⟨x, d⟩ := e
    cases d with
    | alias y =>
      simp only [Decision.holds, model]
      exact decide_eq_true (build_canon (canon_alias hD he))
    | ctor k a =>
      have hfix := canon_fix hD (hD.keys _ he) (by simp [lookup_of_mem hD.nodup he])
      simp only [Decision.holds, model, build, hfix, lookup_of_mem hD.nodup he]
      simp [GTerm.ctorIs, GTerm.index, GTerm.arity, GTerm.args]

/-- **U3.** Every well-scoped map is satisfied by some coherent valuation. -/
theorem exists_model (hD : D.WellScoped) : ∃ σ, Coherent σ ∧ (σ ⊨ D) :=
  ⟨D.model, model_spec hD⟩

/-- The model gives an undecided in-scope ID constructor 0 with no arguments. -/
theorem model_undecided (hD : D.WellScoped) {c : ID} (hs : D.ScopedIn c)
    (hl : D.lookup c = none) : D.model c = .app 0 [] := by
  have hfix := canon_fix hD hs (by simp [hl])
  simp only [model, build, hfix, hl]

end Model

/-! ## The occurs check -/

section Occurs

variable {D : DecisionMap}

/-- `x`'s term contains `c`: along alias and argument edges of the map. -/
inductive Dep (D : DecisionMap) (c : ID) : ID → Prop
  | base : Dep D c c
  | alias {x y : ID} : (x, Decision.alias y) ∈ D → Dep D c y → Dep D c x
  | arg {x : ID} {k a t : Nat} : (x, Decision.ctor k a) ∈ D → t < a → Dep D c (.arg t x) →
      Dep D c x

theorem occursF_succ (c : ID) (f : Nat) (j : ID) :
    D.occursF c (f + 1) j = (if D.canon j = c then true else match D.lookup (D.canon j) with
      | some (.ctor _ a) => anyBelow (fun t => D.occursF c f (.arg t (D.canon j))) a
      | _ => false) := rfl

/-- If `x` depends on an undecided in-scope `c`, the occurs check finds `c` in `x`. -/
theorem occursF_of_dep (hD : D.WellScoped) {r : ID → Nat} (hr : IsRank D r) {c : ID}
    (hc : D.ScopedIn c) (hcl : D.lookup c = none) :
    ∀ {x : ID}, Dep D c x → ∀ f, r x < f → D.occursF c f x = true := by
  intro x hx
  induction hx with
  | base =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [occursF_succ, canon_fix hD hc (by simp [hcl])]
    simp
  | @alias x y hm _ ih =>
    intro f hf
    have := hr.1 _ _ hm
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h := ih (f' + 1) (by omega)
    rw [occursF_succ] at h ⊢
    rw [canon_alias hD hm]
    exact h
  | @arg x k a t hm ht _ ih =>
    intro f hf
    have := hr.2 _ _ _ hm t ht
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hl := lookup_of_mem hD.nodup hm
    have hfix := canon_fix hD (hD.keys _ hm) (by simp [hl])
    have hne : x ≠ c := by rintro rfl; rw [hl] at hcl; cases hcl
    rw [occursF_succ, hfix, ite_eq_right hne, hl]
    exact anyBelow_of ht (ih f' (by omega))

/-- If the occurs check finds `c` in `j`, then `σ c` is `σ`'s term at `canon j` or a proper
subterm of it, under every coherent valuation satisfying the map. -/
theorem occursF_subterm (hD : D.WellScoped) {r : ID → Nat} (hr : IsRank D r)
    (hb : ∀ i, r i ≤ D.length) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D) (c : ID) :
    ∀ f j, D.occursF c f j = true → r (D.canon j) < f →
      D.canon j = c ∨ sizeOf (σ c) < sizeOf (σ (D.canon j))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, j, h, hf => by
    rw [occursF_succ] at h
    by_cases hcj : D.canon j = c
    · exact .inl hcj
    · rw [ite_eq_right hcj] at h
      split at h
      · rename_i k a hl
        obtain ⟨t, ht, hocc⟩ := anyBelow_true h
        have hsc : D.ScopedIn (D.canon j) := hD.keys _ (lookup_mem hl)
        have hs' : D.ScopedIn (.arg t (D.canon j)) := ⟨hsc, k, a, lookup_mem hl, ht⟩
        have h1 := (canon_scoped hD hr hb hs').2.2
        have h2 := hr.2 _ _ _ (lookup_mem hl) t ht
        have ih := occursF_subterm hD hr hb hc hs c f _ hocc (by omega)
        have hm := hD.models hc hs
        have hd : Defined σ (.arg t (D.canon j)) := ScopedIn.defined hs hs'
        have heq := (canon_agree hm hd).2
        have hctor := holds_ctor (hs _ (lookup_mem hl))
        simp only at hctor
        have harg : σ (.arg t (D.canon j)) ∈ (σ (D.canon j)).args := by
          rw [← hc (D.canon j) t (by omega)]
          exact List.getElem_mem _
        have hlt : sizeOf (σ (.arg t (D.canon j))) < sizeOf (σ (D.canon j)) := by
          cases hσ : σ (D.canon j) with
          | app k' as =>
            rw [hσ, GTerm.args_app] at harg
            have := List.sizeOf_lt_of_mem harg
            simp only [GTerm.app.sizeOf_spec]
            omega
        right
        rcases ih with ih | ih
        · rw [← ih, heq]; exact hlt
        · rw [heq] at ih; omega
      · cases h

/-- **W2 for the occurs check**: on a well-scoped map, the fuel `D.length + 1` is enough;
more fuel gives the same answer. -/
theorem occursF_stable (hD : D.WellScoped) {r : ID → Nat} (hr : IsRank D r)
    (hb : ∀ i, r i ≤ D.length) (c : ID) :
    ∀ n j, r (D.canon j) < n → ∀ f, n ≤ f → D.occursF c f j = D.occursF c n j
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, hn, f, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [occursF_succ, occursF_succ]
    split
    · rfl
    · split
      · rename_i k a hl
        have key : ∀ t, t < a → D.occursF c f' (.arg t (D.canon j)) =
            D.occursF c n (.arg t (D.canon j)) := by
          intro t ht
          have hs' : D.ScopedIn (.arg t (D.canon j)) :=
            ⟨hD.keys _ (lookup_mem hl), k, a, lookup_mem hl, ht⟩
          have h1 := (canon_scoped hD hr hb hs').2.2
          have h2 := hr.2 _ _ _ (lookup_mem hl) t ht
          exact occursF_stable hD hr hb c n _ (by omega) f' (by omega)
        clear hl
        induction a with
        | zero => rfl
        | succ a iha =>
          simp only [anyBelow]
          rw [key a (Nat.lt_succ_self a), iha (fun t ht => key t (by omega))]
      · rfl

end Occurs

/-! ## W1 for `ctor` bindings and undecided aliases -/

section W1

variable {D : DecisionMap}

/-- Adding a `ctor` entry at an undecided in-scope ID keeps the map well-scoped. -/
theorem wellScoped_add_ctor (hD : D.WellScoped) {c : ID} (hc : D.ScopedIn c)
    (hcl : D.lookup c = none) (k a : Nat) :
    DecisionMap.WellScoped ((c, Decision.ctor k a) :: D) := by
  have hsub : ∀ e ∈ D, e ∈ (c, Decision.ctor k a) :: D := fun e he => List.mem_cons_of_mem _ he
  have notArg : ∀ {t : Nat} {d : Decision}, (.arg t c, d) ∉ D := by
    intro t d hm
    exact ScopedIn.not_arg_of_undecided hD hcl (hD.keys _ hm)
  obtain ⟨r, hr⟩ := hD.acyclic
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.nodup_cons]; exact ⟨not_mem_keys hcl, hD.nodup⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ScopedIn.mono hsub hc
    · exact ScopedIn.mono hsub (hD.keys _ he)
  · intro i j hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact ScopedIn.mono hsub (hD.targets _ _ hm)
  · let isArg : ID → Bool := fun x => match x with
      | .arg _ c' => decide (c' = c)
      | .prog _ => false
    have isArg_key : ∀ x d, (x, d) ∈ D → isArg x = false := by
      intro x d hmD
      cases x with
      | prog _ => rfl
      | arg t c' =>
        simp only [isArg, decide_eq_false_iff_not]
        rintro rfl
        exact notArg hmD
    have isArg_target : ∀ x y, (x, Decision.alias y) ∈ D → isArg y = false := by
      intro x y hmD
      cases y with
      | prog _ => rfl
      | arg t c' =>
        simp only [isArg, decide_eq_false_iff_not]
        rintro rfl
        exact ScopedIn.not_arg_of_undecided hD hcl (hD.targets _ _ hmD)
    have isArg_c : isArg c = false := by
      cases c with
      | prog _ => rfl
      | arg t c' => simpa [isArg] using fun h => ID.arg_ne t c' h.symm
    refine ⟨fun x => if isArg x then 0 else r x + 1, fun i j hm => ?_,
      fun i k' a' hm t ht => ?_⟩
    · rcases List.mem_cons.mp hm with he | hmD
      · cases he
      · simp only [isArg_key _ _ hmD, isArg_target _ _ hmD, Bool.false_eq_true, ↓reduceIte,
          Nat.add_lt_add_iff_right]
        exact hr.1 _ _ hmD
    · rcases List.mem_cons.mp hm with he | hmD
      · have hic : i = c := (Prod.mk.inj he).1
        rw [hic]
        simp [isArg, isArg_c]
      · have hne : i ≠ c := by
          rintro rfl; rw [lookup_of_mem hD.nodup hmD] at hcl; cases hcl
        have : isArg (.arg t i) = false := by simp [isArg, hne]
        simp only [this, isArg_key _ _ hmD, Bool.false_eq_true, ↓reduceIte,
          Nat.add_lt_add_iff_right]
        exact hr.2 _ _ _ hmD t ht

/-- With less fuel the occurs check answers `true` at least as often: running out of fuel
counts as "occurs" (A1, V5: the bounded check is conservative at its fuel limit). -/
theorem occursF_antitone (c : ID) : ∀ {f g : Nat}, f ≤ g → ∀ j : ID,
    D.occursF c g j = true → D.occursF c f j = true
  | 0, _, _, _, _ => rfl
  | f + 1, 0, h, _, _ => absurd h (Nat.not_succ_le_zero f)
  | f + 1, g + 1, h, j, hg => by
    rw [occursF_succ] at hg ⊢
    by_cases hcj : D.canon j = c
    · rw [ite_eq_left hcj]
    · rw [ite_eq_right hcj] at hg ⊢
      split at hg
      · obtain ⟨t, ht, hp⟩ := anyBelow_true hg
        exact anyBelow_of ht (occursF_antitone c (Nat.le_of_succ_le_succ h) _ hp)
      · cases hg

/-- The occurs check at a successor fuel depends only on the canonical ID. -/
theorem occursF_succ_canon (c : ID) (f : Nat) {i j : ID} (h : D.canon i = D.canon j) :
    D.occursF c (f + 1) i = D.occursF c (f + 1) j := by
  rw [occursF_succ, occursF_succ, h]

/-- Aliasing an undecided in-scope `x` to an in-scope `y` whose term does not contain `x`
keeps the map well-scoped.

The rank of the extended map lifts every ID whose term contains `x` above `y`. "Contains"
is decided by the occurs check `D.occurs x`, not by the proposition `Dep D x`: the check is
closed under alias edges (it depends on the canonical ID only) and under argument edges (it
is antitone in fuel), it holds at `x` (`occursF_of_dep`), and the hypothesis says it fails
at `y`. So no classical case split is needed (TASK-A1, V5). -/
theorem wellScoped_add_alias (hD : D.WellScoped) {x y : ID} (hx : D.ScopedIn x)
    (hxl : D.lookup x = none) (hy : D.ScopedIn y) (hno : D.occurs x y = false) :
    DecisionMap.WellScoped ((x, Decision.alias y) :: D) := by
  have hsub : ∀ e ∈ D, e ∈ (x, Decision.alias y) :: D := fun e he => List.mem_cons_of_mem _ he
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  -- `g z`: the term of `z` contains `x`, decided by the occurs check.
  let g : ID → Bool := fun z => D.occurs x z
  have gx : g x = true :=
    occursF_of_dep hD hr hx hxl Dep.base (D.length + 1) (by have := hb x; omega)
  have gy : g y = false := hno
  have g_alias : ∀ {i j : ID}, (i, Decision.alias j) ∈ D → g i = g j := fun hm =>
    occursF_succ_canon x D.length (canon_alias hD hm)
  have g_arg : ∀ {i : ID} {k a t : Nat}, (i, Decision.ctor k a) ∈ D → t < a →
      g (.arg t i) = true → g i = true := by
    intro i k a t hm ht hgt
    have hl := lookup_of_mem hD.nodup hm
    have hfix := canon_fix hD (hD.keys _ hm) (by simp [hl])
    show D.occursF x (D.length + 1) i = true
    rw [occursF_succ, hfix]
    by_cases hix : i = x
    · rw [ite_eq_left hix]
    · rw [ite_eq_right hix, hl]
      exact anyBelow_of ht (occursF_antitone x (Nat.le_succ _) _ hgt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.nodup_cons]; exact ⟨not_mem_keys hxl, hD.nodup⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ScopedIn.mono hsub hx
    · exact ScopedIn.mono hsub (hD.keys _ he)
  · intro i j hm
    rcases List.mem_cons.mp hm with he | hm
    · obtain ⟨rfl, he⟩ := Prod.mk.inj he
      cases he
      exact ScopedIn.mono hsub hy
    · exact ScopedIn.mono hsub (hD.targets _ _ hm)
  · refine ⟨fun z => r z + (if g z = true then r y + 1 else 0), fun i j hm => ?_,
      fun i k a hm t ht => ?_⟩
    · rcases List.mem_cons.mp hm with he | hm
      · obtain ⟨rfl, he⟩ := Prod.mk.inj he
        cases he
        simp only [gx, gy, ↓reduceIte, Bool.false_eq_true]
        omega
      · have := hr.1 _ _ hm
        simp only [g_alias hm]
        split <;> omega
    · rcases List.mem_cons.mp hm with he | hm
      · cases he
      · have := hr.2 _ _ _ hm t ht
        by_cases hgt : g (.arg t i) = true
        · simp only [hgt, g_arg hm ht hgt, ↓reduceIte]; omega
        · simp only [hgt, Bool.false_eq_true, ↓reduceIte]; split <;> omega

end W1

/-! ## U1, U2 and W1 per binding -/

section Spec

variable {D : DecisionMap}

theorem sat_cons {σ : Valuation} {e : ID × Decision} {D : List (ID × Decision)} :
    (σ ⊨ e :: D) ↔ e.2.holds σ e.1 = true ∧ (σ ⊨ D) := by
  simp [Sat]

/-- The merge case of aliasing (C2): both canonical IDs decided, and different. -/
def MergeCase (D : DecisionMap) (i j : ID) : Prop :=
  D.canon i ≠ D.canon j ∧ (∃ k a, D.lookup (D.canon i) = some (.ctor k a)) ∧
    (∃ k a, D.lookup (D.canon j) = some (.ctor k a))

/-- Whether a lookup found a `ctor` entry, decided by cases (TASK-A1, V5). -/
instance decidableIsCtor (o : Option Decision) : Decidable (∃ k a, o = some (.ctor k a)) :=
  match o with
  | none => isFalse fun ⟨_, _, h⟩ => nomatch h
  | some (.alias _) => isFalse fun ⟨_, _, h⟩ => nomatch h
  | some (.ctor k a) => isTrue ⟨k, a, rfl⟩

/-- The merge case is decidable: a disequality of IDs and two lookups. So the case splits on
it in `aliasSpec` and `step_spec` need no classical reasoning (TASK-A1, A1.3). -/
instance decidableMergeCase (D : DecisionMap) (i j : ID) : Decidable (MergeCase D i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The specification of adding one binding: W1, U2 and the completeness half of U1. -/
structure StepSpec (D : DecisionMap) (b : ID × Decision) : Prop where
  /-- W1. -/
  ws : ∀ D', D.addBind b = some D' → D'.WellScoped
  /-- U2. -/
  sat : ∀ D', D.addBind b = some D' → ∀ σ, Coherent σ →
    ((σ ⊨ D') ↔ (σ ⊨ D) ∧ b.2.holds σ b.1 = true)
  /-- U1, completeness: a satisfiable binding is added. -/
  complete : ∀ σ, Coherent σ → (σ ⊨ D) → b.2.holds σ b.1 = true → ∃ D', D.addBind b = some D'

/-- A well-scoped binding (G9): its ID and its alias target are reachable in `D`. -/
def BindOK (D : DecisionMap) : ID × Decision → Prop
  | (i, d) => D.Reach [] i ∧ ∀ j, d = .alias j → D.Reach [] j

/-- **The merge case, stated** (the brief allows it): the specification of adding
`alias j` when `i` and `j` have different, decided canonical IDs. -/
def MergeSpec : Prop :=
  ∀ (D : DecisionMap) (i j : ID), D.WellScoped → D.Reach [] i → D.Reach [] j →
    MergeCase D i j → StepSpec D (i, .alias j)

/-- Under a model, a reachable ID and its canonical ID have the same term. -/
theorem Reach.canon_eq (hD : D.WellScoped) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D)
    {i : ID} (hi : D.Reach [] i) : σ (D.canon i) = σ i :=
  (canon_agree (hD.models hc hs) (Reach.defined hD hc hs hi)).2

/-- **W1, U1, U2 for a `ctor` binding.** -/
theorem step_ctor (hD : D.WellScoped) {i : ID} {k a : Nat} (hi : D.Reach [] i) :
    StepSpec D (i, .ctor k a) := by
  have hci := Reach.scoped_canon hD rfl hi
  rcases hl : D.lookup (D.canon i) with _ | ⟨k', a'⟩ | j'
  · have hadd : D.addBind (i, .ctor k a) = some ((D.canon i, .ctor k a) :: D) := by
      simp [addBind, hl]
    refine ⟨fun D' h => ?_, fun D' h σ hc => ?_, fun _ _ _ _ => ⟨_, hadd⟩⟩
    · rw [hadd] at h; cases h; exact wellScoped_add_ctor hD hci hl k a
    · rw [hadd] at h; cases h
      rw [sat_cons]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        simp only [Decision.holds] at h1 ⊢
        rwa [← Reach.canon_eq hD hc h2 hi]
      · rintro ⟨h2, h1⟩
        refine ⟨?_, h2⟩
        simp only [Decision.holds] at h1 ⊢
        rwa [Reach.canon_eq hD hc h2 hi]
  · by_cases heq : k = k' ∧ a = a'
    · obtain ⟨rfl, rfl⟩ := heq
      have hadd : D.addBind (i, .ctor k a) = some D := by simp [addBind, hl]
      refine ⟨fun D' h => ?_, fun D' h σ hc => ?_, fun _ _ _ _ => ⟨_, hadd⟩⟩
      · rw [hadd] at h; cases h; exact hD
      · rw [hadd] at h; cases h
        refine ⟨fun h2 => ⟨h2, ?_⟩, fun h => h.1⟩
        have := h2 _ (lookup_mem hl)
        simp only [Decision.holds] at this ⊢
        rwa [← Reach.canon_eq hD hc h2 hi]
    · have hadd : D.addBind (i, .ctor k a) = none := by simp [addBind, hl, heq]
      refine ⟨(fun D' h => by rw [hadd] at h; cases h), (fun D' h => by rw [hadd] at h; cases h),
        fun σ hc hs hh => ?_⟩
      exfalso
      have h1 := holds_ctor (hs _ (lookup_mem hl))
      have h2 := holds_ctor hh
      simp only at h1 h2
      rw [Reach.canon_eq hD hc hs hi] at h1
      exact heq ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩
  · exact absurd hl (lookup_canon_ne_alias hD i j')

theorem addAliasF_succ (f : Nat) (i j : ID) :
    D.addAliasF (f + 1) i j =
      if D.canon i = D.canon j then some D
      else match D.lookup (D.canon i), D.lookup (D.canon j) with
        | none, _ => if D.occurs (D.canon i) (D.canon j) then none
            else some ((D.canon i, .alias (D.canon j)) :: D)
        | _, none => if D.occurs (D.canon j) (D.canon i) then none
            else some ((D.canon j, .alias (D.canon i)) :: D)
        | some (.ctor k a), some (.ctor k' a') =>
          if k = k' ∧ a = a' then aliasArgs (addAliasF f) (D.canon i) (D.canon j) (List.range a) D
          else none
        | _, _ => none := rfl

/-- The occurs check succeeding rules out every model that makes the two IDs equal. -/
theorem occurs_no_model (hD : D.WellScoped) {x y : ID} (hy : D.ScopedIn y)
    (hyl : ∀ j', D.lookup y ≠ some (.alias j')) (hxy : x ≠ y) (hocc : D.occurs x y = true)
    {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ D) : σ x ≠ σ y := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  have hfix := canon_fix hD hy hyl
  have := occursF_subterm hD hr hb hc hs x (D.length + 1) y hocc (by rw [hfix]; have := hb y; omega)
  rw [hfix] at this
  intro he
  rcases this with h | h
  · exact hxy h.symm
  · rw [he] at h; exact Nat.lt_irrefl _ h

/-- **W1, U1, U2 for an alias binding, except the merge case.** -/
theorem step_alias (hD : D.WellScoped) {i j : ID} (hi : D.Reach [] i) (hj : D.Reach [] j)
    (hnm : ¬ MergeCase D i j) : StepSpec D (i, .alias j) := by
  have hci := Reach.scoped_canon hD rfl hi
  have hcj := Reach.scoped_canon hD rfl hj
  have hni := lookup_canon_ne_alias hD i
  have hnj := lookup_canon_ne_alias hD j
  have heqv : ∀ σ, Coherent σ → (σ ⊨ D) →
      (σ (D.canon i) = σ (D.canon j) ↔ σ i = σ j) := by
    intro σ hc hs
    rw [Reach.canon_eq hD hc hs hi, Reach.canon_eq hD hc hs hj]
  have hdef : D.addBind (i, .alias j) = D.addAliasF (D.length + 1) i j := rfl
  by_cases hcc : D.canon i = D.canon j
  · have hadd : D.addBind (i, .alias j) = some D := by rw [hdef, addAliasF_succ, ite_eq_left hcc]
    refine ⟨fun D' h => ?_, fun D' h σ hc => ?_, fun _ _ _ _ => ⟨_, hadd⟩⟩
    · rw [hadd] at h; cases h; exact hD
    · rw [hadd] at h; cases h
      refine ⟨fun hs => ⟨hs, ?_⟩, fun h => h.1⟩
      simp only [Decision.holds, decide_eq_true_eq]
      exact (heqv σ hc hs).mp (by rw [hcc])
  -- the case where one side is undecided: alias it to the other
  have undecided : ∀ {x y : ID}, D.ScopedIn x → D.lookup x = none → D.ScopedIn y →
      (∀ j', D.lookup y ≠ some (.alias j')) → x ≠ y →
      (∀ σ, Coherent σ → (σ ⊨ D) → (σ x = σ y ↔ σ i = σ j)) →
      ∀ res, res = (if D.occurs x y then none else some ((x, Decision.alias y) :: D)) →
        D.addBind (i, .alias j) = res → StepSpec D (i, .alias j) := by
    intro x y hx hxl hy hyl hxy hiff res hres hadd
    by_cases hocc : D.occurs x y = true
    · rw [hres, ite_eq_left hocc] at hadd
      refine ⟨(fun D' h => by rw [hadd] at h; cases h), (fun D' h => by rw [hadd] at h; cases h),
        fun σ hc hs hh => ?_⟩
      simp only [Decision.holds, decide_eq_true_eq] at hh
      exact absurd ((hiff σ hc hs).mpr hh) (occurs_no_model hD hy hyl hxy hocc hc hs)
    · rw [hres, ite_eq_right hocc] at hadd
      refine ⟨fun D' h => ?_, fun D' h σ hc => ?_, fun _ _ _ _ => ⟨_, hadd⟩⟩
      · rw [hadd] at h; cases h
        exact wellScoped_add_alias hD hx hxl hy (by simpa using hocc)
      · rw [hadd] at h; cases h
        rw [sat_cons]
        simp only [Decision.holds, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, (hiff σ hc h2).mp h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨(hiff σ hc h2).mpr h1, h2⟩
  rcases hl1 : D.lookup (D.canon i) with _ | ⟨k, a⟩ | x
  · exact undecided hci hl1 hcj hnj hcc (heqv) _ rfl
      (by rw [hdef, addAliasF_succ, ite_eq_right hcc, hl1])
  · rcases hl2 : D.lookup (D.canon j) with _ | ⟨k', a'⟩ | y
    · exact undecided hcj hl2 hci hni (Ne.symm hcc)
        (fun σ hc hs => by rw [eq_comm]; exact heqv σ hc hs) _ rfl
        (by rw [hdef, addAliasF_succ, ite_eq_right hcc, hl1, hl2])
    · exact absurd ⟨hcc, ⟨k, a, hl1⟩, ⟨k', a', hl2⟩⟩ hnm
    · exact absurd hl2 (hnj y)
  · exact absurd hl1 (hni x)

/-! ## M1: the merge case (step 2d)

Aliasing two different, decided canonical IDs `ci`, `cj` with the same constructor
aliases their argument holes pairwise, each by a recursive `addAliasF` on the map the
earlier pairs built (C2). The proof (`aliasSpec`) is an induction on the fuel, with the
specification of one aliasing step (`AliasSpec`) as the induction statement.

The fuel is bounded through the *ancestors* of the recursion: the list `A` of decided
canonical IDs that the current call is merging below. Every rank of the current map puts
the current canonical ID strictly below each ancestor, so the ancestors are distinct
`ctor` keys; merging adds only `alias` entries (`addAliasF_aliasOnly`), so there are never
more ancestors than `ctor` entries in the original map. The fuel `D.length + 1` of
`addBind` is therefore never exhausted on a well-scoped map (doc/TASK-2d.md, M1). -/

section Merge

/-- In a well-scoped map, an in-scope ID is reachable. -/
theorem ScopedIn.reach (hD : D.WellScoped) : ∀ {i : ID}, D.ScopedIn i → D.Reach [] i
  | .prog _, _ => trivial
  | .arg t p, ⟨hp, k, a, hm, ht⟩ => by
    refine ⟨ScopedIn.reach hD hp, .inl ⟨k, a, ?_, ht⟩⟩
    have hl := lookup_of_mem hD.nodup hm
    simp only [decision, canon_fix hD hp (by simp [hl]), hl]

/-- Canonicalising an in-scope ID does not raise its rank, for every rank of the map. -/
theorem canon_le_rank (hD : D.WellScoped) {r : ID → Nat} (hr : IsRank D r) {j : ID}
    (hj : D.ScopedIn j) : r (D.canon j) ≤ r j := by
  have h1 := chain_stable hD hr (max (r j + 1) (D.length + 1)) j (by omega) hj
  have h2 := canonF_stable hD (max (r j + 1) (D.length + 1)) j (by omega)
  rw [canon_eq, ← h2]
  exact h1.2.2.2

theorem IsRank.mono {D' : DecisionMap} {r : ID → Nat} (h : Extends D' D) (hr : IsRank D' r) :
    IsRank D r := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨fun i j hm => hr.1 i j (List.mem_append_right _ hm),
    fun i k a hm => hr.2 i k a (List.mem_append_right _ hm)⟩

/-- `D'` is `D` with `alias` entries added in front. -/
def AliasOnly (D' D : DecisionMap) : Prop :=
  ∃ e : DecisionMap, D' = e ++ D ∧ ∀ x ∈ e, ∃ j, x.2 = Decision.alias j

theorem AliasOnly.refl (D : DecisionMap) : AliasOnly D D := ⟨[], rfl, by simp⟩

theorem AliasOnly.trans {D₁ D₂ D₃ : DecisionMap} (h₁ : AliasOnly D₂ D₁) (h₂ : AliasOnly D₃ D₂) :
    AliasOnly D₃ D₁ := by
  obtain ⟨e₁, rfl, h₁⟩ := h₁
  obtain ⟨e₂, rfl, h₂⟩ := h₂
  refine ⟨e₂ ++ e₁, by simp, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h₂ x hx
  · exact h₁ x hx

theorem AliasOnly.extends {D' : DecisionMap} (h : AliasOnly D' D) : Extends D' D := by
  obtain ⟨e, rfl, _⟩ := h; exact ⟨e, rfl⟩

theorem aliasArgs_aliasOnly {rec : DecisionMap → ID → ID → Option DecisionMap}
    (hrec : ∀ D i j D', rec D i j = some D' → AliasOnly D' D) (ci cj : ID) :
    ∀ ts D D', aliasArgs rec ci cj ts D = some D' → AliasOnly D' D
  | [], D, D', h => by simp only [aliasArgs, Option.some.injEq] at h; subst h; exact .refl _
  | t :: ts, D, D', h => by
    simp only [aliasArgs] at h
    split at h
    · rename_i D₁ h₁
      exact (hrec _ _ _ _ h₁).trans (aliasArgs_aliasOnly hrec ci cj ts D₁ D' h)
    · cases h

/-- Aliasing adds only `alias` entries. -/
theorem addAliasF_aliasOnly : ∀ f D i j D', addAliasF f D i j = some D' → AliasOnly D' D
  | 0, _, _, _, _, h => by simp [addAliasF] at h
  | f + 1, D, i, j, D', h => by
    simp only [addAliasF] at h
    split at h
    · cases h; exact .refl _
    · split at h
      · split at h
        · cases h
        · cases h; exact ⟨[_], rfl, by simp⟩
      · split at h
        · cases h
        · cases h; exact ⟨[_], rfl, by simp⟩
      · split at h
        · exact aliasArgs_aliasOnly (addAliasF_aliasOnly f) _ _ _ _ _ h
        · cases h
      · cases h

/-- The keys of the `ctor` entries. -/
def ctorKeys (D : DecisionMap) : List ID :=
  D.filterMap fun e => match e.2 with
    | .ctor _ _ => some e.1
    | .alias _ => none

theorem ctorKeys_aliasOnly {D' : DecisionMap} (h : AliasOnly D' D) : D'.ctorKeys = D.ctorKeys := by
  obtain ⟨e, rfl, he⟩ := h
  simp only [ctorKeys, List.filterMap_append]
  suffices hn : e.filterMap (fun e : ID × Decision => match e.2 with
      | .ctor _ _ => some e.1
      | .alias _ => none) = [] by rw [hn]; rfl
  apply List.filterMap_eq_nil_iff.mpr
  intro x hx
  obtain ⟨j, hj⟩ := he x hx
  simp [hj]

theorem mem_ctorKeys {i : ID} {k a : Nat} (h : (i, Decision.ctor k a) ∈ D) : i ∈ D.ctorKeys :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem ctorKeys_length_le (D : DecisionMap) : D.ctorKeys.length ≤ D.length :=
  List.length_filterMap_le _ _

/-- `List.mem_erase_of_ne` (one direction), proved here by induction: the core lemma depends
on `Classical.choice` in Lean 4.25 (TASK-A1, A1.3). -/
theorem mem_erase_of_ne_constr {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, a ∈ l → a ∈ l.erase b
  | c :: l, h => by
    by_cases hcb : c = b
    · subst hcb
      have : (c :: l).erase c = l := by simp
      rw [this]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hab
      · exact h
    · have : (c :: l).erase b = c :: l.erase b := by simp [hcb]
      rw [this]
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_erase_of_ne_constr hab h)

/-- `List.length_erase_of_mem`, proved here by induction for the same reason. -/
theorem length_erase_of_mem_constr {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (l.erase a).length + 1 = l.length
  | c :: l, h => by
    by_cases hca : c = a
    · subst hca
      have : (c :: l).erase c = l := by simp
      rw [this]; rfl
    · have : (c :: l).erase a = c :: l.erase a := by simp [hca]
      rw [this]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hca
      · simp only [List.length_cons, length_erase_of_mem_constr h]

/-- A duplicate-free list inside another is no longer. -/
theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {l₁ : List α} (l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l₁, l₂, hnd, hsub => by
    simp only [List.nodup_cons] at hnd
    have hx : x ∈ l₂ := hsub x List.mem_cons_self
    have ih := nodup_length_le (l₂.erase x) hnd.2 (fun y hy => by
      have hyx : y ≠ x := fun e => hnd.1 (e ▸ hy)
      exact mem_erase_of_ne_constr hyx (hsub y (List.mem_cons_of_mem _ hy)))
    have hl := length_erase_of_mem_constr hx
    simp only [List.length_cons]
    omega

/-- The specification of one aliasing step at fuel `f`: W1, U2 and the completeness half
of U1 for `addAliasF f D i j`. -/
structure AliasSpec (f : Nat) (D : DecisionMap) (i j : ID) : Prop where
  ws : ∀ D', D.addAliasF f i j = some D' → D'.WellScoped
  sat : ∀ D', D.addAliasF f i j = some D' → ∀ σ, Coherent σ →
    ((σ ⊨ D') ↔ (σ ⊨ D) ∧ σ i = σ j)
  complete : ∀ σ, Coherent σ → (σ ⊨ D) → σ i = σ j → ∃ D', D.addAliasF f i j = some D'

/-- Outside the merge case, the fuel is not used. -/
theorem addAliasF_nonmerge {i j : ID} (hnm : ¬ MergeCase D i j) (f g : Nat) :
    D.addAliasF (f + 1) i j = D.addAliasF (g + 1) i j := by
  rw [addAliasF_succ, addAliasF_succ]
  split
  · rfl
  · rename_i hcc
    split
    · rfl
    · rfl
    · rename_i k a k' a' hl hl'
      exact absurd ⟨hcc, ⟨k, a, hl⟩, ⟨k', a', hl'⟩⟩ hnm
    · rfl

/-- The merge step: aliasing the argument pairs `arg t ci`, `arg t cj` for `t ∈ ts` in
turn, given the specification of each recursive call on every well-scoped map reached. -/
theorem aliasArgs_spec {f : Nat} {D₀ : DecisionMap} {ci cj : ID} {ts : List Nat}
    (hrec : ∀ Dc : DecisionMap, Dc.WellScoped → AliasOnly Dc D₀ → ∀ t, t ∈ ts →
      AliasSpec f Dc (.arg t ci) (.arg t cj)) :
    ∀ (us : List Nat), (∀ t ∈ us, t ∈ ts) → ∀ Dc : DecisionMap, Dc.WellScoped →
      AliasOnly Dc D₀ →
      (∀ D', aliasArgs (addAliasF f) ci cj us Dc = some D' → D'.WellScoped ∧
        ∀ σ, Coherent σ → ((σ ⊨ D') ↔ (σ ⊨ Dc) ∧ ∀ t ∈ us, σ (.arg t ci) = σ (.arg t cj))) ∧
      (∀ σ, Coherent σ → (σ ⊨ Dc) → (∀ t ∈ us, σ (.arg t ci) = σ (.arg t cj)) →
        ∃ D', aliasArgs (addAliasF f) ci cj us Dc = some D')
  | [], _, Dc, hDc, _ => by
    refine ⟨fun D' h => ?_, fun _ _ _ _ => ⟨Dc, rfl⟩⟩
    simp only [aliasArgs, Option.some.injEq] at h; subst h
    exact ⟨hDc, fun σ _ => ⟨fun h => ⟨h, by simp⟩, fun h => h.1⟩⟩
  | t :: us, hus, Dc, hDc, hao => by
    have hstep := hrec Dc hDc hao t (hus t List.mem_cons_self)
    refine ⟨fun D' h => ?_, fun σ hc hs heq => ?_⟩
    · simp only [aliasArgs] at h
      split at h
      · rename_i D₁ h₁
        have hD₁ := hstep.ws D₁ h₁
        have hao₁ := hao.trans (addAliasF_aliasOnly f Dc _ _ D₁ h₁)
        obtain ⟨hws, hsat⟩ := (aliasArgs_spec hrec us (fun x hx => hus x
          (List.mem_cons_of_mem _ hx)) D₁ hD₁ hao₁).1 D' h
        refine ⟨hws, fun σ hc => ?_⟩
        rw [hsat σ hc, hstep.sat D₁ h₁ σ hc]
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · cases h
    · obtain ⟨D₁, h₁⟩ := hstep.complete σ hc hs (heq t List.mem_cons_self)
      have hs₁ := (hstep.sat D₁ h₁ σ hc).mpr ⟨hs, heq t List.mem_cons_self⟩
      have hao₁ := hao.trans (addAliasF_aliasOnly f Dc _ _ D₁ h₁)
      obtain ⟨D', h'⟩ := (aliasArgs_spec hrec us (fun x hx => hus x
          (List.mem_cons_of_mem _ hx)) D₁ (hstep.ws D₁ h₁) hao₁).2 σ hc hs₁
        (fun x hx => heq x (List.mem_cons_of_mem _ hx))
      exact ⟨D', by simp only [aliasArgs, ID.child, h₁, h']⟩

/-- **M1, generalised over the fuel and the ancestors of the recursion.** -/
theorem aliasSpec : ∀ (f : Nat) (D : DecisionMap) (A : List ID) (i j : ID), D.WellScoped →
    D.Reach [] i → D.Reach [] j → A.Nodup → (∀ x ∈ A, x ∈ D.ctorKeys) →
    (∀ r, IsRank D r → ∀ x ∈ A, r (D.canon i) < r x) →
    D.ctorKeys.length + 1 ≤ f + A.length → AliasSpec f D i j
  | 0, D, A, _, _, _, _, _, hnd, hA, _, hf => by
    have := nodup_length_le D.ctorKeys hnd hA
    -- `exfalso` first: `omega` on a goal that is not arithmetic argues by contradiction
    -- classically (`Classical.byContradiction`).
    exfalso
    omega
  | f + 1, D, A, i, j, hD, hi, hj, hnd, hA, hrk, hf => by
    by_cases hm : MergeCase D i j
    rotate_left
    · have hs := step_alias hD hi hj hm
      have e : D.addAliasF (f + 1) i j = D.addBind (i, .alias j) :=
        addAliasF_nonmerge hm f D.length
      refine ⟨fun D' h => hs.ws D' (e ▸ h), fun D' h σ hc => ?_, fun σ hc hs' hij => ?_⟩
      · rw [hs.sat D' (e ▸ h) σ hc]; simp [Decision.holds]
      · rw [e]; exact hs.complete σ hc hs' (by simp [Decision.holds, hij])
    obtain ⟨hcc, ⟨k, a, hl⟩, ⟨k', a', hl'⟩⟩ := hm
    have hci : D.ScopedIn (D.canon i) := hD.keys _ (lookup_mem hl)
    have hcj : D.ScopedIn (D.canon j) := hD.keys _ (lookup_mem hl')
    -- the two canonical terms, under any model of the map
    have hterm : ∀ σ, Coherent σ → (σ ⊨ D) → (σ i = σ j ↔ k = k' ∧ a = a' ∧
        ∀ t, t < a → σ (.arg t (D.canon i)) = σ (.arg t (D.canon j))) := by
      intro σ hc hs
      have h1 := holds_ctor (hs _ (lookup_mem hl))
      have h2 := holds_ctor (hs _ (lookup_mem hl'))
      simp only at h1 h2
      rw [← Reach.canon_eq hD hc hs hi, ← Reach.canon_eq hD hc hs hj]
      constructor
      · intro he
        refine ⟨h1.1.symm.trans (he ▸ h2.1), h1.2.symm.trans (he ▸ h2.2), fun t ht => ?_⟩
        rw [← hc _ t (by omega), ← hc _ t (by rw [← he]; omega)]
        simp only [he]
        rfl
      · rintro ⟨rfl, rfl, hargs⟩
        exact hc.eq_of_args (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
          (fun t ht => hargs t (by omega))
    have hred : D.addAliasF (f + 1) i j = if k = k' ∧ a = a' then
        aliasArgs (addAliasF f) (D.canon i) (D.canon j) (List.range a) D else none := by
      rw [addAliasF_succ, ite_eq_right hcc, hl, hl']
    by_cases hka : k = k' ∧ a = a'
    rotate_left
    · rw [ite_eq_right hka] at hred
      refine ⟨fun D' h => (by rw [hred] at h; cases h), fun D' h => (by rw [hred] at h; cases h),
        fun σ hc hs hij => ?_⟩
      obtain ⟨h1, h2, _⟩ := (hterm σ hc hs).mp hij
      exact absurd ⟨h1, h2⟩ hka
    rw [ite_eq_left hka] at hred
    obtain ⟨rfl, rfl⟩ := hka
    -- the recursive calls satisfy the specification on every map the loop reaches
    have hrec : ∀ Dc : DecisionMap, Dc.WellScoped → AliasOnly Dc D → ∀ t, t ∈ List.range a →
        AliasSpec f Dc (.arg t (D.canon i)) (.arg t (D.canon j)) := by
      intro Dc hDc hao t ht
      have ht : t < a := List.mem_range.mp ht
      have hsub : ∀ e ∈ D, e ∈ Dc := fun e he => by
        obtain ⟨E, rfl, _⟩ := hao; exact List.mem_append_right _ he
      have hsi : Dc.ScopedIn (.arg t (D.canon i)) :=
        ⟨ScopedIn.mono hsub hci, k, a, hsub _ (lookup_mem hl), ht⟩
      have hsj : Dc.ScopedIn (.arg t (D.canon j)) :=
        ⟨ScopedIn.mono hsub hcj, k, a, hsub _ (lookup_mem hl'), ht⟩
      have hkeys := ctorKeys_aliasOnly hao
      have hnotin : D.canon i ∉ A := by
        intro hin
        obtain ⟨r, hr⟩ := hD.acyclic
        exact Nat.lt_irrefl _ (hrk r hr _ hin)
      refine aliasSpec f Dc (D.canon i :: A) _ _ hDc (ScopedIn.reach hDc hsi)
        (ScopedIn.reach hDc hsj) (List.nodup_cons.mpr ⟨hnotin, hnd⟩) ?_ ?_ ?_
      · intro x hx
        rw [hkeys]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact mem_ctorKeys (lookup_mem hl)
        · exact hA x hx
      · intro r hr x hx
        have h1 := canon_le_rank hDc hr hsi
        have h2 := hr.2 _ _ _ (hsub _ (lookup_mem hl)) t ht
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hrk r (IsRank.mono hao.extends hr) x hx
          omega
      · rw [hkeys]; simp only [List.length_cons]; omega
    have hloop := aliasArgs_spec hrec (List.range a) (fun _ h => h) D hD (.refl D)
    refine ⟨fun D' h => (hloop.1 D' (hred ▸ h)).1, fun D' h σ hc => ?_,
      fun σ hc hs hij => ?_⟩
    · rw [(hloop.1 D' (hred ▸ h)).2 σ hc]
      constructor
      · rintro ⟨hs, hargs⟩
        exact ⟨hs, (hterm σ hc hs).mpr ⟨rfl, rfl, fun t ht => hargs t (List.mem_range.mpr ht)⟩⟩
      · rintro ⟨hs, hij⟩
        obtain ⟨_, _, hargs⟩ := (hterm σ hc hs).mp hij
        exact ⟨hs, fun t ht => hargs t (List.mem_range.mp ht)⟩
    · obtain ⟨_, _, hargs⟩ := (hterm σ hc hs).mp hij
      rw [hred]
      exact hloop.2 σ hc hs (fun t ht => hargs t (List.mem_range.mp ht))

/-- **M1.** The merge case of aliasing satisfies its specification on well-scoped maps:
`MergeSpec` is a theorem, no longer a hypothesis. -/
theorem mergeSpec : MergeSpec := by
  intro D i j hD hi hj _
  have h := aliasSpec (D.length + 1) D [] i j hD hi hj List.nodup_nil (by simp)
    (by simp) (by have := ctorKeys_length_le D; simp; omega)
  have e : D.addBind (i, .alias j) = D.addAliasF (D.length + 1) i j := rfl
  refine ⟨fun D' h' => h.ws D' (e ▸ h'), fun D' h' σ hc => ?_, fun σ hc hs hh => ?_⟩
  · rw [h.sat D' (e ▸ h') σ hc]; simp [Decision.holds]
  · rw [e]; exact h.complete σ hc hs (by simpa [Decision.holds] using hh)

end Merge

/-- **W1, U1, U2 per binding**, given the merge case. -/
theorem step_spec (hD : D.WellScoped) {b : ID × Decision}
    (hb : D.BindOK b) : StepSpec D b := by
  obtain ⟨i, d⟩ := b
  obtain ⟨hi, hj⟩ := hb
  cases d with
  | ctor k a => exact step_ctor hD hi
  | alias j =>
    by_cases hm : MergeCase D i j
    · exact mergeSpec D i j hD hi (hj j rfl) hm
    · exact step_alias hD hi (hj j rfl) hm

/-! ## U1, U2 and W1 for binding lists -/

/-- A binding list is well-scoped for `D` (G9), read along the maps it builds: each
binding is well-scoped for the map that the earlier ones built. -/
def BindsWS' : DecisionMap → Binds → Prop
  | _, [] => True
  | D, b :: bs => D.BindOK b ∧ ∀ D', D.addBind b = some D' → BindsWS' D' bs

/-- **W1, U1, U2 for a list of bindings**, given the merge case. -/
theorem addBinds_spec :
    ∀ (bs : Binds) (D : DecisionMap), D.WellScoped → BindsWS' D bs →
      (∀ D', D.addBinds bs = some D' → D'.WellScoped ∧
        ∀ σ, Coherent σ → ((σ ⊨ D') ↔ (σ ⊨ D) ∧ (σ ⊨ bs))) ∧
      (∀ σ, Coherent σ → (σ ⊨ D) → (σ ⊨ bs) → ∃ D', D.addBinds bs = some D')
  | [], D, hD, _ => by
    refine ⟨fun D' h => ?_, fun _ _ _ _ => ⟨D, rfl⟩⟩
    simp only [addBinds, Option.some.injEq] at h; subst h
    exact ⟨hD, fun σ _ => ⟨fun h => ⟨h, by simp [Sat]⟩, fun h => h.1⟩⟩
  | b :: bs, D, hD, ⟨hb, hbs⟩ => by
    have hstep := step_spec hD hb
    refine ⟨fun D' h => ?_, fun σ hc hs hbs' => ?_⟩
    · simp only [addBinds] at h
      split at h
      · rename_i D₁ h₁
        have hD₁ := hstep.ws D₁ h₁
        obtain ⟨hws, hsat⟩ := (addBinds_spec bs D₁ hD₁ (hbs D₁ h₁)).1 D' h
        refine ⟨hws, fun σ hc => ?_⟩
        rw [hsat σ hc, hstep.sat D₁ h₁ σ hc, sat_cons]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · cases h
    · rw [sat_cons] at hbs'
      obtain ⟨D₁, h₁⟩ := hstep.complete σ hc hs hbs'.1
      have hs₁ := (hstep.sat D₁ h₁ σ hc).mpr ⟨hs, hbs'.1⟩
      obtain ⟨D', h'⟩ := (addBinds_spec bs D₁ (hstep.ws D₁ h₁) (hbs D₁ h₁)).2 σ hc hs₁ hbs'.2
      exact ⟨D', by simp only [addBinds, h₁, h']⟩

/-- **U1.** For a well-scoped map and well-scoped bindings, adding the bindings succeeds
exactly when some coherent valuation satisfies the map and the bindings. -/
theorem addBinds_some_iff (hD : D.WellScoped) {bs : Binds}
    (hbs : BindsWS' D bs) :
    (∃ D', D.addBinds bs = some D') ↔ ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ (σ ⊨ bs) := by
  have h := addBinds_spec bs D hD hbs
  constructor
  · rintro ⟨D', hD'⟩
    obtain ⟨hws, hsat⟩ := h.1 D' hD'
    obtain ⟨σ, hc, hs⟩ := exists_model hws
    exact ⟨σ, hc, (hsat σ hc).mp hs⟩
  · rintro ⟨σ, hc, hs, hbs'⟩
    exact h.2 σ hc hs hbs'

/-- **U2.** After adding well-scoped bindings, the coherent valuations satisfying the result
are exactly those that satisfy the map and the bindings. -/
theorem addBinds_sat_iff (hD : D.WellScoped) {bs : Binds}
    (hbs : BindsWS' D bs) {D' : DecisionMap} (h : D.addBinds bs = some D') {σ : Valuation}
    (hc : Coherent σ) : (σ ⊨ D') ↔ (σ ⊨ D) ∧ (σ ⊨ bs) :=
  ((addBinds_spec bs D hD hbs).1 D' h).2 σ hc

/-- **W1.** Adding well-scoped bindings keeps a map well-scoped. -/
theorem addBinds_wellScoped (hD : D.WellScoped) {bs : Binds}
    (hbs : BindsWS' D bs) {D' : DecisionMap} (h : D.addBinds bs = some D') : D'.WellScoped :=
  ((addBinds_spec bs D hD hbs).1 D' h).1

/-! ## H1: testing a binding list one binding at a time (step 2d)

`bindingTest D bs` runs `bs` one binding at a time. Before each binding it checks `BindOK`
in the current map with `reachB`; if that fails the result is `illScoped` at the
binding's position, if adding the binding fails it is `inconsistent` there, and
otherwise the run goes on. This replaces step 2c's comparison of success patterns
(doc/REVIEW-2C-3X.md 2.4): the two failure causes are told apart. -/

/-- The outcome of `bindingTest` (doc/TASK-2d.md, H1). The position is counted from 0.
The brief names the field `at`, a Lean keyword, so it is `pos` here. -/
inductive BindingTestResult where
  | illScoped (pos : Nat)
  | inconsistent (pos : Nat)
  | success (D : DecisionMap)
  deriving Repr

/-- `BindOK`, decided with `reachB`. -/
def bindOKB (D : DecisionMap) : ID × Decision → Bool
  | (i, d) => D.reachB [] i && match d with
    | .alias j => D.reachB [] j
    | .ctor _ _ => true

/-- Run a binding list from position `n` (H1). -/
def bindingTestFrom (D : DecisionMap) (n : Nat) : Binds → BindingTestResult
  | [] => .success D
  | b :: bs =>
    if D.bindOKB b then
      match D.addBind b with
      | some D' => bindingTestFrom D' (n + 1) bs
      | none => .inconsistent n
    else .illScoped n

/-- Run a binding list one binding at a time (H1). -/
def bindingTest (D : DecisionMap) (bs : Binds) : BindingTestResult := D.bindingTestFrom 0 bs

theorem bindOKB_sound {D : DecisionMap} {b : ID × Decision} (h : D.bindOKB b = true) :
    D.BindOK b := by
  obtain ⟨i, d⟩ := b
  simp only [bindOKB, Bool.and_eq_true] at h
  refine ⟨reachB_sound D [] i h.1, fun j hj => ?_⟩
  subst hj
  exact reachB_sound D [] j h.2

/-- A successful test means the list is well-scoped along the maps it builds (G9) and
`addBinds` gives the same map. -/
theorem bindingTestFrom_success : ∀ (bs : Binds) (D D' : DecisionMap) (n : Nat),
    D.bindingTestFrom n bs = .success D' → BindsWS' D bs ∧ D.addBinds bs = some D'
  | [], D, D', n, h => by
    simp only [bindingTestFrom, BindingTestResult.success.injEq] at h
    subst h; exact ⟨trivial, rfl⟩
  | b :: bs, D, D', n, h => by
    simp only [bindingTestFrom] at h
    split at h
    · rename_i hok
      split at h
      · rename_i D₁ h₁
        obtain ⟨hws, hadd⟩ := bindingTestFrom_success bs D₁ D' (n + 1) h
        refine ⟨⟨bindOKB_sound hok, fun D₂ h₂ => ?_⟩, by simp only [addBinds, h₁, hadd]⟩
        rw [h₁] at h₂; cases h₂; exact hws
      · cases h
    · cases h

/-- An `inconsistent` result on a well-scoped map means no coherent valuation satisfies the
map and the bindings up to and including that position (U1). -/
theorem bindingTestFrom_inconsistent : ∀ (bs : Binds) (D : DecisionMap) (n m : Nat),
    D.WellScoped → D.bindingTestFrom n bs = .inconsistent m →
      ¬ ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ (σ ⊨ bs.take (m + 1 - n))
  | [], _, _, _, _, h => by simp [bindingTestFrom] at h
  | b :: bs, D, n, m, hD, h => by
    simp only [bindingTestFrom] at h
    split at h
    · rename_i hok
      have hstep := step_spec hD (bindOKB_sound hok)
      split at h
      · rename_i D₁ h₁
        have hle : n + 1 ≤ m := by
          revert h; generalize n + 1 = n'; intro h
          clear h₁ hstep hok
          induction bs generalizing D₁ n' with
          | nil => simp [bindingTestFrom] at h
          | cons b' bs ih =>
            simp only [bindingTestFrom] at h
            split at h
            · split at h
              · have := ih _ _ h; omega
              · cases h; omega
            · cases h
        rintro ⟨σ, hc, hs, hbs⟩
        have e : m + 1 - n = (m + 1 - (n + 1)) + 1 := by omega
        rw [e, List.take_succ_cons, sat_cons] at hbs
        have hs₁ := (hstep.sat D₁ h₁ σ hc).mpr ⟨hs, hbs.1⟩
        exact bindingTestFrom_inconsistent bs D₁ (n + 1) m (hstep.ws D₁ h₁) h
          ⟨σ, hc, hs₁, hbs.2⟩
      · rename_i h₁
        simp only [BindingTestResult.inconsistent.injEq] at h
        subst h
        rintro ⟨σ, hc, hs, hbs⟩
        rw [show n + 1 - n = 0 + 1 by omega, List.take_succ_cons, sat_cons] at hbs
        obtain ⟨D₁, hD₁⟩ := hstep.complete σ hc hs hbs.1
        rw [h₁] at hD₁; cases hD₁
    · cases h

end Spec

end DecisionMap

end KicsLean
