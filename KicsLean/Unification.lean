import KicsLean.Invariants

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

All are proved for `ctor` bindings and for aliasing when at least one side is
undecided. The merge of two decided variables (C2) is the hypothesis `MergeSpec`, as the
brief allows. W2 for the occurs check is `occursF_stable`; for `resolve` it is in
`Completeness.lean`.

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
      simp only [Decision.holds, decide_eq_true_eq, model]
      exact build_canon (canon_alias hD he)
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
    rw [occursF_succ, hfix, if_neg hne, hl]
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
    · rw [if_neg hcj] at h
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

open Classical in
/-- Aliasing an undecided in-scope `x` to an in-scope `y` whose term does not contain `x`
keeps the map well-scoped. -/
theorem wellScoped_add_alias (hD : D.WellScoped) {x y : ID} (hx : D.ScopedIn x)
    (hxl : D.lookup x = none) (hy : D.ScopedIn y) (hno : D.occurs x y = false) :
    DecisionMap.WellScoped ((x, Decision.alias y) :: D) := by
  have hsub : ∀ e ∈ D, e ∈ (x, Decision.alias y) :: D := fun e he => List.mem_cons_of_mem _ he
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  have hnd : ¬ Dep D x y := by
    intro hd
    have h1 := occursF_of_dep hD hr hx hxl hd (D.length + 1) (by have := hb y; omega)
    simp only [occurs] at hno
    rw [h1] at hno; cases hno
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
  · refine ⟨fun z => r z + (if Dep D x z then r y + 1 else 0), fun i j hm => ?_,
      fun i k a hm t ht => ?_⟩
    · rcases List.mem_cons.mp hm with he | hm
      · obtain ⟨rfl, he⟩ := Prod.mk.inj he
        cases he
        simp only [hnd, Dep.base, ↓reduceIte]
        omega
      · have := hr.1 _ _ hm
        by_cases hdj : Dep D x j
        · simp only [hdj, Dep.alias hm hdj, ↓reduceIte]; omega
        · simp only [hdj, ↓reduceIte]; split <;> omega
    · rcases List.mem_cons.mp hm with he | hm
      · cases he
      · have := hr.2 _ _ _ hm t ht
        by_cases hdj : Dep D x (.arg t i)
        · simp only [hdj, Dep.arg hm ht hdj, ↓reduceIte]; omega
        · simp only [hdj, ↓reduceIte]; split <;> omega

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
  · have hadd : D.addBind (i, .alias j) = some D := by rw [hdef, addAliasF_succ, if_pos hcc]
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
    · rw [hres, if_pos hocc] at hadd
      refine ⟨(fun D' h => by rw [hadd] at h; cases h), (fun D' h => by rw [hadd] at h; cases h),
        fun σ hc hs hh => ?_⟩
      simp only [Decision.holds, decide_eq_true_eq] at hh
      exact absurd ((hiff σ hc hs).mpr hh) (occurs_no_model hD hy hyl hxy hocc hc hs)
    · rw [hres, if_neg hocc] at hadd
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
      (by rw [hdef, addAliasF_succ, if_neg hcc, hl1]; cases D.lookup (D.canon j) <;> rfl)
  · rcases hl2 : D.lookup (D.canon j) with _ | ⟨k', a'⟩ | y
    · exact undecided hcj hl2 hci hni (Ne.symm hcc)
        (fun σ hc hs => by rw [eq_comm]; exact heqv σ hc hs) _ rfl
        (by rw [hdef, addAliasF_succ, if_neg hcc, hl1, hl2])
    · exact absurd ⟨hcc, ⟨k, a, hl1⟩, ⟨k', a', hl2⟩⟩ hnm
    · exact absurd hl2 (hnj y)
  · exact absurd hl1 (hni x)

/-- **W1, U1, U2 per binding**, given the merge case. -/
theorem step_spec (hM : MergeSpec) (hD : D.WellScoped) {b : ID × Decision}
    (hb : D.BindOK b) : StepSpec D b := by
  obtain ⟨i, d⟩ := b
  obtain ⟨hi, hj⟩ := hb
  cases d with
  | ctor k a => exact step_ctor hD hi
  | alias j =>
    by_cases hm : MergeCase D i j
    · exact hM D i j hD hi (hj j rfl) hm
    · exact step_alias hD hi (hj j rfl) hm

/-! ## U1, U2 and W1 for binding lists -/

/-- A binding list is well-scoped for `D` (G9), read along the maps it builds: each
binding is well-scoped for the map that the earlier ones built. -/
def BindsWS' : DecisionMap → Binds → Prop
  | _, [] => True
  | D, b :: bs => D.BindOK b ∧ ∀ D', D.addBind b = some D' → BindsWS' D' bs

/-- **W1, U1, U2 for a list of bindings**, given the merge case. -/
theorem addBinds_spec (hM : MergeSpec) :
    ∀ (bs : Binds) (D : DecisionMap), D.WellScoped → BindsWS' D bs →
      (∀ D', D.addBinds bs = some D' → D'.WellScoped ∧
        ∀ σ, Coherent σ → ((σ ⊨ D') ↔ (σ ⊨ D) ∧ (σ ⊨ bs))) ∧
      (∀ σ, Coherent σ → (σ ⊨ D) → (σ ⊨ bs) → ∃ D', D.addBinds bs = some D')
  | [], D, hD, _ => by
    refine ⟨fun D' h => ?_, fun _ _ _ _ => ⟨D, rfl⟩⟩
    simp only [addBinds, Option.some.injEq] at h; subst h
    exact ⟨hD, fun σ _ => ⟨fun h => ⟨h, by simp [Sat]⟩, fun h => h.1⟩⟩
  | b :: bs, D, hD, ⟨hb, hbs⟩ => by
    have hstep := step_spec hM hD hb
    refine ⟨fun D' h => ?_, fun σ hc hs hbs' => ?_⟩
    · simp only [addBinds] at h
      split at h
      · rename_i D₁ h₁
        have hD₁ := hstep.ws D₁ h₁
        obtain ⟨hws, hsat⟩ := (addBinds_spec hM bs D₁ hD₁ (hbs D₁ h₁)).1 D' h
        refine ⟨hws, fun σ hc => ?_⟩
        rw [hsat σ hc, hstep.sat D₁ h₁ σ hc, sat_cons]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · cases h
    · rw [sat_cons] at hbs'
      obtain ⟨D₁, h₁⟩ := hstep.complete σ hc hs hbs'.1
      have hs₁ := (hstep.sat D₁ h₁ σ hc).mpr ⟨hs, hbs'.1⟩
      obtain ⟨D', h'⟩ := (addBinds_spec hM bs D₁ (hstep.ws D₁ h₁) (hbs D₁ h₁)).2 σ hc hs₁ hbs'.2
      exact ⟨D', by simp only [addBinds, h₁, h']⟩

/-- **U1.** For a well-scoped map and well-scoped bindings, adding the bindings succeeds
exactly when some coherent valuation satisfies the map and the bindings. -/
theorem addBinds_some_iff (hM : MergeSpec) (hD : D.WellScoped) {bs : Binds}
    (hbs : BindsWS' D bs) :
    (∃ D', D.addBinds bs = some D') ↔ ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ (σ ⊨ bs) := by
  have h := addBinds_spec hM bs D hD hbs
  constructor
  · rintro ⟨D', hD'⟩
    obtain ⟨hws, hsat⟩ := h.1 D' hD'
    obtain ⟨σ, hc, hs⟩ := exists_model hws
    exact ⟨σ, hc, (hsat σ hc).mp hs⟩
  · rintro ⟨σ, hc, hs, hbs'⟩
    exact h.2 σ hc hs hbs'

/-- **U2.** After adding well-scoped bindings, the coherent valuations satisfying the result
are exactly those that satisfy the map and the bindings. -/
theorem addBinds_sat_iff (hM : MergeSpec) (hD : D.WellScoped) {bs : Binds}
    (hbs : BindsWS' D bs) {D' : DecisionMap} (h : D.addBinds bs = some D') {σ : Valuation}
    (hc : Coherent σ) : (σ ⊨ D') ↔ (σ ⊨ D) ∧ (σ ⊨ bs) :=
  ((addBinds_spec hM bs D hD hbs).1 D' h).2 σ hc

/-- **W1.** Adding well-scoped bindings keeps a map well-scoped. -/
theorem addBinds_wellScoped (hM : MergeSpec) (hD : D.WellScoped) {bs : Binds}
    (hbs : BindsWS' D bs) {D' : DecisionMap} (h : D.addBinds bs = some D') : D'.WellScoped :=
  ((addBinds_spec hM bs D hD hbs).1 D' h).1

end Spec

end DecisionMap

end KicsLean
