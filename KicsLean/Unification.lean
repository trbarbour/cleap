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

/-- **U3.** Every well-scoped map is satisfied by some coherent valuation. -/
theorem exists_model (hD : D.WellScoped) : ∃ σ, Coherent σ ∧ (σ ⊨ D) := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  refine ⟨D.model, ?_, ?_⟩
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

end DecisionMap

end KicsLean
