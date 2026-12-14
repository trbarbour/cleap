import KicsLean.Meaning

/-!
# KicsLean.WellScoped: well-scoped decision maps (step 2c, G8)

`Reference.Built` (step 2b) admitted maps that no lifted program builds: an entry below an
undecided variable, an entry below an aliased variable, a variable aliased to its own
argument hole (doc/TASK-2c.md, "Why the step 2b statements must change"). `WellScoped`
excludes them:

* each ID has at most one entry (`addBind` only adds entries at undecided IDs);
* an entry, or an alias target, at an argument hole `arg t p` needs an entry
  `(p, ctor k a)` with `t < a`, and so on up to the root (`ScopedIn`). Hence there is no
  entry at or below an aliased ID other than the alias itself (`no_entry_below_alias`);
* no cycles: some rank decreases along every alias and every argument edge.

`wellScoped` decides it, with the rank given by the height of each ID's term
(`heightF`); `wellScoped_sound` proves the checker sound.
-/

namespace KicsLean

namespace DecisionMap

/-- `i` is in the map's scope (G8): a root ID, or an argument hole `arg t p` of an ID in
scope that the map decides directly with a constructor of arity above `t`. -/
def ScopedIn (D : DecisionMap) : ID → Prop
  | .prog _ => True
  | .arg t p => ScopedIn D p ∧ ∃ k a, (p, .ctor k a) ∈ D ∧ t < a

/-- Well-scoped maps (G8). -/
structure WellScoped (D : DecisionMap) : Prop where
  /-- At most one entry per ID. -/
  nodup : (D.map Prod.fst).Nodup
  /-- Every entry is in scope. -/
  keys : ∀ e ∈ D, D.ScopedIn e.1
  /-- Every alias target is in scope. -/
  targets : ∀ i j, (i, Decision.alias j) ∈ D → D.ScopedIn j
  /-- No cycles: a rank decreases along aliases and argument edges. -/
  acyclic : ∃ rank : ID → Nat,
    (∀ i j, (i, Decision.alias j) ∈ D → rank j < rank i) ∧
    (∀ i k a, (i, Decision.ctor k a) ∈ D → ∀ t, t < a → rank (.arg t i) < rank i)

/-! ## The checker -/

/-- `ScopedIn`, as a function. -/
def scopedInB (D : DecisionMap) : ID → Bool
  | .prog _ => true
  | .arg t p => scopedInB D p && D.any fun e => e.1 == p && match e.2 with
    | .ctor _ a => decide (t < a)
    | .alias _ => false

/-- `max (f 0) … (f (a - 1))`, or 0. -/
def maxBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => max (maxBelow f a) (f a)

/-- Whether `p` holds for every `t < a`. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | a + 1 => allBelow p a && p a

/-- The height of the term of `i` (alias steps and argument steps), with fuel. On an
acyclic map with enough fuel it is a rank as `WellScoped` needs; the checker verifies
that rather than assuming it. -/
def heightF (D : DecisionMap) : Nat → ID → Nat
  | 0, _ => 0
  | f + 1, i => match D.lookup i with
    | some (.alias j) => heightF D f j + 1
    | some (.ctor _ a) => maxBelow (fun t => heightF D f (.arg t i)) a + 1
    | none => 0

/-- The rank the checker uses. -/
def rank (D : DecisionMap) : ID → Nat := heightF D (D.length + 1)

/-- The checks on one entry. -/
def entryOk (D : DecisionMap) (e : ID × Decision) : Bool :=
  D.scopedInB e.1 && match e.2 with
    | .alias j => D.scopedInB j && decide (D.rank j < D.rank e.1)
    | .ctor _ a => allBelow (fun t => decide (D.rank (.arg t e.1) < D.rank e.1)) a

/-- Decide `WellScoped` (G8): proved sound by `wellScoped_sound`. -/
def wellScoped (D : DecisionMap) : Bool :=
  decide (D.map Prod.fst).Nodup && D.all (entryOk D)

theorem scopedInB_sound (D : DecisionMap) : ∀ i, D.scopedInB i = true → D.ScopedIn i
  | .prog _, _ => trivial
  | .arg t p, h => by
    simp only [scopedInB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨hp, ⟨q, d⟩, hm, rfl, hd⟩ := h
    refine ⟨scopedInB_sound D q hp, ?_⟩
    cases d with
    | ctor k a => exact ⟨k, a, hm, by simpa using hd⟩
    | alias _ => cases hd

theorem allBelow_sound {p : Nat → Bool} : ∀ {a}, allBelow p a = true → ∀ t, t < a → p t = true
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | a + 1, h, t, ht => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact allBelow_sound h.1 t ht
    · exact h.2

/-- **The checker is sound (G8).** -/
theorem wellScoped_sound {D : DecisionMap} (h : D.wellScoped = true) : D.WellScoped := by
  simp only [wellScoped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hnd, he⟩ := h
  refine ⟨hnd, fun e hm => ?_, fun i j hm => ?_, ⟨D.rank, fun i j hm => ?_, fun i k a hm => ?_⟩⟩
  · have := he e hm
    simp only [entryOk, Bool.and_eq_true] at this
    exact scopedInB_sound D _ this.1
  · have := he _ hm
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact scopedInB_sound D _ this.2.1
  · have := he _ hm
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2.2
  · have := he _ hm
    simp only [entryOk, Bool.and_eq_true] at this
    intro t ht
    simpa using allBelow_sound this.2 t ht

/-! ## Basic facts -/

theorem lookup_mem : ∀ {D : DecisionMap} {i : ID} {d : Decision},
    D.lookup i = some d → (i, d) ∈ D
  | [], _, _, h => by simp [lookup] at h
  | (j, e) :: D, i, d, h => by
    simp only [lookup, List.lookup] at h
    split at h
    · rename_i hb
      cases h
      have : i = j := by simpa using hb
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_none : ∀ {D : DecisionMap} {i : ID} {d : Decision},
    D.lookup i = none → (i, d) ∉ D
  | [], _, _, _ => by simp
  | (j, e) :: D, i, d, h => by
    simp only [lookup, List.lookup] at h
    split at h
    · cases h
    · rename_i hb
      have hij : i ≠ j := by simpa using hb
      intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact hij (Prod.mk.inj hm).1
      · exact lookup_none h hm

/-- With one entry per ID, membership is lookup. -/
theorem lookup_of_mem : ∀ {D : DecisionMap}, (D.map Prod.fst).Nodup →
    ∀ {i : ID} {d : Decision}, (i, d) ∈ D → D.lookup i = some d
  | [], _, _, _, h => by simp at h
  | (j, e) :: D, hnd, i, d, hm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [lookup, List.lookup]
    rcases List.mem_cons.mp hm with h0 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      simp
    · have hij : i ≠ j := fun e => hnd.1 ⟨(i, d), h1, by rw [e]⟩
      have : (i == j) = false := by simpa using hij
      rw [this]
      exact lookup_of_mem hnd.2 h1

theorem WellScoped.lookup_iff {D : DecisionMap} (hD : D.WellScoped) {i : ID} {d : Decision} :
    D.lookup i = some d ↔ (i, d) ∈ D :=
  ⟨lookup_mem, lookup_of_mem hD.nodup⟩

/-- There is no entry at or below an aliased ID other than the alias itself (G8). -/
theorem WellScoped.no_entry_below_alias {D : DecisionMap} (hD : D.WellScoped) {p j : ID}
    (ha : (p, Decision.alias j) ∈ D) {t : Nat} {d : Decision} : (.arg t p, d) ∉ D := by
  intro hm
  obtain ⟨_, k, a, hc, _⟩ := hD.keys _ hm
  have h1 := lookup_of_mem hD.nodup ha
  rw [lookup_of_mem hD.nodup hc] at h1
  cases h1

/-- In-scope IDs are defined under any valuation that satisfies the map. -/
theorem ScopedIn.defined {D : DecisionMap} {σ : Valuation} (hs : σ ⊨ D) :
    ∀ {i : ID}, D.ScopedIn i → Defined σ i
  | .prog _, _ => trivial
  | .arg t p, ⟨hp, k, a, hm, ht⟩ => by
    refine ⟨ScopedIn.defined hs hp, ?_⟩
    have := hs _ hm
    simp only [Decision.holds] at this
    obtain ⟨as, he, hl⟩ := GTerm.ctorIs_iff.mp this
    rw [he]; simpa [hl] using ht

end DecisionMap

end KicsLean
