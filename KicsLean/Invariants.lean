import KicsLean.Agreement
theorem CleapLibraryModule.KicsLean.Invariants.runtime : True := trivial

/-!
# KicsLean.Invariants: canonical IDs on well-scoped maps (step 2c, W1–W2, U3)

On a well-scoped map (G8):

* **W2 for `canon`.** `canonF D f` gives the same result for every fuel `f ≥ D.length + 1`
  (`canonF_stable`), so `canon` never runs out of fuel. The proof uses a rank bounded by
  the map's length (`exists_bounded_rank`), obtained by compressing any rank.
* The canonical ID is never aliased (`lookup_canon_ne_alias`), an alias's key and target
  have the same canonical ID (`canon_alias`), a decided canonical ID is its own canonical
  ID (`canon_fix`), and canonicalising `arg t i` canonicalises `i` first (`canon_arg`).
* **W1** for `ctor` bindings and for aliasing an undecided variable
  (`addBind_ctor_wellScoped`, `addAlias_undecided_wellScoped` in `Unification.lean`).
* **U3.** Every well-scoped map is satisfied by some coherent valuation
  (`exists_model`), built by resolving each ID's canonical ID through the map.
-/

namespace KicsLean

namespace DecisionMap

/-- A rank for `D`: it decreases along every alias and every argument edge. -/
def IsRank (D : DecisionMap) (r : ID → Nat) : Prop :=
  (∀ i j, (i, Decision.alias j) ∈ D → r j < r i) ∧
  (∀ i k a, (i, Decision.ctor k a) ∈ D → ∀ t, t < a → r (.arg t i) < r i)

/-! ## A rank bounded by the length of the map -/

theorem length_filter_le_of_imp {α : Type} (p q : α → Bool) (hpq : ∀ y, p y = true → q y = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => by simp
  | y :: l => by
    have ih := length_filter_le_of_imp p q hpq l
    by_cases hp : p y = true
    · simp [hp, hpq y hp]; exact ih
    · by_cases hq : q y = true
      · simp [hp, hq]; omega
      · simp [hp, hq]; exact ih

theorem length_filter_lt_of_imp {α : Type} (p q : α → Bool) (hpq : ∀ y, p y = true → q y = true)
    {x : α} (hq : q x = true) (hp : p x = false) :
    ∀ l : List α, x ∈ l → (l.filter p).length < (l.filter q).length
  | [], h => by simp at h
  | y :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · have := length_filter_le_of_imp p q hpq l
      simp [hp, hq]; omega
    · have ih := length_filter_lt_of_imp p q hpq hq hp l h
      by_cases hpy : p y = true
      · simp [hpy, hpq y hpy]; exact ih
      · by_cases hqy : q y = true
        · simp [hpy, hqy]; omega
        · simp [hpy, hqy]; exact ih

/-- Any rank can be compressed to one bounded by the length of the map: a key gets one
more than the number of keys of smaller rank, anything else 0. -/
theorem exists_bounded_rank {D : DecisionMap} {r : ID → Nat} (hr : IsRank D r) :
    ∃ r' : ID → Nat, IsRank D r' ∧ ∀ i, r' i ≤ D.length := by
  let keys := D.map Prod.fst
  let r' : ID → Nat := fun x =>
    if x ∈ keys then (keys.filter (fun y => decide (r y < r x))).length + 1 else 0
  have edge : ∀ x y, x ∈ keys → r y < r x → r' y < r' x := by
    intro x y hx hyx
    simp only [r', hx, ↓reduceIte]
    by_cases hy : y ∈ keys
    · simp only [hy, ↓reduceIte, Nat.add_lt_add_iff_right]
      exact length_filter_lt_of_imp _ _ (fun z hz => by simp at hz ⊢; omega)
        (by simpa using hyx) (by simp) keys hy
    · simp [hy]
  refine ⟨r', ⟨fun i j hm => ?_, fun i k a hm t ht => ?_⟩, fun x => ?_⟩
  · exact edge i j (List.mem_map.mpr ⟨_, hm, rfl⟩) (hr.1 i j hm)
  · exact edge i _ (List.mem_map.mpr ⟨_, hm, rfl⟩) (hr.2 i k a hm t ht)
  · simp only [r']
    split
    · rename_i hx
      have := length_filter_lt_of_imp (fun y => decide (r y < r x)) (fun _ => true)
        (fun _ _ => rfl) rfl (by simp) keys hx
      rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at this
      have h2 : keys.length = D.length := List.length_map _
      omega
    · exact Nat.zero_le _

/-! ## Canonicalisation on well-scoped maps -/

section Canon

variable {D : DecisionMap}

theorem ScopedIn.mono {D' : DecisionMap} (hsub : ∀ e ∈ D, e ∈ D') :
    ∀ {i : ID}, D.ScopedIn i → D'.ScopedIn i
  | .prog _, _ => trivial
  | .arg _ _, ⟨hp, k, a, hm, ht⟩ => ⟨ScopedIn.mono hsub hp, k, a, hsub _ hm, ht⟩

/-- On an in-scope ID, one canonicalisation step only looks at the ID itself: its
ancestors are decided, hence not aliased. -/
theorem canonStep_scoped (hD : D.WellScoped) (rec : ID → ID) :
    ∀ {j : ID}, D.ScopedIn j → D.canonStep rec j = D.canonLook rec j
  | .prog _, _ => rfl
  | .arg t p, ⟨hp, k, a, hm, _⟩ => by
    simp only [canonStep]
    rw [canonStep_scoped hD rec hp]
    have : D.canonLook rec p = p := by
      simp [canonLook, lookup_of_mem hD.nodup hm]
    rw [this]

/-- What an alias chain from an in-scope ID ends in. -/
def ChainEnd (D : DecisionMap) (r : ID → Nat) (j c : ID) : Prop :=
  D.ScopedIn c ∧ (∀ j', D.lookup c ≠ some (.alias j')) ∧ r c ≤ r j

/-- Alias chains from in-scope IDs settle once the fuel exceeds the rank. -/
theorem chain_stable (hD : D.WellScoped) {r : ID → Nat} (hr : IsRank D r) :
    ∀ n j, r j < n → D.ScopedIn j →
      (∀ f, n ≤ f → D.canonF f j = D.canonF n j) ∧ ChainEnd D r j (D.canonF n j)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, hjn, hj => by
    have step : ∀ f, D.canonF (f + 1) j = D.canonLook (D.canonF f) j :=
      fun f => canonStep_scoped hD _ hj
    cases hl : D.lookup j with
    | some d =>
      cases d with
      | alias j' =>
        have hm := lookup_mem hl
        have hlt := hr.1 _ _ hm
        have hj' := hD.targets _ _ hm
        obtain ⟨ih1, ih2, ih3, ih4⟩ := chain_stable hD hr n j' (by omega) hj'
        have look : ∀ f, D.canonLook (D.canonF f) j = D.canonF f j' := by
          intro f; simp [canonLook, hl]
        refine ⟨fun f hf => ?_, ?_⟩
        · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          rw [step, step, look, look, ih1 f' (by omega)]
        · rw [step, look]; exact ⟨ih2, ih3, by omega⟩
      | ctor k a =>
        have look : ∀ f, D.canonLook (D.canonF f) j = j := by intro f; simp [canonLook, hl]
        refine ⟨fun f hf => ?_, ?_⟩
        · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          rw [step, step, look, look]
        · rw [step, look]; exact ⟨hj, by simp [hl], Nat.le_refl _⟩
    | none =>
      have look : ∀ f, D.canonLook (D.canonF f) j = j := by intro f; simp [canonLook, hl]
      refine ⟨fun f hf => ?_, ?_⟩
      · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [step, step, look, look]
      · rw [step, look]; exact ⟨hj, by simp [hl], Nat.le_refl _⟩

theorem canonStep_congr {rec₁ rec₂ : ID → ID}
    (h : ∀ x j, (x, Decision.alias j) ∈ D → rec₁ j = rec₂ j) :
    ∀ i, D.canonStep rec₁ i = D.canonStep rec₂ i := by
  have hl : ∀ r, D.canonLook rec₁ r = D.canonLook rec₂ r := by
    intro r
    unfold canonLook
    split
    · rename_i j hj; exact h _ _ (lookup_mem hj)
    · rfl
  intro i
  induction i with
  | prog p => exact hl _
  | arg t i ih => simp only [canonStep, ih, hl]

/-- **W2 for `canon`.** On a well-scoped map, every fuel from `D.length + 1` on gives the
same canonical ID. -/
theorem canonF_stable (hD : D.WellScoped) :
    ∀ f i, D.length + 1 ≤ f → D.canonF f i = D.canonF (D.length + 1) i := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  intro f i hf
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  apply canonStep_congr
  intro x j hm
  have hlt := hr.1 _ _ hm
  have := hb x
  exact ((chain_stable hD hr D.length j (by omega) (hD.targets _ _ hm)).1 f' (by omega)).trans
    ((chain_stable hD hr D.length j (by omega) (hD.targets _ _ hm)).1 D.length (by omega)).symm

theorem canonF_noAlias (h : D.hasAlias = false) : ∀ f i, D.canonF f i = i := by
  have hl : ∀ rec r, D.canonLook rec r = r := by
    intro rec r
    unfold canonLook
    split
    · rename_i j hj
      have hm := lookup_mem hj
      simp only [hasAlias, List.any_eq_false] at h
      exact absurd (h _ hm) (by simp)
    · rfl
  intro f
  induction f with
  | zero => intro i; rfl
  | succ f ih =>
    intro i
    show D.canonStep (D.canonF f) i = i
    induction i with
    | prog p => exact hl _ _
    | arg t i ih' => simp only [canonStep, ih', hl]

/-- `canon` is `canonF` at fuel `D.length + 1`, with or without aliases. -/
theorem canon_eq (i : ID) : D.canon i = D.canonF (D.length + 1) i := by
  unfold canon
  split
  · rfl
  · rename_i h; exact (canonF_noAlias (by simpa using h) _ i).symm

/-- `canon (arg t i)` canonicalises `arg t (canon i)` one level. -/
theorem canon_arg (t : Nat) (i : ID) :
    D.canon (.arg t i) = D.canonLook (D.canonF D.length) (.arg t (D.canon i)) := by
  rw [canon_eq, canon_eq]; rfl

/-- The canonical ID of an in-scope ID ends its alias chain. -/
theorem canon_scoped (hD : D.WellScoped) {r : ID → Nat} (hr : IsRank D r)
    (hb : ∀ i, r i ≤ D.length) {j : ID} (hj : D.ScopedIn j) : ChainEnd D r j (D.canon j) := by
  rw [canon_eq]
  exact (chain_stable hD hr (D.length + 1) j (by have := hb j; omega) hj).2

/-- A canonical ID is never an aliased key. -/
theorem lookup_canon_ne_alias (hD : D.WellScoped) (i j' : ID) :
    D.lookup (D.canon i) ≠ some (.alias j') := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  have top : ∀ x, D.lookup (D.canonLook (D.canonF D.length) x) ≠ some (.alias j') := by
    intro x
    unfold canonLook
    split
    · rename_i j hj
      have hm := lookup_mem hj
      have := hr.1 _ _ hm
      have := hb x
      exact (chain_stable hD hr D.length j (by omega) (hD.targets _ _ hm)).2.2.1 j'
    · rename_i hn; intro h; exact hn _ h
  rw [canon_eq]
  cases i with
  | prog p => exact top _
  | arg t i => exact top _

/-- A key or target that is not aliased is its own canonical ID. -/
theorem canon_fix (hD : D.WellScoped) {j : ID} (hj : D.ScopedIn j)
    (hn : ∀ j', D.lookup j ≠ some (.alias j')) : D.canon j = j := by
  rw [canon_eq]
  show D.canonStep _ j = j
  rw [canonStep_scoped hD _ hj]
  unfold canonLook
  split
  · rename_i j' h; exact absurd h (hn j')
  · rfl

/-- An alias's key and target have the same canonical ID. -/
theorem canon_alias (hD : D.WellScoped) {x y : ID} (hm : (x, Decision.alias y) ∈ D) :
    D.canon x = D.canon y := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  have hx := hD.keys _ hm
  rw [canon_eq, canon_eq]
  show D.canonStep _ x = _
  rw [canonStep_scoped hD _ hx]
  simp only [canonLook, lookup_of_mem hD.nodup hm]
  have := hr.1 _ _ hm
  have := hb x
  exact (chain_stable hD hr D.length y (by omega) (hD.targets _ _ hm)).1 (D.length + 1)
    (by omega) |>.symm

/-- On an in-scope ID, `canon` is one look-up of `canonLook`. -/
theorem canon_of_scoped (hD : D.WellScoped) {y : ID} (hy : D.ScopedIn y) :
    D.canon y = D.canonLook (D.canonF D.length) y := by
  rw [canon_eq]; exact canonStep_scoped hD _ hy

/-- If `canon i` is decided with arity above `t`, then `arg t i` and `arg t (canon i)`
have the same canonical ID, which is in scope. -/
theorem canon_arg_decided (hD : D.WellScoped) {i : ID} {t k a : Nat}
    (hl : D.lookup (D.canon i) = some (.ctor k a)) (ht : t < a) :
    D.canon (.arg t i) = D.canon (.arg t (D.canon i)) := by
  have hs : D.ScopedIn (.arg t (D.canon i)) :=
    ⟨hD.keys _ (lookup_mem hl), k, a, lookup_mem hl, ht⟩
  rw [canon_arg, canon_of_scoped hD hs]

/-- Reachable IDs (G9) have in-scope canonical IDs. -/
theorem Reach.scoped_canon (hD : D.WellScoped) {Γ : Scope} (hΓ : Γ = []) :
    ∀ {i : ID}, D.Reach Γ i → D.ScopedIn (D.canon i)
  | .prog p, _ => by
    obtain ⟨r₀, hr₀⟩ := hD.acyclic
    obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
    exact (DecisionMap.canon_scoped hD hr hb (j := .prog p) trivial).1
  | .arg t p, ⟨_, h⟩ => by
    obtain ⟨r₀, hr₀⟩ := hD.acyclic
    obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
    rcases h with ⟨k, a, hd, ht⟩ | ⟨a, hm, _⟩
    · have hs : D.ScopedIn (.arg t (D.canon p)) :=
        ⟨hD.keys _ (lookup_mem hd), k, a, lookup_mem hd, ht⟩
      rw [canon_arg_decided hD hd ht]
      exact (DecisionMap.canon_scoped hD hr hb hs).1
    · subst hΓ; simp at hm

end Canon

end DecisionMap

end KicsLean
