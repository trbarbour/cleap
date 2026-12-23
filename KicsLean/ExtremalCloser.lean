import KicsLean.IntervalRefine
theorem CleapLibraryModule.KicsLean.ExtremalCloser.runtime : True := trivial

/-!
# KicsLean.ExtremalCloser: the extremal closer, and refutation progress (step K4, parts K4.2, K4.3)

doc/TASK-K4.md L6, L7, A4, A5; doc/DESIGN.md D40.

* **The extremal closer** (L6, `extremalCloser`): **one** pass over the atoms with their indices.
  A table keeps, per column, the least unit upper bound seen so far and the greatest unit lower
  bound, each with its atom's index and multiplier (the first among equals). After each atom the
  columns it touched are checked; the first crossing found is proposed and the pass stops. The
  pairwise closer of step K3 (`intervalCloser`) tries every pair `(i, j)` instead.
* **A4** (`extremalCloser_eq_none_iff`, `extremalCloser_checkClose`): it proposes exactly when the
  store has crossing bounds, so exactly when the pairwise closer proposes; every proposal is
  accepted. Which pair is returned is free (L6): the two may name different pairs.
* **Equal runs** (`solveW_extremal_eq_interval`): since both close on the same stores and the
  driver only records `closed`, the two closers give **equal** `solveW` results at every radius,
  depth, budget and store. A2 and A3 carry over (`solveW_extremal_refines`).
* **A5, refutation progress relative to a class** (L7, `RefProgress`): for every store of the class,
  from some budget on (a threshold that may depend on the store), every leaf is closed. For the
  crossing class (`Crossing`, closed under adding atoms) the threshold is `1`, at every radius,
  for both closers (`refProgress_crossing_extremal`, `refProgress_crossing_interval`): one call.
  Refutation of every unsatisfiable store is not claimed (D4 of step K3 stays its
  counterexample).

**Cost** (S3, `Cleap/Tests/ExtremalCost.lean`). The pairwise closer evaluates `pairOf` on all
`n²` pairs before taking the head (Lean is strict), each with two list lookups, so it reads
`n²(n + 1)` list cells. The extremal closer reads each atom once (`xVisits ≤ n`); its table is a
function, so a lookup costs one comparison per earlier update of the table.
-/

namespace KicsLean.Linear

/-! ## The table -/

/-- A bound with its atom: index, multiplier, bound. -/
abbrev XB := Option (Nat × Int × Int)

/-- An atom's bound on a column: column, multiplier, bound. -/
abbrev XB' := Option (Nat × Int × Int)

/-- Per column, the least unit upper bound and the greatest unit lower bound seen so far. -/
structure XTable where
  up : Nat → XB
  lw : Nat → XB

/-- The empty table. -/
def XTable.empty : XTable := ⟨fun _ => none, fun _ => none⟩

/-- Keep the least upper bound: a new bound replaces the old only when strictly lower. -/
def keepU (i : Nat) (m u : Int) : XB → XB
  | some (j, m₀, u₀) => if u < u₀ then some (i, m, u) else some (j, m₀, u₀)
  | none => some (i, m, u)

/-- Keep the greatest lower bound: a new bound replaces the old only when strictly higher. -/
def keepL (i : Nat) (m l : Int) : XB → XB
  | some (j, m₀, l₀) => if l₀ < l then some (i, m, l) else some (j, m₀, l₀)
  | none => some (i, m, l)

/-- The upper bounds after atom `a` at index `i`. -/
def updU (f : Nat → XB) (i : Nat) (a : Atom) (k' : Nat) : XB :=
  match upperB a with
  | some (k, m, u) => if k' = k then keepU i m u (f k) else f k'
  | none => f k'

/-- The lower bounds after atom `a` at index `i`. -/
def updL (f : Nat → XB) (i : Nat) (a : Atom) (k' : Nat) : XB :=
  match lowerB a with
  | some (k, m, l) => if k' = k then keepL i m l (f k) else f k'
  | none => f k'

/-- Record atom `a` at index `i`. -/
def XTable.add (T : XTable) (i : Nat) (a : Atom) : XTable := ⟨updU T.up i a, updL T.lw i a⟩

/-- The proposal the table holds for column `k`, if its bounds cross. -/
def XTable.cross (T : XTable) (k : Nat) : Option Comb :=
  match T.up k, T.lw k with
  | some (i, m, u), some (j, m', l) => if u < l then some [(i, m), (j, m')] else none
  | _, _ => none

/-- The columns atom `a` touches, checked in `T`. -/
def XTable.check (T : XTable) (a : Atom) : Option Comb :=
  match (upperB a).bind fun x => T.cross x.1 with
  | some c => some c
  | none => (lowerB a).bind fun x => T.cross x.1

/-- One pass over the atoms, from index `i`. -/
def xGo : Nat → XTable → List Atom → Option Comb
  | _, _, [] => none
  | i, T, a :: as =>
    match (T.add i a).check a with
    | some c => some c
    | none => xGo (i + 1) (T.add i a) as

/-- **The extremal closer** (L6). -/
def extremalCloser (Γ : List Atom) : Option Comb := xGo 0 .empty Γ

/-- The atoms the pass reads before it stops (S3). -/
def xVisits : Nat → XTable → List Atom → Nat
  | _, _, [] => 0
  | i, T, a :: as =>
    match (T.add i a).check a with
    | some _ => 1
    | none => 1 + xVisits (i + 1) (T.add i a) as

theorem xVisits_le : ∀ (i : Nat) (T : XTable) (Γ : List Atom), xVisits i T Γ ≤ Γ.length
  | _, _, [] => Nat.le_refl 0
  | i, T, a :: as => by
    simp only [xVisits, List.length_cons]
    split
    · omega
    · have := xVisits_le (i + 1) (T.add i a) as; omega

/-! ## Soundness of the table: every entry is an atom's bound -/

/-- Every entry of the table is the bound of an atom of `Γ` at the index it names. -/
def XSound (Γ : List Atom) (T : XTable) : Prop :=
  (∀ k i m u, T.up k = some (i, m, u) → ∃ a, nth Γ i = some a ∧ upperB a = some (k, m, u)) ∧
  (∀ k j m l, T.lw k = some (j, m, l) → ∃ b, nth Γ j = some b ∧ lowerB b = some (k, m, l))

theorem keepU_cases (i : Nat) (m u : Int) (x : XB) :
    keepU i m u x = some (i, m, u) ∨ keepU i m u x = x := by
  cases x with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨j, m₀, u₀⟩ := p
    simp only [keepU]
    split
    · exact .inl rfl
    · exact .inr rfl

theorem keepL_cases (i : Nat) (m l : Int) (x : XB) :
    keepL i m l x = some (i, m, l) ∨ keepL i m l x = x := by
  cases x with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨j, m₀, l₀⟩ := p
    simp only [keepL]
    split
    · exact .inl rfl
    · exact .inr rfl

theorem XSound.add {Γ : List Atom} {T : XTable} {i : Nat} {a : Atom} (h : XSound Γ T)
    (ha : nth Γ i = some a) : XSound Γ (T.add i a) := by
  refine ⟨fun k j m u hk => ?_, fun k j m l hk => ?_⟩
  · simp only [XTable.add, updU] at hk
    cases hu : upperB a with
    | none => rw [hu] at hk; exact h.1 _ _ _ _ hk
    | some p =>
      obtain ⟨k₀, m₀, u₀⟩ := p
      rw [hu] at hk
      simp only at hk
      by_cases hkk : k = k₀
      · subst hkk
        rw [ite_eq_left rfl] at hk
        rcases keepU_cases i m₀ u₀ (T.up k) with he | he <;> rw [he] at hk
        · simp only [Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          exact ⟨a, ha, hu⟩
        · exact h.1 _ _ _ _ hk
      · rw [ite_eq_right hkk] at hk; exact h.1 _ _ _ _ hk
  · simp only [XTable.add, updL] at hk
    cases hl : lowerB a with
    | none => rw [hl] at hk; exact h.2 _ _ _ _ hk
    | some p =>
      obtain ⟨k₀, m₀, l₀⟩ := p
      rw [hl] at hk
      simp only at hk
      by_cases hkk : k = k₀
      · subst hkk
        rw [ite_eq_left rfl] at hk
        rcases keepL_cases i m₀ l₀ (T.lw k) with he | he <;> rw [he] at hk
        · simp only [Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          exact ⟨a, ha, hl⟩
        · exact h.2 _ _ _ _ hk
      · rw [ite_eq_right hkk] at hk; exact h.2 _ _ _ _ hk

theorem XTable.cross_sound {Γ : List Atom} {T : XTable} (h : XSound Γ T) {k : Nat} {c : Comb}
    (hc : T.cross k = some c) : Crossing Γ ∧ checkClose Γ c = true := by
  unfold XTable.cross at hc
  split at hc
  · rename_i i m u j m' l hu hl
    split at hc
    · rename_i hlt
      simp only [Option.some.injEq] at hc
      subst hc
      obtain ⟨a, ha, hua⟩ := h.1 _ _ _ _ hu
      obtain ⟨b, hb, hlb⟩ := h.2 _ _ _ _ hl
      exact ⟨⟨a, mem_of_nth ha, b, mem_of_nth hb, k, m, u, m', l, hua, hlb, hlt⟩,
        pair_checkClose ha hua hb hlb hlt⟩
    · cases hc
  · cases hc

theorem XTable.check_sound {Γ : List Atom} {T : XTable} (h : XSound Γ T) {a : Atom} {c : Comb}
    (hc : T.check a = some c) : Crossing Γ ∧ checkClose Γ c = true := by
  unfold XTable.check at hc
  split at hc
  · rename_i c' hc'
    simp only [Option.some.injEq] at hc
    subst hc
    obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.mp hc'
    exact T.cross_sound h hx
  · obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.mp hc
    exact T.cross_sound h hx

theorem xGo_sound (Γ : List Atom) : ∀ (pre as : List Atom) (T : XTable), Γ = pre ++ as →
    XSound Γ T → ∀ c, xGo pre.length T as = some c → Crossing Γ ∧ checkClose Γ c = true
  | _, [], _, _, _, _, h => nomatch h
  | pre, a :: as, T, hΓ, hT, c, h => by
    have ha : nth Γ pre.length = some a := by simp [nth_eq, hΓ]
    have hT' := hT.add ha
    simp only [xGo] at h
    split at h
    · rename_i c' hc'
      simp only [Option.some.injEq] at h
      subst h
      exact (T.add pre.length a).check_sound hT' hc'
    · have := xGo_sound Γ (pre ++ [a]) as (T.add pre.length a) (by simp [hΓ]) hT'
      simp only [List.length_append, List.length_singleton] at this
      exact this c h

/-- **Soundness of the extremal closer**: every proposal is accepted, and comes from crossing
bounds. -/
theorem extremalCloser_sound {Γ : List Atom} {c : Comb} (h : extremalCloser Γ = some c) :
    Crossing Γ ∧ checkClose Γ c = true :=
  xGo_sound Γ [] Γ .empty rfl ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩ c h

theorem extremalCloser_checkClose {Γ : List Atom} {c : Comb} (h : extremalCloser Γ = some c) :
    checkClose Γ c = true := (extremalCloser_sound h).2

/-! ## Completeness: extremality of the table -/

/-- The table holds, per column, a bound at least as strong as every bound the atoms of `pre`
state, and no column's bounds cross. -/
def XExt (pre : List Atom) (T : XTable) : Prop :=
  (∀ a ∈ pre, ∀ k m u, upperB a = some (k, m, u) → ∃ i' m' u', T.up k = some (i', m', u') ∧ u' ≤ u) ∧
  (∀ a ∈ pre, ∀ k m l, lowerB a = some (k, m, l) → ∃ j' m' l', T.lw k = some (j', m', l') ∧ l ≤ l') ∧
  (∀ k, T.cross k = none)

theorem keepU_le (i : Nat) (m u : Int) (x : XB) :
    ∃ i' m' u', keepU i m u x = some (i', m', u') ∧ u' ≤ u := by
  cases x with
  | none => exact ⟨i, m, u, rfl, Int.le_refl u⟩
  | some p =>
    obtain ⟨j, m₀, u₀⟩ := p
    simp only [keepU]
    split
    · exact ⟨i, m, u, rfl, Int.le_refl u⟩
    · exact ⟨j, m₀, u₀, rfl, by omega⟩

theorem keepU_le_old (i : Nat) (m u : Int) {x : XB} {j : Nat} {m₀ u₀ : Int}
    (hx : x = some (j, m₀, u₀)) : ∃ i' m' u', keepU i m u x = some (i', m', u') ∧ u' ≤ u₀ := by
  subst hx
  simp only [keepU]
  split
  · exact ⟨i, m, u, rfl, by omega⟩
  · exact ⟨j, m₀, u₀, rfl, Int.le_refl _⟩

theorem keepL_le (i : Nat) (m l : Int) (x : XB) :
    ∃ i' m' l', keepL i m l x = some (i', m', l') ∧ l ≤ l' := by
  cases x with
  | none => exact ⟨i, m, l, rfl, Int.le_refl l⟩
  | some p =>
    obtain ⟨j, m₀, l₀⟩ := p
    simp only [keepL]
    split
    · exact ⟨i, m, l, rfl, Int.le_refl l⟩
    · exact ⟨j, m₀, l₀, rfl, by omega⟩

theorem keepL_le_old (i : Nat) (m l : Int) {x : XB} {j : Nat} {m₀ l₀ : Int}
    (hx : x = some (j, m₀, l₀)) : ∃ i' m' l', keepL i m l x = some (i', m', l') ∧ l₀ ≤ l' := by
  subst hx
  simp only [keepL]
  split
  · exact ⟨i, m, l, rfl, by omega⟩
  · exact ⟨j, m₀, l₀, rfl, Int.le_refl _⟩

/-- Columns the atom does not touch keep their entries. -/
theorem XTable.add_up_of_ne (T : XTable) (i : Nat) (a : Atom) {k : Nat}
    (h : ∀ m u, upperB a ≠ some (k, m, u)) : (T.add i a).up k = T.up k := by
  show updU T.up i a k = T.up k
  unfold updU
  cases hu : upperB a with
  | none => rfl
  | some p =>
    obtain ⟨k₀, m₀, u₀⟩ := p
    by_cases hkk : k = k₀
    · subst hkk; exact absurd hu (h _ _)
    · simp only [ite_eq_right hkk]

theorem XTable.add_lw_of_ne (T : XTable) (i : Nat) (a : Atom) {k : Nat}
    (h : ∀ m l, lowerB a ≠ some (k, m, l)) : (T.add i a).lw k = T.lw k := by
  show updL T.lw i a k = T.lw k
  unfold updL
  cases hl : lowerB a with
  | none => rfl
  | some p =>
    obtain ⟨k₀, m₀, l₀⟩ := p
    by_cases hkk : k = k₀
    · subst hkk; exact absurd hl (h _ _)
    · simp only [ite_eq_right hkk]

/-- The table after the atom is at least as strong as before, on every column. -/
theorem XTable.add_up_le (T : XTable) (i : Nat) (a : Atom) {k : Nat} {j : Nat} {m₀ u₀ : Int}
    (hx : T.up k = some (j, m₀, u₀)) :
    ∃ i' m' u', (T.add i a).up k = some (i', m', u') ∧ u' ≤ u₀ := by
  show ∃ i' m' u', updU T.up i a k = some (i', m', u') ∧ u' ≤ u₀
  unfold updU
  cases hu : upperB a with
  | none => exact ⟨j, m₀, u₀, hx, Int.le_refl _⟩
  | some p =>
    obtain ⟨k₁, m₁, u₁⟩ := p
    by_cases hkk : k = k₁
    · subst hkk; simp only [ite_true]; exact keepU_le_old i m₁ u₁ hx
    · simp only [ite_eq_right hkk]; exact ⟨j, m₀, u₀, hx, Int.le_refl _⟩

theorem XTable.add_lw_le (T : XTable) (i : Nat) (a : Atom) {k : Nat} {j : Nat} {m₀ l₀ : Int}
    (hx : T.lw k = some (j, m₀, l₀)) :
    ∃ i' m' l', (T.add i a).lw k = some (i', m', l') ∧ l₀ ≤ l' := by
  show ∃ i' m' l', updL T.lw i a k = some (i', m', l') ∧ l₀ ≤ l'
  unfold updL
  cases hl : lowerB a with
  | none => exact ⟨j, m₀, l₀, hx, Int.le_refl _⟩
  | some p =>
    obtain ⟨k₁, m₁, l₁⟩ := p
    by_cases hkk : k = k₁
    · subst hkk; simp only [ite_true]; exact keepL_le_old i m₁ l₁ hx
    · simp only [ite_eq_right hkk]; exact ⟨j, m₀, l₀, hx, Int.le_refl _⟩

theorem XTable.add_up_self (T : XTable) (i : Nat) {a : Atom} {k : Nat} {m u : Int}
    (hu : upperB a = some (k, m, u)) :
    ∃ i' m' u', (T.add i a).up k = some (i', m', u') ∧ u' ≤ u := by
  show ∃ i' m' u', updU T.up i a k = some (i', m', u') ∧ u' ≤ u
  simp only [updU, hu, ite_true]
  exact keepU_le i m u _

theorem XTable.add_lw_self (T : XTable) (i : Nat) {a : Atom} {k : Nat} {m l : Int}
    (hl : lowerB a = some (k, m, l)) :
    ∃ i' m' l', (T.add i a).lw k = some (i', m', l') ∧ l ≤ l' := by
  show ∃ i' m' l', updL T.lw i a k = some (i', m', l') ∧ l ≤ l'
  simp only [updL, hl, ite_true]
  exact keepL_le i m l _

theorem XTable.cross_of_ne (T T' : XTable) {k : Nat} (hu : T'.up k = T.up k) (hl : T'.lw k = T.lw k) :
    T'.cross k = T.cross k := by
  simp only [XTable.cross, hu, hl]

theorem XExt.add {pre : List Atom} {T : XTable} (h : XExt pre T) (i : Nat) (a : Atom)
    (hc : (T.add i a).check a = none) : XExt (pre ++ [a]) (T.add i a) := by
  obtain ⟨hU, hL, hX⟩ := h
  refine ⟨fun b hb k m u hu => ?_, fun b hb k m l hl => ?_, fun k => ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, m₀, u₀, hx, hle⟩ := hU b hb k m u hu
      obtain ⟨i', m', u', h', hle'⟩ := T.add_up_le i a hx
      exact ⟨i', m', u', h', Int.le_trans hle' hle⟩
    · rw [List.mem_singleton.mp hb] at hu
      exact T.add_up_self i hu
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, m₀, l₀, hx, hle⟩ := hL b hb k m l hl
      obtain ⟨i', m', l', h', hle'⟩ := T.add_lw_le i a hx
      exact ⟨i', m', l', h', Int.le_trans hle hle'⟩
    · rw [List.mem_singleton.mp hb] at hl
      exact T.add_lw_self i hl
  · -- a column the atom touches is checked; any other keeps its entries
    unfold XTable.check at hc
    split at hc
    · cases hc
    · rename_i hcu
      have hcu' : ∀ m u, upperB a = some (k, m, u) → (T.add i a).cross k = none :=
        fun m u hu => by rw [hu] at hcu; exact hcu
      have hcl' : ∀ m l, lowerB a = some (k, m, l) → (T.add i a).cross k = none :=
        fun m l hl => by rw [hl] at hc; exact hc
      have keep : (∀ m u, upperB a ≠ some (k, m, u)) → (∀ m l, lowerB a ≠ some (k, m, l)) →
          (T.add i a).cross k = none := fun hu hl => by
        rw [XTable.cross_of_ne T _ (T.add_up_of_ne i a hu) (T.add_lw_of_ne i a hl)]
        exact hX k
      have colNe : ∀ {x : XB'} {k₀ : Nat} {m₀ u₀ : Int}, x = some (k₀, m₀, u₀) → k ≠ k₀ →
          ∀ m u, x ≠ some (k, m, u) := fun hx hk m u h => by
        rw [hx] at h
        exact hk (Prod.mk.inj (Option.some.inj h)).1.symm
      have colNone : ∀ {x : XB'}, x = none → ∀ m u, x ≠ some (k, m, u) :=
        fun hx m u h => by rw [hx] at h; cases h
      cases hu : upperB a with
      | some p =>
        obtain ⟨k₀, m₀, u₀⟩ := p
        by_cases hk : k = k₀
        · subst hk; exact hcu' _ _ hu
        · cases hl : lowerB a with
          | some q =>
            obtain ⟨k₁, m₁, l₁⟩ := q
            by_cases hk' : k = k₁
            · subst hk'; exact hcl' _ _ hl
            · exact keep (colNe hu hk) (colNe hl hk')
          | none => exact keep (colNe hu hk) (colNone hl)
      | none =>
        cases hl : lowerB a with
        | some q =>
          obtain ⟨k₁, m₁, l₁⟩ := q
          by_cases hk' : k = k₁
          · subst hk'; exact hcl' _ _ hl
          · exact keep (colNone hu) (colNe hl hk')
        | none => exact keep (colNone hu) (colNone hl)

/-- If the pass ends with nothing, the final table is extremal over the whole store. -/
theorem xGo_none : ∀ (as pre : List Atom) (T : XTable), XExt pre T → ∀ i,
    xGo i T as = none → ∃ T', XExt (pre ++ as) T'
  | [], pre, T, h, _, _ => ⟨T, by rw [List.append_nil]; exact h⟩
  | a :: as, pre, T, h, i, hg => by
    simp only [xGo] at hg
    split at hg
    · cases hg
    · rename_i hc
      obtain ⟨T', h'⟩ := xGo_none as (pre ++ [a]) (T.add i a) (h.add i a hc) (i + 1) hg
      exact ⟨T', by simpa using h'⟩

/-- An extremal table without crossing columns rules out crossing bounds. -/
theorem XExt.not_crossing {Γ : List Atom} {T : XTable} (h : XExt Γ T) : ¬ Crossing Γ := by
  intro ⟨a, ha, b, hb, k, m, u, m', l, hu, hl, hlt⟩
  obtain ⟨i', mu, u', hU, hu'⟩ := h.1 a ha k m u hu
  obtain ⟨j', ml, l', hL, hl'⟩ := h.2.1 b hb k m' l hl
  have hx := h.2.2 k
  simp only [XTable.cross, hU, hL] at hx
  rw [ite_eq_left (by omega)] at hx
  cases hx

/-- The extremal closer proposes on crossing bounds. -/
theorem extremalCloser_isSome_of_crossing {Γ : List Atom} (h : Crossing Γ) :
    ∃ c, extremalCloser Γ = some c := by
  cases he : extremalCloser Γ with
  | some c => exact ⟨c, rfl⟩
  | none =>
    obtain ⟨T', hT'⟩ := xGo_none Γ [] .empty
      ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ => rfl⟩ 0 he
    exact absurd h (by simpa using hT'.not_crossing)

/-- The extremal closer proposes exactly on crossing bounds. -/
theorem extremalCloser_eq_none_iff {Γ : List Atom} : extremalCloser Γ = none ↔ ¬ Crossing Γ := by
  constructor
  · intro h hc
    obtain ⟨c, hc⟩ := extremalCloser_isSome_of_crossing hc
    rw [h] at hc; cases hc
  · intro h
    cases hc : extremalCloser Γ with
    | none => rfl
    | some c => exact absurd (extremalCloser_sound hc).1 h

/-- **A4.** The extremal closer proposes exactly when the pairwise one does; both proposals are
accepted. -/
theorem extremal_iff_interval (Γ : List Atom) :
    (extremalCloser Γ = none ↔ intervalCloser Γ = none) ∧
    (∀ c, extremalCloser Γ = some c → checkClose Γ c = true) ∧
    (∀ c, intervalCloser Γ = some c → checkClose Γ c = true) :=
  ⟨extremalCloser_eq_none_iff.trans intervalCloser_eq_none_iff.symm,
    fun _ h => extremalCloser_checkClose h, fun _ h => intervalCloser_checkClose h⟩

/-! ## Equal runs, and A2/A3 for the extremal closer -/

/-- The extremal closer refines the box step (A2's hypothesis). -/
theorem stepRef_extremal (r : Nat) : StepRef (refSolver r) (refSolverC extremalCloser r) :=
  stepRef_of_crossing extremalCloser (fun _ _ h _ => (extremalCloser_sound h).1) r

/-- **A2** for the extremal closer. -/
theorem solveW_extremal_refines (r d b : Nat) (Γ : List Atom) :
    (solveW (refSolverC extremalCloser r) d b Γ).2 = (solveW (refSolver r) d b Γ).2 ∧
      Refines (solveW (refSolver r) d b Γ).1 (solveW (refSolverC extremalCloser r) d b Γ).1 :=
  solveW_refines (stepRef_extremal r) d b Γ

/-- Two closers that propose an accepted closure on the same stores give equal runs: the driver
records only `closed`. -/
theorem solveW_closer_eq {c₁ c₂ : List Atom → Option Comb}
    (h : ∀ Γ, (∃ c, c₁ Γ = some c ∧ checkClose Γ c = true) ↔ (∃ c, c₂ Γ = some c ∧ checkClose Γ c = true))
    (r : Nat) : ∀ (d b : Nat) (Γ : List Atom),
    solveW (refSolverC c₁ r) d b Γ = solveW (refSolverC c₂ r) d b Γ
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | d + 1, b + 1, Γ => by
    have ih := solveW_closer_eq h r d
    by_cases hx : ∃ c, c₁ Γ = some c ∧ checkClose Γ c = true
    · obtain ⟨x₁, h₁, hk₁⟩ := hx
      obtain ⟨x₂, h₂, hk₂⟩ := (h Γ).mp ⟨x₁, h₁, hk₁⟩
      simp only [solveW, refSolverC, h₁, h₂, hk₁, hk₂, ite_true]
    · have hy : ¬ ∃ c, c₂ Γ = some c ∧ checkClose Γ c = true := fun hy => hx ((h Γ).mpr hy)
      have e₁ : refSolverC c₁ r Γ = boxStep r Γ := by
        unfold refSolverC; split
        · rename_i c hc; split
          · rename_i hk; exact absurd ⟨c, hc, hk⟩ hx
          · rfl
        · rfl
      have e₂ : refSolverC c₂ r Γ = boxStep r Γ := by
        unfold refSolverC; split
        · rename_i c hc; split
          · rename_i hk; exact absurd ⟨c, hc, hk⟩ hy
          · rfl
        · rfl
      simp only [solveW, e₁, e₂, ih]

/-- **Equal runs.** The extremal and the pairwise closer give equal `solveW` results. -/
theorem solveW_extremal_eq_interval (r d b : Nat) (Γ : List Atom) :
    solveW (refSolverC extremalCloser r) d b Γ = solveW (refSolverC intervalCloser r) d b Γ :=
  solveW_closer_eq (fun Γ => by
    constructor
    · rintro ⟨c, hc, -⟩
      obtain ⟨c', hc'⟩ := intervalCloser_isSome_of_crossing (extremalCloser_sound hc).1
      exact ⟨c', hc', intervalCloser_checkClose hc'⟩
    · rintro ⟨c, hc, -⟩
      obtain ⟨c', hc'⟩ := extremalCloser_isSome_of_crossing (crossing_of_intervalCloser hc)
      exact ⟨c', hc', extremalCloser_checkClose hc'⟩) r d b Γ

/-! ## A5: refutation progress relative to a class -/

/-- **Refutation progress relative to a class** (L7): for every store of the class `C`, from some
budget on (the threshold may depend on the store), every leaf of the driver's tree is closed. -/
def RefProgress (C : List Atom → Prop) (solver : List Atom → Verdict) : Prop :=
  ∀ Γ, C Γ → ∃ f₀, ∀ f, f₀ ≤ f → (solve solver f Γ).all Leaf.isClosed = true

/-- A solver that closes a store at once closes every leaf from budget 1. -/
theorem solve_of_close {solver : List Atom → Verdict} {Γ : List Atom} {c : Comb}
    (hs : solver Γ = .close c) (hc : checkClose Γ c = true) :
    ∀ f, 1 ≤ f → solve solver f Γ = [.closed]
  | f + 1, _ => by simp only [solve, solveW, hs, hc, ite_true]

/-- On a crossing store the solver with a closer that proposes there closes at once. -/
theorem refSolverC_close_of {closer : List Atom → Option Comb} {Γ : List Atom} {c : Comb}
    (h : closer Γ = some c) (hc : checkClose Γ c = true) (r : Nat) :
    refSolverC closer r Γ = .close c := by
  simp only [refSolverC, h, hc, ite_true]

/-- **A5.** Refutation progress for the crossing class with the extremal closer, at every radius,
with threshold `1`: one call. -/
theorem refProgress_crossing_extremal (r : Nat) :
    RefProgress Crossing (refSolverC extremalCloser r) := fun Γ hΓ => by
  obtain ⟨c, hc⟩ := extremalCloser_isSome_of_crossing hΓ
  refine ⟨1, fun f hf => ?_⟩
  rw [solve_of_close (refSolverC_close_of hc (extremalCloser_checkClose hc) r)
    (extremalCloser_checkClose hc) f hf]
  rfl

/-- **A5** with the pairwise closer. -/
theorem refProgress_crossing_interval (r : Nat) :
    RefProgress Crossing (refSolverC intervalCloser r) := fun Γ hΓ => by
  obtain ⟨c, hc⟩ := intervalCloser_isSome_of_crossing hΓ
  refine ⟨1, fun f hf => ?_⟩
  rw [solve_of_close (refSolverC_close_of hc (intervalCloser_checkClose hc) r)
    (intervalCloser_checkClose hc) f hf]
  rfl

/-- **A5**, the class: closed under adding atoms, so every store the search reaches below a
crossing store is crossing too. -/
theorem crossing_cons {Γ : List Atom} (h : Crossing Γ) (a : Atom) : Crossing (a :: Γ) :=
  h.mono fun _ hb => List.mem_cons_of_mem _ hb

/-! ## Pins -/

/-- info: 'KicsLean.Linear.extremal_iff_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms extremal_iff_interval
/-- info: 'KicsLean.Linear.solveW_extremal_eq_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solveW_extremal_eq_interval
/-- info: 'KicsLean.Linear.refProgress_crossing_extremal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refProgress_crossing_extremal

end KicsLean.Linear
