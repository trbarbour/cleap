import KicsLean.Reference
theorem CleapLibraryModule.KicsLean.Proofs.runtime : True := trivial

/-!
# KicsLean.Proofs: search soundness, approximation order, fuel monotonicity

Theorems of step 2 (doc/TASK.md):

1. `searchAt_sound`: every `(v, D)` returned by `searchAt n P` satisfies
   `eval D (P n s₀) = value v`; and, restated over valuations in step 2c (S2), every
   instance of it is in `answersRaw P` (`searchAt_answers`).
2. `searchAllRounds_sound`, `Refining.search_sound`: the same for every answer the
   iterative searches report (S2).
3. `N.L.eval_mono`, `Bool.L.eval_mono`: `eval` is monotone in the approximation order `⊑`.
4. Fuel monotonicity: `add_mono`, `double_mono`, and also `not_mono`, `half_mono`,
   `isZeroSum_mono`, `ensure_mono`, `unify_mono`, and a whole program (`T4`-shaped,
   `guardedDouble_mono`).
5. Not proved: as stated it is false for open answers (`theorem5_counterexample`).

Step 2b (doc/TASK-2.md):

* E, search side: `Refining.searchAt_stable` (a round without `narrowingCut` is repeated
  exactly by every later round) and `Refining.search_eq` (the early stop, C5, reports the
  same answers and flags as running every round).
* E over decision maps is false (`theoremE_arbitrary_map_counterexample`); step 2c states
  and proves E over valuations in `Completeness.lean`.
* A: `add_adequate`, `not_adequate`.
* Monotonicity of the continuation-passing `=:=`: `unify_mono`.
-/

namespace KicsLean

/-! ## 1–2. Search soundness -/

section Soundness

variable {α : Type} [Normalize α]

/-- The invariant of the search: every answer found so far is produced by `eval`. -/
def Sound (t : α) (as : List (Answer α)) : Prop :=
  ∀ a ∈ as, eval a.map t = .value a.value

theorem visit_sound (t : α) (D : DecisionMap) (r : Result α) (h : Sound t r.answers) :
    Sound t (visit t D r).2.answers := by
  simp only [visit]
  generalize hp : Normalize.probe D t = p
  cases p with
  | value v =>
    intro a ha
    simp only [record, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp [eval, hp, Probe.toOutcome]
    · exact h a ha
  | fail => exact h
  | cut => exact h
  | need i ar => exact h
  | assume i D' => exact h

theorem bfs_sound (t : α) :
    ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
      Sound t r.answers → Sound t (bfs t b front back r).answers := by
  intro b
  induction b with
  | zero =>
    intro front back r h
    cases front <;> cases back <;> simpa [bfs] using h
  | succ b ih =>
    intro front back r h
    cases front with
    | cons D front =>
      simp only [bfs]
      exact ih _ _ _ (visit_sound t D r h)
    | nil =>
      simp only [bfs]
      split
      · exact h
      · exact ih _ _ _ (visit_sound t _ r h)

/-- **Theorem 1 (search soundness, per round).** -/
theorem searchAt_sound (P : Program α) (n budget : Nat) :
    ∀ a ∈ (searchAt P n budget).answers, eval a.map (P n Supply.root) = .value a.value := by
  intro a ha
  simp only [searchAt, List.mem_reverse] at ha
  exact bfs_sound _ _ _ _ _ (fun _ h => by simp at h) a ha

/-! ### S2: every instance of a reported answer is an answer

Theorem 1's second half and theorem 2, restated over valuations (G6, G7). A reported
answer `(a, D)` denotes `a[σ]` for every coherent `σ ⊨ D`; each such instance is in
`answersRaw P`. This needs S1, hence the program to be scoped (G10) and the map to be
well-scoped (G8). `searchAt_wellScoped` (W3, `Invariants.lean`) discharges the latter for
`N.L` and `Bool.L` programs. -/

/-- The conclusion of S2 for one reported answer. -/
def SoundAnswer {β : Type} [Semantics α β] (P : Program α) (a : Answer α) : Prop :=
  a.map.WellScoped → ∀ (σ : Valuation) (v : β), Coherent σ → (σ ⊨ a.map) →
    Instance σ a.value v → answersRaw P v

variable {β : Type} [Semantics α β] [Agrees α β]

/-- **S2, per round** (theorem 1, second half). -/
theorem searchAt_answers (P : Program α) (n budget : Nat)
    (hP : Agrees.Scoped (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, SoundAnswer P a := by
  intro a ha hD σ v hc hs hv
  have h1 := searchAt_sound P n budget a ha
  exact ⟨n, σ, hc, (Agrees.agree hD hc hs hP h1).trans hv⟩

theorem searchRounds_sound (stop : Bool) (P : Program α) (budget : Nat)
    (hP : ∀ n, Agrees.Scoped (P n Supply.root)) :
    ∀ (ns : List Nat) (acc : SearchResult α), (∀ a ∈ acc.answers, SoundAnswer P a) →
      ∀ a ∈ (searchRounds stop P budget ns acc).answers, SoundAnswer P a := by
  intro ns
  induction ns with
  | nil => intro acc h; simpa [searchRounds] using h
  | cons n ns ih =>
    intro acc h
    have h' : ∀ a ∈ acc.answers ++ (searchAt P n budget).answers.filter
        (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map))), SoundAnswer P a := by
      intro a ha
      simp only [List.mem_append, List.mem_filter] at ha
      rcases ha with ha | ⟨ha, _⟩
      · exact h a ha
      · exact searchAt_answers P n budget (hP n) a ha
    simp only [searchRounds]
    split
    · exact h'
    · exact ih _ h'

/-- **S2 across rounds** (theorem 2). -/
theorem searchAllRounds_sound (P : Program α) (k budget : Nat)
    (hP : ∀ n, Agrees.Scoped (P n Supply.root)) :
    ∀ a ∈ (searchAllRounds P k budget).answers, SoundAnswer P a :=
  searchRounds_sound false P budget hP _ _ (fun _ h => by simp at h)

/-- S2 for the search that stops early (C5). -/
theorem Refining.search_sound [ApproxOrder α] (P : Refining α) (k budget : Nat)
    (hP : ∀ n, Agrees.Scoped (P.run n Supply.root)) :
    ∀ a ∈ (P.search k budget).answers, SoundAnswer P.run a :=
  searchRounds_sound true P.run budget hP _ _ (fun _ h => by simp at h)

end Soundness

/-! ## 3. The approximation order and monotonicity of `eval` -/

namespace N.L

/-- Probing a better-defined tree gives the same result, unless the first one was `cut`. -/
theorem probe_approx (D : DecisionMap) {t t' : N.L} (h : t ⊑ t') :
    probe D t = .cut ∨ probe D t' = probe D t := by
  induction h with
  | cut => exact .inl rfl
  | zero => exact .inr rfl
  | succ _ ih =>
    rcases ih with ih | ih
    · exact .inl (by simp [probe, ih, Probe.map])
    · exact .inr (by simp [probe, ih])
  | choice _ ih =>
    simp only [probe]
    split
    · exact .inr rfl
    · split
      · exact ih _
      · exact .inr rfl
  | fail => exact .inr rfl
  | hole => exact .inr rfl
  | guard _ ih =>
    simp only [probe]
    split
    · exact ih
    · exact .inr rfl
    · exact .inr rfl
    · exact .inr rfl

/-- **Theorem 3 (`eval` is monotone in `⊑`), for `N.L`.** -/
theorem eval_mono {D : DecisionMap} {t t' : N.L} {v : N.L} (h : t ⊑ t')
    (hv : eval D t = .value v) : eval D t' = .value v := by
  have hv' : (probe D t).toOutcome = .value v := hv
  rcases probe_approx D h with hc | he
  · rw [hc] at hv'; cases hv'
  · show (probe D t').toOutcome = _
    rw [he]; exact hv'

end N.L

namespace Bool.L

theorem probe_approx (D : DecisionMap) {t t' : Bool.L} (h : t ⊑ᵇ t') :
    probe D t = .cut ∨ probe D t' = probe D t := by
  induction h with
  | cut => exact .inl rfl
  | false => exact .inr rfl
  | true => exact .inr rfl
  | choice _ ih =>
    simp only [probe]
    split
    · exact .inr rfl
    · split
      · exact ih _
      · exact .inr rfl
  | fail => exact .inr rfl
  | hole => exact .inr rfl
  | guard _ ih =>
    simp only [probe]
    split
    · exact ih
    · exact .inr rfl
    · exact .inr rfl
    · exact .inr rfl

/-- **Theorem 3 (`eval` is monotone in `⊑`), for `Bool.L`.** -/
theorem eval_mono {D : DecisionMap} {t t' : Bool.L} {v : Bool.L} (h : t ⊑ᵇ t')
    (hv : eval D t = .value v) : eval D t' = .value v := by
  have hv' : (probe D t).toOutcome = .value v := hv
  rcases probe_approx D h with hc | he
  · rw [hc] at hv'; cases hv'
  · show (probe D t').toOutcome = _
    rw [he]; exact hv'

end Bool.L

/-! ## 4. Fuel monotonicity

Each lemma is proved in the stronger form "monotone in fuel and in every lifted
argument", which is what composition needs: `isZeroSum` feeds `add` into its matcher, and
a program feeds one lifted function into another. -/

theorem N.L.narrow_mono {i : ID} {k k' : N.L → N.L} (hk : ∀ z, k z ⊑ k' z) :
    N.L.narrow i k ⊑ N.L.narrow i k' :=
  .choice fun | 0 => hk _ | 1 => hk _ | _ + 2 => .fail

theorem N.L.narrow_mono_b {i : ID} {k k' : N.L → Bool.L} (hk : ∀ z, k z ⊑ᵇ k' z) :
    N.L.narrow i k ⊑ᵇ N.L.narrow i k' :=
  .choice fun | 0 => hk _ | 1 => hk _ | _ + 2 => .fail

theorem Bool.L.narrow_mono {i : ID} {k k' : Bool.L → Bool.L} (hk : ∀ z, k z ⊑ᵇ k' z) :
    Bool.L.narrow i k ⊑ᵇ Bool.L.narrow i k' :=
  .choice fun | 0 => hk _ | 1 => hk _ | _ + 2 => .fail

theorem Bool.L.narrow_mono_n {i : ID} {k k' : Bool.L → N.L} (hk : ∀ z, k z ⊑ k' z) :
    Bool.L.narrow i k ⊑ Bool.L.narrow i k' :=
  .choice fun | 0 => hk _ | 1 => hk _ | _ + 2 => .fail

/-! ### `add` and `double` -/

theorem add.G_mono {y y' : N.L} {k k' : N.L → N.L} (hy : y ⊑ y') (hk : ∀ z, k z ⊑ k' z)
    {x x' : N.L} (hx : x ⊑ x') : add.G y k x ⊑ add.G y' k' x' := by
  induction hx with
  | cut => exact .cut _
  | zero => exact hy
  | succ _ ih => exact .succ ih
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | hole => exact N.L.narrow_mono hk
  | guard _ ih => exact .guard ih

/-- **Theorem 4 for `add`**, monotone in fuel and both arguments. -/
theorem add_mono : ∀ {n m : Nat}, n ≤ m → ∀ {x x' y y' : N.L}, x ⊑ x' → y ⊑ y' →
    add.L n x y ⊑ add.L m x' y'
  | 0, 0, _, _, _, _, _, hx, hy => add.G_mono hy (fun _ => .cut _) hx
  | 0, _ + 1, _, _, _, _, _, hx, hy => add.G_mono hy (fun _ => .cut _) hx
  | _ + 1, 0, h, _, _, _, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, _, _, hx, hy =>
    add.G_mono hy (fun z => add_mono (Nat.le_of_succ_le_succ h) (.refl z) hy) hx

/-- **Theorem 4 for `add`**, in the form of the brief: `n ≤ m → add n x y ⊑ add m x y`. -/
theorem add_fuel_mono {n m : Nat} (h : n ≤ m) (x y : N.L) : add.L n x y ⊑ add.L m x y :=
  add_mono h (.refl x) (.refl y)

/-- **Theorem 4 for `double`.** -/
theorem double_mono {n m : Nat} (h : n ≤ m) {x x' : N.L} (hx : x ⊑ x') :
    double.L n x ⊑ double.L m x' :=
  add_mono h hx hx

theorem double_fuel_mono {n m : Nat} (h : n ≤ m) (x : N.L) : double.L n x ⊑ double.L m x :=
  double_mono h (.refl x)

/-! ### `not` -/

theorem not.G_mono {k k' : Bool.L → Bool.L} (hk : ∀ z, k z ⊑ᵇ k' z) {x x' : Bool.L}
    (hx : x ⊑ᵇ x') : not.G k x ⊑ᵇ not.G k' x' := by
  induction hx with
  | cut => exact .cut _
  | false => exact .true
  | true => exact .false
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | hole => exact Bool.L.narrow_mono hk
  | guard _ ih => exact .guard ih

theorem not_mono : ∀ {n m : Nat}, n ≤ m → ∀ {x x' : Bool.L}, x ⊑ᵇ x' →
    not.L n x ⊑ᵇ not.L m x'
  | 0, 0, _, _, _, hx => not.G_mono (fun _ => .cut _) hx
  | 0, _ + 1, _, _, _, hx => not.G_mono (fun _ => .cut _) hx
  | _ + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, hx =>
    not.G_mono (fun z => not_mono (Nat.le_of_succ_le_succ h) (.refl z)) hx

/-! ### `half` (mutual) -/

theorem half.G_mono {k₁ k₁' k₂ k₂' : N.L → N.L} (h₁ : ∀ z, k₁ z ⊑ k₁' z)
    (h₂ : ∀ z, k₂ z ⊑ k₂' z) {x x' : N.L} (hx : x ⊑ x') :
    half.G k₁ k₂ x ⊑ half.G k₁' k₂' x' ∧ half₂.G k₁ k₂ x ⊑ half₂.G k₁' k₂' x' := by
  induction hx with
  | cut => exact ⟨.cut _, .cut _⟩
  | zero => exact ⟨.zero, .zero⟩
  | succ _ ih =>
    simp only [half.G, half₂.G]
    exact ⟨ih.2, .succ ih.1⟩
  | choice _ ih =>
    simp only [half.G, half₂.G]
    exact ⟨.choice (fun u => (ih u).1), .choice (fun u => (ih u).2)⟩
  | fail => exact ⟨.fail, .fail⟩
  | hole => exact ⟨N.L.narrow_mono h₁, N.L.narrow_mono h₂⟩
  | guard _ ih =>
    simp only [half.G, half₂.G]
    exact ⟨.guard ih.1, .guard ih.2⟩

theorem half_mono_both : ∀ {n m : Nat}, n ≤ m → ∀ {x x' : N.L}, x ⊑ x' →
    half.L n x ⊑ half.L m x' ∧ half₂.L n x ⊑ half₂.L m x'
  | 0, 0, _, _, _, hx => half.G_mono (fun _ => .cut _) (fun _ => .cut _) hx
  | 0, _ + 1, _, _, _, hx => half.G_mono (fun _ => .cut _) (fun _ => .cut _) hx
  | _ + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, hx =>
    half.G_mono (fun z => (half_mono_both (Nat.le_of_succ_le_succ h) (.refl z)).1)
      (fun z => (half_mono_both (Nat.le_of_succ_le_succ h) (.refl z)).2) hx

theorem half_mono {n m : Nat} (h : n ≤ m) {x x' : N.L} (hx : x ⊑ x') :
    half.L n x ⊑ half.L m x' :=
  (half_mono_both h hx).1

/-! ### `isZeroSum` (matcher on a non-argument scrutinee) -/

theorem isZeroSum.MG_mono {k k' : N.L → Bool.L} (hk : ∀ z, k z ⊑ᵇ k' z) {x x' : N.L}
    (hx : x ⊑ x') : isZeroSum.MG k x ⊑ᵇ isZeroSum.MG k' x' := by
  induction hx with
  | cut => exact .cut _
  | zero => exact .true
  | succ => exact .false
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | hole => exact N.L.narrow_mono_b hk
  | guard _ ih => exact .guard ih

theorem isZeroSum.M_mono : ∀ {n m : Nat}, n ≤ m → ∀ {x x' : N.L}, x ⊑ x' →
    isZeroSum.M n x ⊑ᵇ isZeroSum.M m x'
  | 0, 0, _, _, _, hx => isZeroSum.MG_mono (fun _ => .cut _) hx
  | 0, _ + 1, _, _, _, hx => isZeroSum.MG_mono (fun _ => .cut _) hx
  | _ + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, hx =>
    isZeroSum.MG_mono (fun z => isZeroSum.M_mono (Nat.le_of_succ_le_succ h) (.refl z)) hx

theorem isZeroSum_mono {n m : Nat} (h : n ≤ m) {x x' y y' : N.L} (hx : x ⊑ x')
    (hy : y ⊑ y') : isZeroSum.L n x y ⊑ᵇ isZeroSum.L m x' y' :=
  isZeroSum.M_mono h (add_mono h hx hy)

/-! ### `ensure` at `N.L` -/

theorem ensure.G_mono {x x' : N.L} {k k' : Bool.L → N.L} (hx : x ⊑ x')
    (hk : ∀ z, k z ⊑ k' z) {b b' : Bool.L} (hb : b ⊑ᵇ b') :
    ensure.G x k b ⊑ ensure.G x' k' b' := by
  induction hb with
  | cut => exact .cut _
  | false => exact .fail
  | true => exact hx
  | choice _ ih => exact .choice ih
  | fail => exact .fail
  | hole => exact Bool.L.narrow_mono_n hk
  | guard _ ih => exact .guard ih

theorem ensure_mono : ∀ {n m : Nat}, n ≤ m → ∀ {b b' : Bool.L} {x x' : N.L}, b ⊑ᵇ b' →
    x ⊑ x' → ensure.L n b x ⊑ ensure.L m b' x'
  | 0, 0, _, _, _, _, _, hb, hx => ensure.G_mono hx (fun _ => .cut _) hb
  | 0, _ + 1, _, _, _, _, _, hb, hx => ensure.G_mono hx (fun _ => .cut _) hb
  | _ + 1, 0, h, _, _, _, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, _, _, hb, hx =>
    ensure.G_mono hx (fun z => ensure_mono (Nat.le_of_succ_le_succ h) (.refl z) hx) hb

/-! ### `=:=` on `N.L` (no fuel; monotone in both arguments and the continuation) -/

/-- Two continuations of a unification, pointwise ordered. -/
def KMono (k k' : UnifyK) : Prop := ∀ bs, k bs ⊑ᵇ k' bs

theorem N.L.bindK_mono {b b' : N.L} (hb : b ⊑ b') :
    ∀ (i : ID) (bs : Binds) {k k' : UnifyK}, KMono k k' →
      N.L.bindK i b bs k ⊑ᵇ N.L.bindK i b' bs k' := by
  induction hb with
  | cut => intro _ _ _ _ _; exact .cut _
  | zero => intro _ _ _ _ hk; exact hk _
  | succ _ ih => intro i bs _ _ hk; exact ih _ _ hk
  | choice _ ih =>
    intro i bs _ _ hk; exact .choice (fun u => ih u i bs hk)
  | fail => intro _ _ _ _ _; exact .fail
  | hole j =>
    intro i bs _ _ hk
    simp only [N.L.bindK]
    split <;> exact hk _
  | guard _ ih => intro i bs _ _ hk; exact .guard (ih i bs hk)

theorem N.L.unifyZero_mono {b b' : N.L} (hb : b ⊑ b') :
    ∀ (bs : Binds) {k k' : UnifyK}, KMono k k' →
      N.L.unifyZero b bs k ⊑ᵇ N.L.unifyZero b' bs k' := by
  induction hb with
  | cut => intro _ _ _ _; exact .cut _
  | zero => intro _ _ _ hk; exact hk _
  | succ => intro _ _ _ _; exact .fail
  | choice _ ih =>
    intro bs _ _ hk; exact .choice (fun u => ih u bs hk)
  | fail => intro _ _ _ _; exact .fail
  | hole => intro _ _ _ hk; exact hk _
  | guard _ ih => intro bs _ _ hk; exact .guard (ih bs hk)

/-- The hypothesis on the recursive unifier passed to `unifySucc`. -/
def RecMono (rec rec' : N.L → Binds → UnifyK → Bool.L) : Prop :=
  ∀ {c c' : N.L}, c ⊑ c' → ∀ (bs : Binds) {k k' : UnifyK}, KMono k k' →
    rec c bs k ⊑ᵇ rec' c' bs k'

theorem N.L.unifySucc_mono {rec rec' : N.L → Binds → UnifyK → Bool.L} {a a' : N.L}
    (hrec : RecMono rec rec') (ha : a ⊑ a') {b b' : N.L} (hb : b ⊑ b') :
    ∀ (bs : Binds) {k k' : UnifyK}, KMono k k' →
      N.L.unifySucc rec a b bs k ⊑ᵇ N.L.unifySucc rec' a' b' bs k' := by
  induction hb with
  | cut => intro _ _ _ _; exact .cut _
  | zero => intro _ _ _ _; exact .fail
  | succ h _ => intro bs _ _ hk; exact hrec h bs hk
  | choice _ ih =>
    intro bs _ _ hk; exact .choice (fun u => ih u bs hk)
  | fail => intro _ _ _ _; exact .fail
  | hole j => intro bs _ _ hk; exact N.L.bindK_mono (.succ ha) j bs hk
  | guard _ ih => intro bs _ _ hk; exact .guard (ih bs hk)

theorem N.L.unifyK_mono {a a' : N.L} (ha : a ⊑ a') : RecMono (N.L.unifyK a) (N.L.unifyK a') := by
  induction ha with
  | cut => intro _ _ _ _ _ _ _; exact .cut _
  | zero => intro _ _ hb bs _ _ hk; exact N.L.unifyZero_mono hb bs hk
  | succ ha ih => intro _ _ hb bs _ _ hk; exact N.L.unifySucc_mono ih ha hb bs hk
  | choice _ ih =>
    intro _ _ hb bs _ _ hk; exact .choice (fun u => ih u hb bs hk)
  | fail => intro _ _ _ _ _ _ _; exact .fail
  | hole i => intro _ _ hb bs _ _ hk; exact N.L.bindK_mono hb i bs hk
  | guard _ ih => intro _ _ hb bs _ _ hk; exact .guard (ih hb bs hk)

/-- `=:=` takes no fuel; it is monotone in both arguments. -/
theorem unify_mono (s : Supply) {a a' b b' : N.L} (ha : a ⊑ a') (hb : b ⊑ b') :
    unify s a b ⊑ᵇ unify s a' b' :=
  N.L.unifyK_mono ha hb [] (fun _ => .refl _)

/-! ### A whole program

Composition is what the denotation needs: `answersRaw P` takes the union over fuel, which is
sound only if `P n s ⊑ P m s` for `n ≤ m`. The argument-monotone lemmas compose. This is
the shape of T4, for any target `c`. -/

/-- `let x := free; guard (add x x =:= c); x`, the shape of T4. -/
def guardedDouble (c : N.L) : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (unify s₂ (add.L n x x) c) x

theorem guardedDouble_mono (c : N.L) {n m : Nat} (h : n ≤ m) (s : Supply) :
    guardedDouble c n s ⊑ guardedDouble c m s :=
  ensure_mono h (unify_mono _ (add_mono h (.refl _) (.refl _)) (.refl c)) (.refl _)

/-- `guardedDouble` with its refinement proof, for the early stop (C5). -/
def guardedDoubleR (c : N.L) : Refining N.L := ⟨guardedDouble c, fun s h => guardedDouble_mono c h s⟩

/-- `let x, y := free; guard (add x y =:= c); x`: the shape of M1's and M3's query. -/
def guardedAdd (c : N.L) : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s₃) := Supply.split s'
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (unify s₃ (add.L n x y) c) x

theorem guardedAdd_mono (c : N.L) {n m : Nat} (h : n ≤ m) (s : Supply) :
    guardedAdd c n s ⊑ guardedAdd c m s :=
  ensure_mono h (unify_mono _ (add_mono h (.refl _) (.refl _)) (.refl c)) (.refl _)

/-- `guardedAdd` with its refinement proof. -/
def guardedAddR (c : N.L) : Refining N.L := ⟨guardedAdd c, fun s h => guardedAdd_mono c h s⟩

/-- With monotonicity, an answer at fuel `n` stays an answer at every larger fuel. -/
theorem guardedDouble_eval_stable (c : N.L) {n m : Nat} (h : n ≤ m) {D : DecisionMap}
    {v : N.L} (hv : eval D (guardedDouble c n Supply.root) = .value v) :
    eval D (guardedDouble c m Supply.root) = .value v :=
  N.L.eval_mono (guardedDouble_mono c h _) hv


/-! ## E. Exhaustiveness and the early stop (TASK-2.md, theorem E, C5)

The search side of theorem E. For a program that refines with fuel, if a round meets no
`cut` node, then every later round produces *exactly the same result*: the same answers
with the same maps, in the same order, the same flags and the same node count
(`Refining.searchAt_stable`). The reason is simple: `probe` at the larger fuel differs
from `probe` at the smaller one only where the smaller one returned `cut`
(`probe_approx`), and the round visited no such node. It follows that stopping after
the first exhaustive round reports exactly what running all rounds reports
(`Refining.search_eq`), which is what C5 needs.

The denotational side, every value under every map, is in section E′ below. -/

/-- Types whose `probe` is monotone in the approximation order (theorem 3). -/
class LawfulProbe (α : Type) [Normalize α] [ApproxOrder α] : Prop where
  probe_approx : ∀ (D : DecisionMap) {t t' : α}, ApproxOrder.le t t' →
    Normalize.probe D t = .cut ∨ Normalize.probe D t' = Normalize.probe D t

instance : LawfulProbe N.L := ⟨fun D _ _ h => N.L.probe_approx D h⟩
instance : LawfulProbe Bool.L := ⟨fun D _ _ h => Bool.L.probe_approx D h⟩

section Stability

variable {α : Type} [Normalize α]

omit [Normalize α] in
theorem record_narrowingCut (D : DecisionMap) (r : Result α) (p : Probe α)
    (h : r.flags.narrowingCut = true) : (record D r p).flags.narrowingCut = true := by
  cases p <;> simp [record, h]

omit [Normalize α] in
theorem record_cut (D : DecisionMap) (r : Result α) :
    (record D r (.cut : Probe α)).flags.narrowingCut = true := by
  simp [record]

/-- `narrowingCut` is never reset. -/
theorem bfs_narrowingCut (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
    r.flags.narrowingCut = true → (bfs t b front back r).flags.narrowingCut = true := by
  intro b
  induction b with
  | zero => intro front back r h; cases front <;> cases back <;> simp [bfs, h]
  | succ b ih =>
    intro front back r h
    cases front with
    | cons D front => exact ih _ _ _ (record_narrowingCut _ _ _ h)
    | nil =>
      simp only [bfs]
      split
      · exact h
      · exact ih _ _ _ (record_narrowingCut _ _ _ h)

/-- Two terms whose probes agree except where the first is `cut`. -/
def ProbeBelow (t t' : α) : Prop :=
  ∀ D, Normalize.probe D t = .cut ∨ Normalize.probe D t' = Normalize.probe D t

theorem visit_eq {t t' : α} (h : ProbeBelow t t') (D : DecisionMap) (r : Result α)
    (hc : Normalize.probe D t ≠ .cut) : visit t' D r = visit t D r := by
  rcases h D with h | h
  · exact absurd h hc
  · simp only [visit, h]

/-- Whether a probe is `cut`, decided by cases. `Probe` has no `DecidableEq` (its values need
not have one), and without this instance `by_cases` would fall back to classical logic
(TASK-A1, A1.3). -/
instance Probe.decidableEqCut (p : Probe α) : Decidable (p = .cut) :=
  match p with
  | .cut => isTrue rfl
  | .value _ => isFalse fun h => nomatch h
  | .fail => isFalse fun h => nomatch h
  | .need _ _ => isFalse fun h => nomatch h
  | .assume _ _ => isFalse fun h => nomatch h

/-- If the run on `t` meets no `cut`, the run on `t'` is identical. -/
theorem bfs_eq {t t' : α} (h : ProbeBelow t t') : ∀ (b : Nat) (front back : List DecisionMap)
    (r : Result α), (bfs t b front back r).flags.narrowingCut = false →
      bfs t' b front back r = bfs t b front back r := by
  intro b
  induction b with
  | zero => intro front back r _; cases front <;> cases back <;> rfl
  | succ b ih =>
    have one : ∀ (D : DecisionMap) (r : Result α) (k : List DecisionMap → List DecisionMap)
        (front : List DecisionMap),
        (bfs t b front (k (visit t D r).1) (visit t D r).2).flags.narrowingCut = false →
        bfs t' b front (k (visit t' D r).1) (visit t' D r).2 =
          bfs t b front (k (visit t D r).1) (visit t D r).2 := by
      intro D r k front hf
      by_cases hc : Normalize.probe D t = .cut
      · have h1 : (visit t D r).2.flags.narrowingCut = true := by simp [visit, hc, record]
        rw [bfs_narrowingCut t b _ _ _ h1] at hf
        cases hf
      · rw [visit_eq h D r hc]
        exact ih _ _ _ hf
    intro front back r hf
    cases front with
    | cons D front => exact one D r (fun cs => cs.reverse ++ back) front hf
    | nil =>
      simp only [bfs] at hf ⊢
      rcases hq : back.reverse with _ | ⟨D, front⟩
      · rfl
      · simp only [hq] at hf ⊢
        exact one D r (fun cs => cs.reverse) front hf

variable [ApproxOrder α] [LawfulProbe α]

/-- **Theorem E, search side.** For a program that refines with fuel, a round without
`narrowingCut` is repeated exactly by every later round: same answers and maps, same
flags, same node count. The budget may be anything, and `budgetCut` may be set. -/
theorem Refining.searchAt_stable (P : Refining α) {n m : Nat} (budget : Nat) (h : n ≤ m)
    (hc : (searchAt P.run n budget).flags.narrowingCut = false) :
    searchAt P.run m budget = searchAt P.run n budget := by
  have hb : ProbeBelow (P.run n Supply.root) (P.run m Supply.root) :=
    fun D => LawfulProbe.probe_approx D (P.refines Supply.root h)
  simp only [searchAt] at hc ⊢
  rw [bfs_eq hb _ _ _ _ hc]

/-- The answers of a round are all already reported (as decision paths). -/
def Covered (r : Result α) (acc : SearchResult α) : Prop :=
  ∀ a ∈ r.answers, acc.answers.any (fun b => a.map.sameAs b.map) = true

theorem sameAs_refl (D : DecisionMap) : D.sameAs D = true := by
  -- Not `simp [DecisionMap.sameAs]`: `beq_self_eq_true` at `Nat` goes through the
  -- lawful-order instances of `Nat`, which use `Classical.choice` in Lean 4.25 (TASK-A1, A1.3).
  have h : D.all (fun e => D.contains e) = true :=
    List.all_eq_true.mpr fun _ he => List.elem_eq_true_of_mem he
  have hl : (D.length == D.length) = true := decide_eq_true rfl
  simp only [DecisionMap.sameAs, h, hl, Bool.and_self]

/-- A filter that keeps nothing is empty; the direction of `List.filter_eq_nil_iff` that is
needed, proved by induction because the core lemma uses `Classical.choice` in Lean 4.25. -/
theorem filter_eq_nil_of {β : Type} {p : β → Bool} :
    ∀ {l : List β}, (∀ a ∈ l, p a = false) → l.filter p = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filter_cons, h a List.mem_cons_self]
    exact filter_eq_nil_of fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- `List.range n` is strictly increasing; proved by induction because the core lemma
`List.pairwise_lt_range` uses `Classical.choice` in Lean 4.25. -/
theorem pairwise_lt_range_constr : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    exact ⟨pairwise_lt_range_constr n, List.pairwise_singleton _ _,
      fun a ha b hb => by
        rw [List.mem_singleton] at hb
        exact hb ▸ List.mem_range.mp ha⟩

/-- Once a round `n` without `narrowingCut` has been run, every later round adds nothing
and leaves its flags in place. -/
theorem searchRounds_after (P : Refining α) (budget n : Nat)
    (hc : (searchAt P.run n budget).flags.narrowingCut = false) :
    ∀ (ns : List Nat) (acc : SearchResult α), (∀ m ∈ ns, n ≤ m) →
      Covered (searchAt P.run n budget) acc → acc.flags = (searchAt P.run n budget).flags →
      (searchRounds false P.run budget ns acc).answers = acc.answers ∧
      (searchRounds false P.run budget ns acc).flags = acc.flags := by
  intro ns
  induction ns with
  | nil => intro acc _ _ _; exact ⟨rfl, rfl⟩
  | cons m ns ih =>
    intro acc hm hcov hfl
    have hs := Refining.searchAt_stable P budget (hm m (by simp)) hc
    have hnew : (searchAt P.run m budget).answers.filter
        (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map))) = [] := by
      rw [hs]
      refine filter_eq_nil_of fun a ha => ?_
      simp [hcov a ha]
    simp only [searchRounds, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnew,
      List.append_nil, List.length_nil]
    have := ih ⟨acc.answers, (searchAt P.run m budget).flags,
      acc.perRound ++ [(m, (searchAt P.run m budget).nodes, 0)]⟩
      (fun m' hm' => hm m' (by simp [hm'])) hcov (by rw [hs])
    refine ⟨this.1, ?_⟩
    rw [this.2, hs, hfl]

omit [Normalize α] [ApproxOrder α] [LawfulProbe α] in
theorem covered_after (r : Result α) (acc : SearchResult α) (x : List (Nat × Nat × Nat)) :
    Covered r ⟨acc.answers ++ r.answers.filter
      (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map))), r.flags, x⟩ := by
  intro a ha
  by_cases h : acc.answers.any (fun b => a.map.sameAs b.map) = true
  · simp only [List.any_append, h, Bool.true_or]
  · have hm : a ∈ r.answers.filter
        (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map))) := by
      simp [List.mem_filter, ha, h]
    simp only [List.any_append, Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨a, hm, sameAs_refl _⟩)

theorem searchRounds_stop_eq (P : Refining α) (budget : Nat) :
    ∀ (ns : List Nat) (acc : SearchResult α), ns.Pairwise (· ≤ ·) →
      (searchRounds true P.run budget ns acc).answers =
        (searchRounds false P.run budget ns acc).answers ∧
      (searchRounds true P.run budget ns acc).flags =
        (searchRounds false P.run budget ns acc).flags := by
  intro ns
  induction ns with
  | nil => intro acc _; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    intro acc hp
    rw [List.pairwise_cons] at hp
    simp only [searchRounds, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hex
      have hc : (searchAt P.run n budget).flags.narrowingCut = false := by
        simp only [Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true'] at hex
        exact hex.1.1
      constructor
      · exact (searchRounds_after P budget n hc ns _ hp.1 (covered_after _ _ _) rfl).1.symm
      · exact (searchRounds_after P budget n hc ns _ hp.1 (covered_after _ _ _) rfl).2.symm
    · exact ih _ hp.2

theorem rounds_sorted (k : Nat) : (rounds k).Pairwise (· ≤ ·) := by
  unfold rounds
  split
  · simp
  · rename_i hk
    dsimp only
    have hps : ((List.range (Nat.log2 k + 1)).map (2 ^ ·)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      exact (pairwise_lt_range_constr _).imp fun h => Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h)
    split
    · exact hps
    · rw [List.pairwise_append]
      refine ⟨hps, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_map, List.mem_range] at ha
      simp only [List.mem_singleton] at hb
      obtain ⟨i, hi, rfl⟩ := ha
      subst hb
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hi))
        (Nat.log2_self_le hk)

/-- **The early stop is exact (C5).** For a program that refines with fuel, the search
that stops after the first exhaustive round reports the same answers, in the same order,
and the same flags as the search that runs every round. -/
theorem Refining.search_eq (P : Refining α) (k budget : Nat) :
    (P.search k budget).answers = (searchAllRounds P.run k budget).answers ∧
    (P.search k budget).flags = (searchAllRounds P.run k budget).flags :=
  searchRounds_stop_eq P budget _ _ (rounds_sorted k)

end Stability

/-! ## A. Adequacy on decision-map inputs (TASK-2.md, theorem A; D22)

For every map `D` and arguments that `D` evaluates to plain values, the lifted function
gives the plain result or `cut` at every fuel, and the plain result at every fuel from
some `N` on. Arguments may contain choices, holes and guards; only their value under `D`
matters. For `add`, `N = v + 1`, where `v` is the value of the first argument: each
narrowing of a hole in it costs one level. For `not`, `N = 1`. -/

section Adequacy

theorem eval_value_iff {α : Type} [Normalize α] (D : DecisionMap) (t : α) (v : α) :
    eval D t = .value v ↔ Normalize.probe D t = .value v := by
  unfold eval
  cases Normalize.probe D t <;> simp [Probe.toOutcome]

theorem N.L.ofNat_eq_zero {v : Nat} (h : N.L.ofNat v = .zero) : v = 0 := by
  cases v with
  | zero => rfl
  | succ => cases h

theorem N.L.ofNat_eq_succ {v : Nat} {z : N.L} (h : N.L.ofNat v = .succ z) :
    ∃ v', v = v' + 1 ∧ z = N.L.ofNat v' := by
  cases v with
  | zero => cases h
  | succ v' => exact ⟨v', rfl, (N.L.succ.inj h).symm⟩

theorem N.L.ofNat_succ_add (u w : Nat) : N.L.ofNat (u + 1 + w) = .succ (N.L.ofNat (u + w)) := by
  rw [Nat.add_right_comm]; rfl

theorem N.L.map_succ_value {p : Probe N.L} {v : Nat} (h : p.map .succ = .value (N.L.ofNat v)) :
    ∃ v', v = v' + 1 ∧ p = .value (N.L.ofNat v') := by
  cases p with
  | value z =>
    simp only [Probe.map, Probe.value.injEq] at h
    obtain ⟨v', rfl, hz⟩ := N.L.ofNat_eq_succ h.symm
    exact ⟨v', rfl, by rw [hz]⟩
  | _ => cases h

theorem N.L.resolve_succ (D : DecisionMap) (f : Nat) (i : ID) :
    N.L.resolve D (f + 1) i =
      match D.lookup (D.canon i) with
      | none => .value (.hole (D.canon i))
      | some (.ctor 0 0) => .value .zero
      | some (.ctor 1 1) => (N.L.resolve D f (i.child 0)).map .succ
      | some _ => .fail := rfl

/-- `resolve` is monotone in its fuel. -/
theorem N.L.resolve_fuel (D : DecisionMap) : ∀ (f : Nat) (i : ID) (v : N.L),
    N.L.resolve D f i = .value v → N.L.resolve D (f + 1) i = .value v := by
  intro f
  induction f with
  | zero => intro i v h; cases h
  | succ f ih =>
    intro i v h
    rw [N.L.resolve_succ] at h ⊢
    split at h
    · exact h
    · exact h
    · cases hr : N.L.resolve D f (i.child 0) with
      | value z =>
        rw [hr] at h
        rw [ih _ _ hr]
        exact h
      | _ => rw [hr] at h; cases h
    · exact h

/-- What a hole that resolves to a numeral looks like in the map. -/
theorem N.L.resolve_ofNat {D : DecisionMap} {f : Nat} {i : ID} {u : Nat}
    (h : N.L.resolve D (f + 1) i = .value (N.L.ofNat u)) :
    (D.lookup (D.canon i) = some (.ctor 0 0) ∧ u = 0) ∨
    (∃ u', D.lookup (D.canon i) = some (.ctor 1 1) ∧ u = u' + 1 ∧
      N.L.resolve D f (i.child 0) = .value (N.L.ofNat u')) := by
  rw [N.L.resolve_succ] at h
  split at h
  · cases u <;> cases h
  · rename_i hl
    exact .inl ⟨hl, N.L.ofNat_eq_zero (Probe.value.inj h).symm⟩
  · rename_i hl
    obtain ⟨u', rfl, hr⟩ := N.L.map_succ_value h
    exact .inr ⟨u', hl, rfl, hr⟩
  · cases h

/-- A narrowed hole whose value under `D` is `u`, with at least `u` more levels of fuel. -/
theorem add_hole (D : DecisionMap) {y : N.L} {w : Nat}
    (hy : N.L.probe D y = .value (N.L.ofNat w)) :
    ∀ (u m : Nat) (i : ID), u ≤ m →
      N.L.probe D (.hole i) = .value (N.L.ofNat u) →
      N.L.probe D (add.G y (fun x' => add.L m x' y) (.hole i)) = .value (N.L.ofNat (u + w)) := by
  intro u
  induction u with
  | zero =>
    intro m i _ hi
    simp only [N.L.probe] at hi
    rcases N.L.resolve_ofNat hi with ⟨hl, _⟩ | ⟨u', _, hu, _⟩
    · simp only [add.G, N.L.narrow, NonDet.choice, N.L.probe, hl, Decision.pick]
      simp only [Nat.zero_add]
      cases m <;> exact hy
    · cases hu
  | succ u ih =>
    intro m i hm hi
    simp only [N.L.probe] at hi
    rcases N.L.resolve_ofNat hi with ⟨_, hu⟩ | ⟨u', hl, hu, hr⟩
    · cases hu
    · obtain rfl : u = u' := Nat.succ.inj hu
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [add.G, N.L.narrow, NonDet.choice, N.L.probe, hl, Decision.pick]
      have h' := ih m' (i.child 0) (Nat.le_of_succ_le_succ hm)
        (by simp only [N.L.probe]; exact N.L.resolve_fuel D _ _ _ hr)
      simp only [add.G] at h'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ↓reduceIte, add.L, add.G,
        N.L.probe]
      rw [h']
      rw [N.L.ofNat_succ_add]
      rfl

/-- The body of `add`, with at least `v` more levels of fuel, on an argument of value `v`. -/
theorem add_G_value (D : DecisionMap) {y : N.L} {w : Nat}
    (hy : N.L.probe D y = .value (N.L.ofNat w)) (x : N.L) :
    ∀ (v m : Nat), v ≤ m → N.L.probe D x = .value (N.L.ofNat v) →
      N.L.probe D (add.G y (fun x' => add.L m x' y) x) = .value (N.L.ofNat (v + w)) := by
  induction x with
  | zero =>
    intro v m _ hx
    obtain rfl := N.L.ofNat_eq_zero (Probe.value.inj hx).symm
    simp only [add.G, Nat.zero_add]; exact hy
  | succ x ih =>
    intro v m hm hx
    obtain ⟨v', rfl, hx'⟩ := N.L.map_succ_value hx
    simp only [add.G, N.L.probe]
    rw [ih v' m (by omega) hx', N.L.ofNat_succ_add]
    rfl
  | choice i ars alts ih =>
    intro v m hm hx
    simp only [add.G, N.L.probe] at hx ⊢
    split at hx
    · cases hx
    · split at hx
      · exact ih _ v m hm hx
      · cases hx
  | fail => intro v m _ hx; cases hx
  | hole i => intro v m hm hx; exact add_hole D hy v m i hm hx
  | guard g c x ih =>
    intro v m hm hx
    simp only [add.G, N.L.probe] at hx ⊢
    split at hx
    · exact ih v m hm hx
    · cases hx
    · cases hx
    · cases hx
  | cut => intro v m _ hx; cases hx

/-- **Theorem A for `add`.** If `D` evaluates `x` to `v` and `y` to `w`, then `add` at
every fuel gives `v + w` or `cut`, and from fuel `v + 1` on it gives `v + w`. -/
theorem add_adequate (D : DecisionMap) {x y : N.L} {v w : Nat}
    (hx : eval D x = .value (N.L.ofNat v)) (hy : eval D y = .value (N.L.ofNat w)) :
    (∀ n, eval D (add.L n x y) = .value (N.L.ofNat (v + w)) ∨ eval D (add.L n x y) = .cut) ∧
    ∃ N₀, ∀ n, N₀ ≤ n → eval D (add.L n x y) = .value (N.L.ofNat (v + w)) := by
  rw [eval_value_iff] at hx hy
  have hlate : ∀ n, v + 1 ≤ n → eval D (add.L n x y) = .value (N.L.ofNat (v + w)) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [eval_value_iff]
    exact add_G_value D hy x v m (by omega) hx
  refine ⟨fun n => ?_, v + 1, hlate⟩
  have hmono := add_fuel_mono (Nat.le_max_left n (v + 1)) x y
  have hv := hlate _ (Nat.le_max_right n (v + 1))
  rw [eval_value_iff] at hv
  rcases N.L.probe_approx D hmono with hc | he
  · right; show (N.L.probe D _).toOutcome = _; rw [hc]; rfl
  · left; rw [eval_value_iff]; show N.L.probe D _ = _; rw [← he]; exact hv

/-- The body of `not` on an argument of value `b`, at any next level. -/
theorem not_G_value (D : DecisionMap) (m : Nat) (x : Bool.L) :
    ∀ b : Bool, Bool.L.probe D x = .value (Bool.L.ofBool b) →
      Bool.L.probe D (not.G (not.L m) x) = .value (Bool.L.ofBool (!b)) := by
  induction x with
  | false => intro b hx; cases b <;> first | rfl | cases hx
  | true => intro b hx; cases b <;> first | rfl | cases hx
  | choice i ars alts ih =>
    intro b hx
    simp only [not.G, Bool.L.probe] at hx ⊢
    split at hx
    · cases hx
    · split at hx
      · exact ih _ b hx
      · cases hx
  | fail => intro b hx; cases hx
  | hole i =>
    intro b hx
    simp only [Bool.L.probe, Bool.L.resolve] at hx
    simp only [not.G, Bool.L.narrow, NonDet.choice, Bool.L.probe]
    split at hx
    · cases b <;> cases hx
    · rename_i hl
      rw [hl]
      cases b
      · simp only [Decision.pick]; cases m <;> rfl
      · cases hx
    · rename_i hl
      rw [hl]
      cases b
      · cases hx
      · simp only [Decision.pick]; cases m <;> rfl
    · cases hx
  | guard g c x ih =>
    intro b hx
    simp only [not.G, Bool.L.probe] at hx ⊢
    split at hx
    · exact ih b hx
    · cases hx
    · cases hx
    · cases hx
  | cut => intro b hx; cases hx

/-- **Theorem A for `not`.** If `D` evaluates `x` to `b`, then `not` at every fuel gives
`!b` or `cut`, and from fuel 1 on it gives `!b`. -/
theorem not_adequate (D : DecisionMap) {x : Bool.L} {b : Bool}
    (hx : eval D x = .value (Bool.L.ofBool b)) :
    (∀ n, eval D (not.L n x) = .value (Bool.L.ofBool (!b)) ∨ eval D (not.L n x) = .cut) ∧
    ∃ N₀, ∀ n, N₀ ≤ n → eval D (not.L n x) = .value (Bool.L.ofBool (!b)) := by
  rw [eval_value_iff] at hx
  have hlate : ∀ n, 1 ≤ n → eval D (not.L n x) = .value (Bool.L.ofBool (!b)) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [eval_value_iff]
    exact not_G_value D m x b hx
  refine ⟨fun n => ?_, 1, hlate⟩
  have hmono := not_mono (Nat.le_max_left n 1) (Bool.L.Approx.refl x)
  have hv := hlate _ (Nat.le_max_right n 1)
  rw [eval_value_iff] at hv
  rcases Bool.L.probe_approx D hmono with hc | he
  · right; show (Bool.L.probe D _).toOutcome = _; rw [hc]; rfl
  · left; rw [eval_value_iff]; show Bool.L.probe D _ = _; rw [← he]; exact hv

end Adequacy

/-! ## 5. Exhaustiveness: the brief's statement does not hold with open answers

Theorem 5 of the brief reads: if `searchAt n P` returns `exhaustive`, then every `v` with
`eval D (P n s₀) = value v` for some `D` is among the answers. With open answers (B12)
this is false: the program `free` is searched exhaustively and reports the open hole
`_`, but a map that decides the hole evaluates it to `0`, which is not reported. The
statement needs "is an instance of some answer" (see doc/reports/REPORT.md). -/

/-- The program `free`. -/
def freeProgram : Program N.L := fun _ s => free s

/-- The ground value of an outcome, if any. -/
def Outcome.toNat? : Outcome N.L → Option Nat
  | .value v => v.toNat?
  | _ => none

/-- Counterexample to theorem 5 as stated: the round is exhaustive, its only answer is
the open hole (no ground value), and yet some map evaluates the program to `0`. -/
theorem theorem5_counterexample :
    (searchAt freeProgram 3 10).flags = Flags.none ∧
    (searchAt freeProgram 3 10).answers.map (fun a => a.value.toNat?) = [none] ∧
    Outcome.toNat? (eval [(.prog [], .ctor 0 0)] (freeProgram 3 Supply.root)) = some 0 := by
  decide

end KicsLean

namespace KicsLean

/-! ## E′. Theorem E over decision maps is false

Theorem E as briefed quantifies over every decision map `D`. That is false: a map is just
a list, and a list can hold a cyclic binding that no `addBind` would ever produce, under
which `x =:= succ x` holds. The program `let x := free; guard (x =:= succ x); 1` is
searched exhaustively with no answer, yet the cyclic map evaluates it to `1`. Step 2c
(doc/TASK-2c.md, G6) therefore defines `answersRaw` over coherent valuations, under which
`x =:= succ x` has no solution; theorem E is stated and proved in `Completeness.lean`. -/

/-- `let x := free; guard (x =:= succ x); 1`. -/
def cyclicGuard : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (unify s₂ x (.succ x)) (N.L.ofNat 1)

/-- Counterexample to theorem E over arbitrary maps: every round is exhaustive with no
answer, but a cyclic map (`x ↦ succ _`, `arg 0 x ↦ alias x`) evaluates the program to `1`. -/
theorem theoremE_arbitrary_map_counterexample :
    (searchAt cyclicGuard 3 10).flags = Flags.none ∧
    (searchAt cyclicGuard 3 10).answers.length = 0 ∧
    Outcome.toNat? (eval [(.arg 0 (.prog [0]), .alias (.prog [0])), (.prog [0], .ctor 1 1)]
      (cyclicGuard 3 Supply.root)) = some 1 := by
  decide

end KicsLean
