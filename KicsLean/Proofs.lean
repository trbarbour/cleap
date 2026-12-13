import KicsLean.Search

/-!
# KicsLean.Proofs: search soundness, approximation order, fuel monotonicity

Theorems of step 2 (doc/TASK.md):

1. `searchAt_sound`: every `(v, D)` returned by `searchAt n P` satisfies
   `eval D (P n s₀) = value v`; hence `answers P v` (`searchAt_answers`).
2. `search_sound`: every answer `search k P` reports satisfies `answers P v`.
3. `N.L.eval_mono`, `Bool.L.eval_mono`: `eval` is monotone in the approximation order `⊑`.
4. Fuel monotonicity: `add_mono`, `double_mono`, and also `not_mono`, `half_mono`,
   `isZeroSum_mono`, `ensure_mono`, `unify_mono`, and a whole program (`T4`-shaped,
   `guardedDouble_mono`).
5. Not proved: as stated it is false for open answers (`theorem5_counterexample`).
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
  unfold visit
  generalize hp : Normalize.probe D t = p
  cases p with
  | value v =>
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp [eval, hp, Probe.toOutcome]
    · exact h a ha
  | fail => exact h
  | cut => exact h
  | need i => exact h
  | assume i bs =>
    simp only
    split
    · split <;> exact h
    · exact h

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

/-- Theorem 1, second half: each reported value is in the denotation. -/
theorem searchAt_answers (P : Program α) (n budget : Nat) :
    ∀ a ∈ (searchAt P n budget).answers, answers P a.value :=
  fun a ha => ⟨n, a.map, searchAt_sound P n budget a ha⟩

theorem searchRounds_sound (P : Program α) (budget : Nat) :
    ∀ (ns : List Nat) (acc : SearchResult α), (∀ a ∈ acc.answers, answers P a.value) →
      ∀ a ∈ (searchRounds P budget ns acc).answers, answers P a.value := by
  intro ns
  induction ns with
  | nil => intro acc h; simpa [searchRounds] using h
  | cons n ns ih =>
    intro acc h
    simp only [searchRounds]
    apply ih
    intro a ha
    simp only [List.mem_append, List.mem_filter] at ha
    rcases ha with ha | ⟨ha, _⟩
    · exact h a ha
    · exact searchAt_answers P n budget a ha

/-- **Theorem 2 (search soundness across rounds).** -/
theorem search_sound (P : Program α) (k budget : Nat) :
    ∀ a ∈ (search P k budget).answers, answers P a.value :=
  searchRounds_sound P budget _ _ (fun _ h => by simp at h)

end Soundness

/-! ## 3. The approximation order and monotonicity of `eval` -/

/-- `t ⊑ t'`: `t'` is `t` with some `cut`s replaced by more tree. `cut` is below
everything; the order is congruent on constructors and pointwise on suspended children. -/
inductive N.L.Approx : N.L → N.L → Prop
  | cut (t : N.L) : N.L.Approx .cut t
  | zero : N.L.Approx .zero .zero
  | succ {a b : N.L} : N.L.Approx a b → N.L.Approx (.succ a) (.succ b)
  | choice {i : ID} {l l' r r' : Susp N.L} :
      (∀ u, N.L.Approx (l u) (l' u)) → (∀ u, N.L.Approx (r u) (r' u)) →
      N.L.Approx (.choice i l r) (.choice i l' r')
  | fail : N.L.Approx .fail .fail
  | hole (i : ID) : N.L.Approx (.hole i) (.hole i)
  | guard {g : ID} {c : Constraint} {x x' : N.L} :
      N.L.Approx x x' → N.L.Approx (.guard g c x) (.guard g c x')

/-- The approximation order on `Bool.L`. -/
inductive Bool.L.Approx : Bool.L → Bool.L → Prop
  | cut (t : Bool.L) : Bool.L.Approx .cut t
  | false : Bool.L.Approx .false .false
  | true : Bool.L.Approx .true .true
  | choice {i : ID} {l l' r r' : Susp Bool.L} :
      (∀ u, Bool.L.Approx (l u) (l' u)) → (∀ u, Bool.L.Approx (r u) (r' u)) →
      Bool.L.Approx (.choice i l r) (.choice i l' r')
  | fail : Bool.L.Approx .fail .fail
  | hole (i : ID) : Bool.L.Approx (.hole i) (.hole i)
  | guard {g : ID} {c : Constraint} {x x' : Bool.L} :
      Bool.L.Approx x x' → Bool.L.Approx (.guard g c x) (.guard g c x')

@[inherit_doc] infix:50 " ⊑ " => N.L.Approx
@[inherit_doc] infix:50 " ⊑ᵇ " => Bool.L.Approx

namespace N.L

@[refl] theorem Approx.refl : ∀ t : N.L, t ⊑ t
  | .zero => .zero
  | .succ a => .succ (Approx.refl a)
  | .choice _ l r => .choice (fun u => Approx.refl (l u)) (fun u => Approx.refl (r u))
  | .fail => .fail
  | .hole i => .hole i
  | .guard _ _ x => .guard (Approx.refl x)
  | .cut => .cut _

theorem Approx.trans {a b c : N.L} (h₁ : a ⊑ b) (h₂ : b ⊑ c) : a ⊑ c := by
  induction h₁ generalizing c with
  | cut => exact .cut _
  | zero => exact h₂
  | succ _ ih => cases h₂ with | succ h => exact .succ (ih h)
  | choice _ _ ihl ihr =>
    cases h₂ with | choice hl hr => exact .choice (fun u => ihl u (hl u)) (fun u => ihr u (hr u))
  | fail => exact h₂
  | hole => exact h₂
  | guard _ ih => cases h₂ with | guard h => exact .guard (ih h)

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
  | choice _ _ ihl ihr =>
    simp only [probe]
    split
    · exact .inr rfl
    · exact ihl ()
    · exact ihr ()
    · exact .inr rfl
  | fail => exact .inr rfl
  | hole => exact .inr rfl
  | guard _ ih =>
    simp only [probe]
    split
    · exact ih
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

@[refl] theorem Approx.refl : ∀ t : Bool.L, t ⊑ᵇ t
  | .false => .false
  | .true => .true
  | .choice _ l r => .choice (fun u => Approx.refl (l u)) (fun u => Approx.refl (r u))
  | .fail => .fail
  | .hole i => .hole i
  | .guard _ _ x => .guard (Approx.refl x)
  | .cut => .cut _

theorem probe_approx (D : DecisionMap) {t t' : Bool.L} (h : t ⊑ᵇ t') :
    probe D t = .cut ∨ probe D t' = probe D t := by
  induction h with
  | cut => exact .inl rfl
  | false => exact .inr rfl
  | true => exact .inr rfl
  | choice _ _ ihl ihr =>
    simp only [probe]
    split
    · exact .inr rfl
    · exact ihl ()
    · exact ihr ()
    · exact .inr rfl
  | fail => exact .inr rfl
  | hole => exact .inr rfl
  | guard _ ih =>
    simp only [probe]
    split
    · exact ih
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
  .choice (fun _ => hk _) (fun _ => hk _)

theorem N.L.narrow_mono_b {i : ID} {k k' : N.L → Bool.L} (hk : ∀ z, k z ⊑ᵇ k' z) :
    N.L.narrow i k ⊑ᵇ N.L.narrow i k' :=
  .choice (fun _ => hk _) (fun _ => hk _)

theorem Bool.L.narrow_mono {i : ID} {k k' : Bool.L → Bool.L} (hk : ∀ z, k z ⊑ᵇ k' z) :
    Bool.L.narrow i k ⊑ᵇ Bool.L.narrow i k' :=
  .choice (fun _ => hk _) (fun _ => hk _)

theorem Bool.L.narrow_mono_n {i : ID} {k k' : Bool.L → N.L} (hk : ∀ z, k z ⊑ k' z) :
    Bool.L.narrow i k ⊑ Bool.L.narrow i k' :=
  .choice (fun _ => hk _) (fun _ => hk _)

/-! ### `add` and `double` -/

theorem add.G_mono {y y' : N.L} {k k' : N.L → N.L} (hy : y ⊑ y') (hk : ∀ z, k z ⊑ k' z)
    {x x' : N.L} (hx : x ⊑ x') : add.G y k x ⊑ add.G y' k' x' := by
  induction hx with
  | cut => exact .cut _
  | zero => exact hy
  | succ _ ih => exact .succ ih
  | choice _ _ ihl ihr => exact .choice ihl ihr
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
  | choice _ _ ihl ihr => exact .choice ihl ihr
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
  | choice _ _ ihl ihr =>
    simp only [half.G, half₂.G]
    exact ⟨.choice (fun u => (ihl u).1) (fun u => (ihr u).1),
      .choice (fun u => (ihl u).2) (fun u => (ihr u).2)⟩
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
  | choice _ _ ihl ihr => exact .choice ihl ihr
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
  | choice _ _ ihl ihr => exact .choice ihl ihr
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

/-! ### `=:=` on `N.L` (no fuel; monotone in both arguments) -/

theorem unify.done_refl (g : ID) (bs : Binds) : unify.done g bs ⊑ᵇ unify.done g bs :=
  .refl _

theorem N.L.bindHole_mono (g : ID) {b b' : N.L} (hb : b ⊑ b') :
    ∀ (i : ID) (bs : Binds), N.L.bindHole g i b bs ⊑ᵇ N.L.bindHole g i b' bs := by
  induction hb with
  | cut => intro _ _; exact .cut _
  | zero => intro _ _; exact .refl _
  | succ _ ih => intro i bs; exact ih _ _
  | choice _ _ ihl ihr => intro i bs; exact .choice (fun u => ihl u i bs) (fun u => ihr u i bs)
  | fail => intro _ _; exact .fail
  | hole => intro _ _; exact .refl _
  | guard _ ih => intro i bs; exact .guard (ih i bs)

theorem N.L.unifyZero_mono (g : ID) {b b' : N.L} (hb : b ⊑ b') :
    ∀ (bs : Binds), N.L.unifyZero g b bs ⊑ᵇ N.L.unifyZero g b' bs := by
  induction hb with
  | cut => intro _; exact .cut _
  | zero => intro _; exact .refl _
  | succ => intro _; exact .fail
  | choice _ _ ihl ihr => intro bs; exact .choice (fun u => ihl u bs) (fun u => ihr u bs)
  | fail => intro _; exact .fail
  | hole => intro _; exact .refl _
  | guard _ ih => intro bs; exact .guard (ih bs)

theorem N.L.unifySucc_mono (g : ID) {rec rec' : N.L → Binds → Bool.L} {a a' : N.L}
    (hrec : ∀ {c c'}, c ⊑ c' → ∀ bs, rec c bs ⊑ᵇ rec' c' bs) (ha : a ⊑ a')
    {b b' : N.L} (hb : b ⊑ b') :
    ∀ (bs : Binds), N.L.unifySucc g rec a b bs ⊑ᵇ N.L.unifySucc g rec' a' b' bs := by
  induction hb with
  | cut => intro _; exact .cut _
  | zero => intro _; exact .fail
  | succ h _ => intro bs; exact hrec h bs
  | choice _ _ ihl ihr => intro bs; exact .choice (fun u => ihl u bs) (fun u => ihr u bs)
  | fail => intro _; exact .fail
  | hole j =>
    intro bs
    simp only [N.L.unifySucc]
    exact N.L.bindHole_mono g ha _ _
  | guard _ ih => intro bs; exact .guard (ih bs)

theorem N.L.unifyB_mono (g : ID) {a a' : N.L} (ha : a ⊑ a') :
    ∀ {b b' : N.L}, b ⊑ b' → ∀ (bs : Binds), N.L.unifyB g a b bs ⊑ᵇ N.L.unifyB g a' b' bs := by
  induction ha with
  | cut => intro _ _ _ _; exact .cut _
  | zero => intro _ _ hb bs; exact N.L.unifyZero_mono g hb bs
  | succ ha ih => intro _ _ hb bs; exact N.L.unifySucc_mono g (fun hc bs => ih hc bs) ha hb bs
  | choice _ _ ihl ihr =>
    intro _ _ hb bs; exact .choice (fun u => ihl u hb bs) (fun u => ihr u hb bs)
  | fail => intro _ _ _ _; exact .fail
  | hole i => intro _ _ hb bs; exact N.L.bindHole_mono g hb i bs
  | guard _ ih => intro _ _ hb bs; exact .guard (ih hb bs)

/-- `=:=` takes no fuel; it is monotone in both arguments. -/
theorem unify_mono (s : Supply) {a a' b b' : N.L} (ha : a ⊑ a') (hb : b ⊑ b') :
    N.L.unify s a b ⊑ᵇ N.L.unify s a' b' :=
  N.L.unifyB_mono s.id ha hb []

/-! ### A whole program

Composition is what the denotation needs: `answers P` takes the union over fuel, which is
sound only if `P n s ⊑ P m s` for `n ≤ m`. The argument-monotone lemmas compose. This is
the shape of T4, for any target `c`. -/

/-- `let x := free; guard (add x x =:= c); x`, the shape of T4. -/
def guardedDouble (c : N.L) : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (N.L.unify s₂ (add.L n x x) c) x

theorem guardedDouble_mono (c : N.L) {n m : Nat} (h : n ≤ m) (s : Supply) :
    guardedDouble c n s ⊑ guardedDouble c m s :=
  ensure_mono h (unify_mono _ (add_mono h (.refl _) (.refl _)) (.refl c)) (.refl _)

/-- With monotonicity, an answer at fuel `n` stays an answer at every larger fuel. -/
theorem guardedDouble_eval_stable (c : N.L) {n m : Nat} (h : n ≤ m) {D : DecisionMap}
    {v : N.L} (hv : eval D (guardedDouble c n Supply.root) = .value v) :
    eval D (guardedDouble c m Supply.root) = .value v :=
  N.L.eval_mono (guardedDouble_mono c h _) hv


/-! ## 5. Exhaustiveness: the brief's statement does not hold with open answers

Theorem 5 of the brief reads: if `searchAt n P` returns `exhaustive`, then every `v` with
`eval D (P n s₀) = value v` for some `D` is among the answers. With open answers (B12)
this is false: the program `free` is searched exhaustively and reports the open hole
`_`, but a map that decides the hole evaluates it to `0`, which is not reported. The
statement needs "is an instance of some answer" (see REPORT.md). -/

/-- The program `free`. -/
def freeProgram : Program N.L := fun _ s => free s

/-- The ground value of an outcome, if any. -/
def Outcome.toNat? : Outcome N.L → Option Nat
  | .value v => v.toNat?
  | _ => none

/-- Counterexample to theorem 5 as stated: the round is exhaustive, its only answer is
the open hole (no ground value), and yet some map evaluates the program to `0`. -/
theorem theorem5_counterexample :
    (searchAt freeProgram 3 10).flag = .exhaustive ∧
    (searchAt freeProgram 3 10).answers.map (fun a => a.value.toNat?) = [none] ∧
    Outcome.toNat? (eval [(.prog [], .ctor 0)] (freeProgram 3 Supply.root)) = some 0 := by
  decide

end KicsLean
