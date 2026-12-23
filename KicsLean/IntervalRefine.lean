import KicsLean.IntervalCloser
theorem CleapLibraryModule.KicsLean.IntervalRefine.runtime : True := trivial

/-!
# KicsLean.IntervalRefine: the interval closer refines the box step locally (step K4, part K4.1)

doc/TASK-K4.md L1–L5, A1–A3; doc/DESIGN.md D40.

* **Crossing bounds** (`Crossing`): two atoms of a store state a unit upper bound `u` and a unit
  lower bound `l > u` on one column. Stated by membership, so it is closed under adding atoms
  (`Crossing.mono`).
* **A1** (`boxStep_unknown_of_crossing`, `boxStep_unknown_of_intervalCloser`): on such a store the
  box step answers unknown at **every** radius. The folds give `hi r Γ k ≤ u < l ≤ lo r Γ k`: the
  sentinels only take `min` and `max`, so they keep the inequalities. The converse is false (L3):
  `x = 5` at radius 3 has crossed sentinels and a model (D1 of step K3 stays the control).
* **A2** (`solveW_interval_refines`): at equal radius, depth, budget and store, `solveW` with the
  interval closer and without a closer return **equal remaining credit** and leaf lists related
  **position by position** by "equal, or unresolved on the left and closed on the right". The
  proof is generic (`solveW_refines`): two solvers that agree on every store except where the left
  answers unknown and the right proposes an accepted closure. At such a node both spend one call;
  elsewhere they take the same step, so a split's second child starts from equal credit.
  Nothing about `checkClose` is used beyond what `solveW` itself rechecks: the closure step needs
  only that the right solver's closure is accepted, and A1 needs only the meaning of the bounds
  (`upperB`/`lowerB` against `upperOf`/`lowerOf`), not `checkClose_sound`.
* **A3** (`interval_first_model`, `interval_first_model_index`): the first model leaf and its
  position are the same with and without the closer, at equal inputs. So `refSolverC_model_le`,
  the staged law (`refSolverC_staged`, already for every closer) and every witness theorem stated
  for the closer-free solver carry over.

The statement is about **one solver invocation** (L4). Pruning earlier in a search changes node
use and stopping; a statement about a whole round is separate.
-/

namespace KicsLean.Linear

/-! ## The bounds an atom states, against the folds of the box step -/

theorem single_lt : ∀ (cs : List Int) {k : Nat} {c : Int}, single cs = some (k, c) → k < cs.length
  | [], _, _, h => nomatch h
  | c₀ :: cs, k, c, h => by
    simp only [single] at h
    split at h
    · obtain ⟨⟨j, c'⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have := single_lt cs hj
      simp only [List.length_cons]; omega
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons]; omega
      · cases h

/-- `upperB` reads the bound `upperOf` reads, on its column, at every radius. -/
theorem upperOf_of_upperB (r : Nat) {a : Atom} {k : Nat} {m u : Int}
    (h : upperB a = some (k, m, u)) : upperOf r k a = u ∧ k < a.lin.coeffs.length := by
  cases a with
  | le p =>
    simp only [upperB] at h
    split at h
    · rename_i k' c hs
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst hc
        exact ⟨by simp only [upperOf, hs, and_self, ite_true], single_lt _ hs⟩
      · cases h
    · cases h
  | eq p =>
    simp only [upperB] at h
    split at h
    · rename_i k' c hs
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst hc
        exact ⟨by simp only [upperOf, hs, and_self, ite_true], single_lt _ hs⟩
      · split at h
        · rename_i hc1 hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          subst hc
          refine ⟨?_, single_lt _ hs⟩
          simp only [upperOf, hs, true_and]
          rw [ite_eq_right (by decide), ite_eq_left trivial]
        · cases h
    · cases h

/-- `lowerB` reads the bound `lowerOf` reads, on its column, at every radius. -/
theorem lowerOf_of_lowerB (r : Nat) {a : Atom} {k : Nat} {m l : Int}
    (h : lowerB a = some (k, m, l)) : lowerOf r k a = l ∧ k < a.lin.coeffs.length := by
  cases a with
  | le p =>
    simp only [lowerB] at h
    split at h
    · rename_i k' c hs
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst hc
        exact ⟨by simp only [lowerOf, hs, and_self, ite_true], single_lt _ hs⟩
      · cases h
    · cases h
  | eq p =>
    simp only [lowerB] at h
    split at h
    · rename_i k' c hs
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst hc
        refine ⟨?_, single_lt _ hs⟩
        simp only [lowerOf, hs, true_and]
        rw [ite_eq_right (by decide), ite_eq_left trivial]
      · split at h
        · rename_i hc1 hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          subst hc
          simp only [lowerOf, hs, and_self, ite_true]
          exact ⟨trivial, single_lt _ hs⟩
        · cases h
    · cases h

theorem hi_le_upperOf (r : Nat) (k : Nat) : ∀ {Γ : List Atom} {a : Atom}, a ∈ Γ →
    hi r Γ k ≤ upperOf r k a
  | _ :: Γ, a, h => by
    rw [hi_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (hi_le_upperOf r k h)

theorem lowerOf_le_lo (r : Nat) (k : Nat) : ∀ {Γ : List Atom} {a : Atom}, a ∈ Γ →
    lowerOf r k a ≤ lo r Γ k
  | _ :: Γ, a, h => by
    rw [lo_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.le_max_left _ _
    · exact Int.le_trans (lowerOf_le_lo r k h) (Int.le_max_right _ _)

theorem length_le_storeWidth : ∀ {Γ : List Atom} {a : Atom}, a ∈ Γ →
    a.lin.coeffs.length ≤ storeWidth Γ
  | _ :: Γ, a, h => by
    simp only [storeWidth, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (length_le_storeWidth h) (Nat.le_max_right _ _)

/-! ## A1: crossing bounds make the box step answer unknown -/

/-- **Crossing unit bounds**: two atoms of the store bound one column to an empty interval. -/
def Crossing (Γ : List Atom) : Prop :=
  ∃ a ∈ Γ, ∃ b ∈ Γ, ∃ (k : Nat) (m u m' l : Int),
    upperB a = some (k, m, u) ∧ lowerB b = some (k, m', l) ∧ u < l

/-- The class is closed under adding atoms (anywhere). -/
theorem Crossing.mono {Γ Δ : List Atom} (h : Crossing Γ) (hs : ∀ a ∈ Γ, a ∈ Δ) : Crossing Δ :=
  let ⟨a, ha, b, hb, k, m, u, m', l, hu, hl, hlt⟩ := h
  ⟨a, hs a ha, b, hs b hb, k, m, u, m', l, hu, hl, hlt⟩

/-- **A1.** Crossing bounds make the box step answer unknown at every radius. -/
theorem boxStep_unknown_of_crossing {Γ : List Atom} (h : Crossing Γ) (r : Nat) :
    boxStep r Γ = .unknown := by
  obtain ⟨a, ha, b, hb, k, m, u, m', l, hu, hl, hlt⟩ := h
  obtain ⟨hU, hk⟩ := upperOf_of_upperB r hu
  obtain ⟨hL, -⟩ := lowerOf_of_lowerB r hl
  have h₁ := hi_le_upperOf r k ha
  have h₂ := lowerOf_le_lo r k hb
  have hbad : badCol r Γ k = true := by
    simp only [badCol, Bool.or_eq_true, decide_eq_true_eq]
    exact .inl (.inl (by omega))
  unfold boxStep
  exact ite_eq_left (List.any_eq_true.mpr
    ⟨k, List.mem_range.mpr (Nat.lt_of_lt_of_le hk (length_le_storeWidth ha)), hbad⟩)

theorem crossing_of_pairOf {Γ : List Atom} {i j : Nat} {c : Comb} (h : pairOf Γ i j = some c) :
    Crossing Γ := by
  unfold pairOf at h
  split at h
  · rename_i k m u k' m' l hU hL
    split at h
    · rename_i hkl
      obtain ⟨rfl, hlt⟩ := hkl
      obtain ⟨a, ha, hu⟩ := Option.bind_eq_some_iff.mp hU
      obtain ⟨b, hb, hl⟩ := Option.bind_eq_some_iff.mp hL
      exact ⟨a, mem_of_nth ha, b, mem_of_nth hb, k, m, u, m', l, hu, hl, hlt⟩
    · cases h
  · cases h

/-- Every proposal of the interval closer comes from crossing bounds. -/
theorem crossing_of_intervalCloser {Γ : List Atom} {c : Comb} (h : intervalCloser Γ = some c) :
    Crossing Γ := by
  have hm : c ∈ intervalCands Γ := List.mem_of_head? h
  simp only [intervalCands, List.mem_flatMap, List.mem_filterMap] at hm
  obtain ⟨i, -, j, -, hp⟩ := hm
  exact crossing_of_pairOf hp

/-- **A1** for the interval closer: a proposal makes the box step answer unknown at every
radius. -/
theorem boxStep_unknown_of_intervalCloser {Γ : List Atom} {c : Comb}
    (h : intervalCloser Γ = some c) (r : Nat) : boxStep r Γ = .unknown :=
  boxStep_unknown_of_crossing (crossing_of_intervalCloser h) r

/-- On crossing bounds the interval closer proposes (J1, read by membership). -/
theorem intervalCloser_isSome_of_crossing {Γ : List Atom} (h : Crossing Γ) :
    ∃ c, intervalCloser Γ = some c := by
  obtain ⟨a, ha, b, hb, k, m, u, m', l, hu, hl, hlt⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  rw [← nth_eq] at hi hj
  obtain ⟨c, hc, -⟩ := intervalCloser_closes hi hu hj hl hlt
  exact ⟨c, hc⟩

/-- The interval closer proposes exactly on crossing bounds. -/
theorem intervalCloser_eq_none_iff {Γ : List Atom} : intervalCloser Γ = none ↔ ¬ Crossing Γ := by
  constructor
  · intro h hc
    obtain ⟨c, hc⟩ := intervalCloser_isSome_of_crossing hc
    rw [h] at hc; cases hc
  · intro h
    cases hc : intervalCloser Γ with
    | none => rfl
    | some c => exact absurd (crossing_of_intervalCloser hc) h

/-! ## A2: the local refinement, for any two solvers that differ only by accepted closures -/

/-- One leaf of the closer-free run against the leaf at the same position with the closer:
equal, or unresolved on the left and closed on the right. -/
def LeafRef (l l' : Leaf) : Prop := l = l' ∨ ∃ Γ, l = .unresolved Γ ∧ l' = .closed

/-- **Position by position** (L1): keeps order and multiplicity. -/
inductive Refines : List Leaf → List Leaf → Prop
  | nil : Refines [] []
  | cons {l l' : Leaf} {ls ls' : List Leaf} : LeafRef l l' → Refines ls ls' →
      Refines (l :: ls) (l' :: ls')

theorem Refines.refl : ∀ ls : List Leaf, Refines ls ls
  | [] => .nil
  | _ :: ls => .cons (.inl rfl) (Refines.refl ls)

theorem Refines.append {ls ls' ms ms' : List Leaf} (h : Refines ls ls') (h' : Refines ms ms') :
    Refines (ls ++ ms) (ls' ++ ms') := by
  induction h with
  | nil => exact h'
  | cons hl _ ih => exact .cons hl ih

theorem Refines.length_eq {ls ls' : List Leaf} (h : Refines ls ls') : ls.length = ls'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- Two solvers that agree on every store, except that where the left answers unknown the right
may propose an accepted closure. -/
def StepRef (sL sR : List Atom → Verdict) : Prop :=
  ∀ Γ, sR Γ = sL Γ ∨ (sL Γ = .unknown ∧ ∃ c, checkClose Γ c = true ∧ sR Γ = .close c)

/-- **The local refinement, generically**: equal remaining credit, and leaves related position by
position, at every depth, budget and store. -/
theorem solveW_refines {sL sR : List Atom → Verdict} (h : StepRef sL sR) :
    ∀ (d b : Nat) (Γ : List Atom), (solveW sR d b Γ).2 = (solveW sL d b Γ).2 ∧
      Refines (solveW sL d b Γ).1 (solveW sR d b Γ).1
  | 0, b, Γ => ⟨rfl, Refines.refl _⟩
  | _ + 1, 0, Γ => ⟨rfl, Refines.refl _⟩
  | d + 1, b + 1, Γ => by
    rcases h Γ with heq | ⟨hu, c, hc, hcl⟩
    · simp only [solveW, heq]
      split
      · split
        · exact solveW_refines h d b _
        · exact ⟨rfl, Refines.refl _⟩
      · rename_i x c _
        obtain ⟨e₁, r₁⟩ := solveW_refines h d b ((splitAtoms x c).1 :: Γ)
        obtain ⟨e₂, r₂⟩ := solveW_refines h d (solveW sL d b ((splitAtoms x c).1 :: Γ)).2
          ((splitAtoms x c).2 :: Γ)
        refine ⟨?_, ?_⟩
        · show (solveW sR d (solveW sR d b _).2 _).2 = _
          rw [e₁]; exact e₂
        · show Refines (_ ++ _) (_ ++ (solveW sR d (solveW sR d b _).2 _).1)
          rw [e₁]; exact r₁.append r₂
      all_goals exact ⟨rfl, Refines.refl _⟩
    · simp only [solveW, hu, hcl, hc, ite_true]
      exact ⟨by trivial, .cons (.inr ⟨Γ, rfl, rfl⟩) .nil⟩

/-- A closer whose every accepted proposal comes with crossing bounds refines the box step. -/
theorem stepRef_of_crossing (closer : List Atom → Option Comb)
    (hx : ∀ Γ c, closer Γ = some c → checkClose Γ c = true → Crossing Γ) (r : Nat) :
    StepRef (refSolver r) (refSolverC closer r) := fun Γ => by
  have hL : refSolver r Γ = boxStep r Γ := rfl
  unfold refSolverC
  split
  · rename_i c hcl
    split
    · rename_i hc
      exact .inr ⟨by rw [hL]; exact boxStep_unknown_of_crossing (hx Γ c hcl hc) r, c, hc, rfl⟩
    · exact .inl hL.symm
  · exact .inl hL.symm

/-- The interval closer refines the box step. -/
theorem stepRef_interval (r : Nat) : StepRef (refSolver r) (refSolverC intervalCloser r) :=
  stepRef_of_crossing intervalCloser (fun _ _ h _ => crossing_of_intervalCloser h) r

/-- **A2, the local refinement** (L1). At equal radius `r`, depth `d`, budget `b` and store `Γ`,
the runs with and without the interval closer return equal remaining credit, and leaf lists that
agree position by position or differ only by unresolved becoming closed. -/
theorem solveW_interval_refines (r d b : Nat) (Γ : List Atom) :
    (solveW (refSolverC intervalCloser r) d b Γ).2 = (solveW (refSolver r) d b Γ).2 ∧
      Refines (solveW (refSolver r) d b Γ).1 (solveW (refSolverC intervalCloser r) d b Γ).1 :=
  solveW_refines (stepRef_interval r) d b Γ

/-! ## A3: the first model and its position -/

theorem LeafRef.modelOf {l l' : Leaf} (h : LeafRef l l') : l.modelOf = l'.modelOf := by
  rcases h with rfl | ⟨Γ, rfl, rfl⟩ <;> rfl

theorem Refines.findSome? {ls ls' : List Leaf} (h : Refines ls ls') :
    ls.findSome? Leaf.modelOf = ls'.findSome? Leaf.modelOf := by
  induction h with
  | nil => rfl
  | cons hl _ ih => simp only [List.findSome?_cons, hl.modelOf, ih]

theorem Refines.findIdx? {ls ls' : List Leaf} (h : Refines ls ls') :
    ls.findIdx? (fun l => l.modelOf.isSome) = ls'.findIdx? (fun l => l.modelOf.isSome) := by
  induction h with
  | nil => rfl
  | cons hl _ ih => simp only [List.findIdx?_cons, hl.modelOf, ih]

/-- **A3.** The first model is the same with and without the interval closer. -/
theorem interval_first_model (r d b : Nat) (Γ : List Atom) :
    (solveW (refSolverC intervalCloser r) d b Γ).1.findSome? Leaf.modelOf =
      (solveW (refSolver r) d b Γ).1.findSome? Leaf.modelOf :=
  ((solveW_interval_refines r d b Γ).2.findSome?).symm

/-- **A3.** So is its position among the leaves. -/
theorem interval_first_model_index (r d b : Nat) (Γ : List Atom) :
    (solveW (refSolverC intervalCloser r) d b Γ).1.findIdx? (fun l => l.modelOf.isSome) =
      (solveW (refSolver r) d b Γ).1.findIdx? (fun l => l.modelOf.isSome) :=
  ((solveW_interval_refines r d b Γ).2.findIdx?).symm

/-- **A3** for the driver `solve`. -/
theorem interval_solve_first_model (r f : Nat) (Γ : List Atom) :
    (solve (refSolverC intervalCloser r) f Γ).findSome? Leaf.modelOf =
      (solve (refSolver r) f Γ).findSome? Leaf.modelOf :=
  interval_first_model r f f Γ

/-! ## Pins -/

/-- info: 'KicsLean.Linear.solveW_interval_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solveW_interval_refines
/-- info: 'KicsLean.Linear.boxStep_unknown_of_intervalCloser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms boxStep_unknown_of_intervalCloser
/-- info: 'KicsLean.Linear.interval_first_model_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms interval_first_model_index

end KicsLean.Linear
