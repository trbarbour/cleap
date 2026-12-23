module

public import KicsLean.RefSolver

public theorem CleapLibraryModule.KicsLean.IntervalCloser.runtime : True := trivial

/-!
# KicsLean.IntervalCloser: a checked interval closer (step K3, part K3.1)

doc/TASK-K3.md G1–G6, J1, J2; doc/DESIGN.md D14, D40, L3, L19.

The reference solver (`KicsLean.RefSolver`) enumerates a box and reports an empty interval as
unknown: it claims no refutation. Its bounds `lo` and `hi` are **clipped at sentinels** that
depend on the radius, so their crossing is no evidence: `x = 5` at radius 3 has `lo = 5` and
`hi = 4` and a model (G4). This module adds a closer that refutes from the store alone.

* **What closes** (G1): two atoms of the store that state contradictory unit bounds on one column.
  `upperB a = some (k, m, u)` says that `m · a` is `x_k - u` (as `≤ 0`), so every model has
  `x_k ≤ u`; `lowerB b = some (k, m', l)` says that `m' · b` is `l - x_k`, so every model has
  `x_k ≥ l`. When `u < l`, the combination `[(i, m), (j, m')]` is the positive constant `l - u`.
  The closer returns the first such combination of two indices and signs, and nothing else.
* **Who decides** (G2): `checkClose`, inside `refSolverC`. The closer is a proposer; its soundness
  needs no theorem beyond `checkClose_sound`. **J1** (`intervalCloser_closes`) proves the converse
  that makes the closer useful: every proposal is accepted, so a store with two such atoms is
  closed by `refSolverC intervalCloser r` at **every** radius `r` (the radius enters nowhere).
* **Other columns** (G3): the combination mentions only the two atoms, so constraints on other
  columns do not stop it.
* **Never the sentinels** (G4): `upperB` and `lowerB` read the atoms, not `lo` and `hi`.
* **Separation** (G5): `boxStep` is unchanged and is the step on every store the closer leaves;
  on a store with a model the closer proposes nothing (`intervalCloser_none_of_models`), so the
  solver is `boxStep` there and every enumeration result is unchanged.
* **J2** (`refSolverC_ne_close`): on a store with a model, `refSolverC closer r` never answers
  `close`, for every closer and radius; for the interval closer this is also
  `refSolverC_interval_of_models`, the solver *is* the box step there.

**What this module promises** (step I18, N3). It exposes no body. `upperB_eq_some_iff`, `lowerB_eq_some_iff` and
`pairOf_eq_some_iff` say what the readers and the proposals are, and `pairOf_of_intervalCloser` where a proposal comes
from. It asks as little of others: J1 rests on `checkClose_iff`, the law of the checker, where it unfolded the checker
and the arithmetic of `Lin`.
-/

public section

namespace KicsLean.Linear

/-! ## Unit bounds an atom states -/

/-- **The unit upper bound an atom states**: column `k`, the multiplier `m` that makes the
atom's coefficient on `x_k` equal to `+1`, and the bound `u` with `x_k ≤ u` in every model. -/
def upperB : Atom → Option (Nat × Int × Int)
  | .le p => match single p.coeffs with
    | some (k, c) => if c = 1 then some (k, 1, -p.const) else none
    | none => none
  | .eq p => match single p.coeffs with
    | some (k, c) =>
      if c = 1 then some (k, 1, -p.const) else if c = -1 then some (k, -1, p.const) else none
    | none => none

/-- **The unit lower bound an atom states**: column `k`, the multiplier `m` that makes the
atom's coefficient on `x_k` equal to `-1`, and the bound `l` with `x_k ≥ l` in every model. -/
def lowerB : Atom → Option (Nat × Int × Int)
  | .le p => match single p.coeffs with
    | some (k, c) => if c = -1 then some (k, 1, p.const) else none
    | none => none
  | .eq p => match single p.coeffs with
    | some (k, c) =>
      if c = -1 then some (k, 1, p.const) else if c = 1 then some (k, -1, -p.const) else none
    | none => none

/-- A multiplier `combine` accepts for an atom: any for an equality, non-negative for `≤`. -/
def MulOK : Atom → Int → Prop
  | .le _, m => 0 ≤ m
  | .eq _, _ => True

/-- **What `upperB` says**: the atom has one coefficient, on `x_k`; it is `1`, or it is `-1` in an equality. -/
theorem upperB_eq_some_iff {a : Atom} {k : Nat} {m u : Int} : upperB a = some (k, m, u) ↔
    (single a.lin.coeffs = some (k, 1) ∧ m = 1 ∧ u = -a.lin.const) ∨
    (∃ p, a = .eq p ∧ single p.coeffs = some (k, -1) ∧ m = -1 ∧ u = p.const) := by
  cases a with
  | le p =>
    dsimp only [upperB, Atom.lin]
    cases hs : single p.coeffs with
    | none => simp
    | some x =>
      obtain ⟨k', c⟩ := x
      by_cases hc : c = 1
      · subst hc; simp only [ite_true, Option.some.injEq, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact .inl ⟨rfl, rfl, rfl⟩
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, h, _⟩)
          · exact ⟨rfl, rfl, rfl⟩
          · cases h
      · simp [hc]
  | eq p =>
    dsimp only [upperB, Atom.lin]
    cases hs : single p.coeffs with
    | none => simp [hs]
    | some x =>
      obtain ⟨k', c⟩ := x
      by_cases hc : c = 1
      · subst hc; simp only [ite_true, Option.some.injEq, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact .inl ⟨rfl, rfl, rfl⟩
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨q, h, h', _⟩)
          · exact ⟨rfl, rfl, rfl⟩
          · cases h; rw [hs] at h'; simp at h'
      · by_cases hc' : c = -1
        · subst hc'; simp only [ite_eq_right hc, ite_true, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩; exact .inr ⟨p, rfl, hs, rfl, rfl⟩
          · rintro (⟨⟨_, h⟩, _⟩ | ⟨q, h, h', rfl, rfl⟩)
            · exact absurd h hc
            · cases h; rw [hs] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩
        · simp only [ite_eq_right hc, ite_eq_right hc', Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff]
          rintro (⟨⟨_, h⟩, _⟩ | ⟨q, h, h', _⟩)
          · exact hc h
          · cases h; rw [hs] at h'; cases h'; exact hc' rfl

/-- **What `lowerB` says**: as `upperB`, with the signs exchanged. -/
theorem lowerB_eq_some_iff {a : Atom} {k : Nat} {m l : Int} : lowerB a = some (k, m, l) ↔
    (single a.lin.coeffs = some (k, -1) ∧ m = 1 ∧ l = a.lin.const) ∨
    (∃ p, a = .eq p ∧ single p.coeffs = some (k, 1) ∧ m = -1 ∧ l = -p.const) := by
  cases a with
  | le p =>
    dsimp only [lowerB, Atom.lin]
    cases hs : single p.coeffs with
    | none => simp
    | some x =>
      obtain ⟨k', c⟩ := x
      by_cases hc : c = -1
      · subst hc; simp only [ite_true, Option.some.injEq, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact .inl ⟨rfl, rfl, rfl⟩
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, h, _⟩)
          · exact ⟨rfl, rfl, rfl⟩
          · cases h
      · simp [hc]
  | eq p =>
    dsimp only [lowerB, Atom.lin]
    cases hs : single p.coeffs with
    | none => simp [hs]
    | some x =>
      obtain ⟨k', c⟩ := x
      by_cases hc : c = -1
      · subst hc; simp only [ite_true, Option.some.injEq, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact .inl ⟨rfl, rfl, rfl⟩
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨q, h, h', _⟩)
          · exact ⟨rfl, rfl, rfl⟩
          · cases h; rw [hs] at h'; simp at h'
      · by_cases hc' : c = 1
        · subst hc'; simp only [ite_eq_right hc, ite_true, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩; exact .inr ⟨p, rfl, hs, rfl, rfl⟩
          · rintro (⟨⟨_, h⟩, _⟩ | ⟨q, h, h', rfl, rfl⟩)
            · exact absurd h hc
            · cases h; rw [hs] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩
        · simp only [ite_eq_right hc, ite_eq_right hc', Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff]
          rintro (⟨⟨_, h⟩, _⟩ | ⟨q, h, h', _⟩)
          · exact hc h
          · cases h; rw [hs] at h'; cases h'; exact hc' rfl

private theorem mulOK_one : ∀ a : Atom, MulOK a 1
  | .le _ => Int.le_of_lt Int.one_pos
  | .eq _ => trivial

/-- What `upperB` promises: an accepted multiplier, `m · a = x_k - u`. -/
theorem upperB_spec {a : Atom} {k : Nat} {m u : Int} (h : upperB a = some (k, m, u)) :
    MulOK a m ∧ ∀ ρ, m * a.lin.eval ρ = ρ k - u := by
  rcases upperB_eq_some_iff.mp h with ⟨hs, rfl, rfl⟩ | ⟨p, rfl, hs, rfl, rfl⟩
  · refine ⟨mulOK_one a, fun ρ => ?_⟩
    simp only [Lin.eval, single_dot _ hs ρ]; omega
  · refine ⟨trivial, fun ρ => ?_⟩
    simp only [Atom.lin, Lin.eval, single_dot _ hs ρ]; omega

/-- What `lowerB` promises: an accepted multiplier, `m · a = l - x_k`. -/
theorem lowerB_spec {a : Atom} {k : Nat} {m l : Int} (h : lowerB a = some (k, m, l)) :
    MulOK a m ∧ ∀ ρ, m * a.lin.eval ρ = l - ρ k := by
  rcases lowerB_eq_some_iff.mp h with ⟨hs, rfl, rfl⟩ | ⟨p, rfl, hs, rfl, rfl⟩
  · refine ⟨mulOK_one a, fun ρ => ?_⟩
    simp only [Lin.eval, single_dot _ hs ρ]; omega
  · refine ⟨trivial, fun ρ => ?_⟩
    simp only [Atom.lin, Lin.eval, single_dot _ hs ρ]; omega

/-- An accepted multiple of an atom that holds is not positive. -/
private theorem MulOK.nonpos {a : Atom} {m : Int} (hm : MulOK a m) {ρ : Nat → Int} (ha : a.holds ρ) :
    m * a.lin.eval ρ ≤ 0 := by
  cases a with
  | le p => exact Int.mul_nonpos_of_nonneg_of_nonpos hm ha
  | eq p =>
    have ha : p.eval ρ = 0 := ha
    show m * p.eval ρ ≤ 0
    rw [ha, Int.mul_zero]; exact Int.le_refl 0

/-- The meaning of `upperB`: every model of the atom has `x_k ≤ u`. -/
theorem upperB_holds {a : Atom} {k : Nat} {m u : Int} (h : upperB a = some (k, m, u))
    {ρ : Nat → Int} (ha : a.holds ρ) : ρ k ≤ u := by
  obtain ⟨hm, he⟩ := upperB_spec h
  have := hm.nonpos ha; have := he ρ; omega

/-- The meaning of `lowerB`: every model of the atom has `x_k ≥ l`. -/
theorem lowerB_holds {a : Atom} {k : Nat} {m l : Int} (h : lowerB a = some (k, m, l))
    {ρ : Nat → Int} (ha : a.holds ρ) : l ≤ ρ k := by
  obtain ⟨hm, he⟩ := lowerB_spec h
  have := hm.nonpos ha; have := he ρ; omega

/-! ## The combination of two atoms -/

/-- One more atom of the store, with an accepted multiplier. -/
private theorem MulOK.combVal {Γ : List Atom} {i : Nat} {a : Atom} {m : Int} (hm : MulOK a m)
    (hi : nth Γ i = some a) {c : Comb} {v : (Nat → Int) → Int} (h : CombVal Γ c v) :
    CombVal Γ ((i, m) :: c) (fun ρ => m * a.lin.eval ρ + v ρ) := by
  cases a with
  | le p => exact .le hi hm h
  | eq p => exact .eq hi h

/-- **The interval combination is accepted.** If atom `i` bounds `x_k` above by `u` and atom `j`
bounds it below by `l > u`, the checker accepts `[(i, m), (j, m')]`: the combination is worth `l - u`
(`checkClose_iff`, the checker's law; its body isn't used). -/
theorem pair_checkClose {Γ : List Atom} {i j k : Nat} {a b : Atom} {m m' u l : Int}
    (ha : nth Γ i = some a) (hu : upperB a = some (k, m, u))
    (hb : nth Γ j = some b) (hl : lowerB b = some (k, m', l)) (hlt : u < l) :
    checkClose Γ [(i, m), (j, m')] = true := by
  obtain ⟨hmu, heu⟩ := upperB_spec hu
  obtain ⟨hml, hel⟩ := lowerB_spec hl
  refine checkClose_iff.mpr ⟨_, l - u, hmu.combVal ha (hml.combVal hb .nil), by omega, fun ρ => ?_⟩
  have := heu ρ; have := hel ρ; omega

/-! ## The closer -/

/-- The proposal for the pair `(i, j)`: atom `i`'s unit upper bound and atom `j`'s unit lower
bound on one column, when they cross. -/
def pairOf (Γ : List Atom) (i j : Nat) : Option Comb :=
  match (nth Γ i).bind upperB, (nth Γ j).bind lowerB with
  | some (k, m, u), some (k', m', l) => if k = k' ∧ u < l then some [(i, m), (j, m')] else none
  | _, _ => none

/-- **What `pairOf` proposes**: atoms `i` and `j`, when they bound one column to an empty interval. -/
theorem pairOf_eq_some_iff {Γ : List Atom} {i j : Nat} {c : Comb} : pairOf Γ i j = some c ↔
    ∃ a b k m u m' l, nth Γ i = some a ∧ nth Γ j = some b ∧ upperB a = some (k, m, u) ∧
      lowerB b = some (k, m', l) ∧ u < l ∧ c = [(i, m), (j, m')] := by
  constructor
  · intro h
    unfold pairOf at h
    split at h
    · rename_i k m u k' m' l hU hL
      split at h
      · rename_i hkl
        obtain ⟨rfl, hlt⟩ := hkl
        obtain ⟨a, ha, hu⟩ := Option.bind_eq_some_iff.mp hU
        obtain ⟨b, hb, hl⟩ := Option.bind_eq_some_iff.mp hL
        exact ⟨a, b, k, m, u, m', l, ha, hb, hu, hl, hlt, (Option.some.inj h).symm⟩
      · cases h
    · cases h
  · rintro ⟨a, b, k, m, u, m', l, ha, hb, hu, hl, hlt, rfl⟩
    dsimp only [pairOf]
    simp only [ha, hb, Option.bind_some, hu, hl, true_and, ite_eq_left hlt]

/-- Every proposal for a pair is accepted by the checker. -/
theorem pairOf_checkClose {Γ : List Atom} {i j : Nat} {c : Comb} (h : pairOf Γ i j = some c) :
    checkClose Γ c = true := by
  obtain ⟨a, b, k, m, u, m', l, ha, hb, hu, hl, hlt, rfl⟩ := pairOf_eq_some_iff.mp h
  exact pair_checkClose ha hu hb hl hlt

/-- All the proposals, in the order of the pairs `(i, j)`. -/
def intervalCands (Γ : List Atom) : List Comb :=
  (List.range Γ.length).flatMap fun i => (List.range Γ.length).filterMap (pairOf Γ i)

/-- **The interval closer** (G1): the first combination of two atoms that bound one column to an
empty interval, or nothing. -/
def intervalCloser (Γ : List Atom) : Option Comb := (intervalCands Γ).head?

/-- Every proposal of the interval closer is one for a pair of atoms. -/
theorem pairOf_of_intervalCloser {Γ : List Atom} {c : Comb} (h : intervalCloser Γ = some c) :
    ∃ i j, pairOf Γ i j = some c := by
  have hm : c ∈ intervalCands Γ := List.mem_of_head? h
  dsimp only [intervalCands] at hm
  simp only [List.mem_flatMap, List.mem_filterMap] at hm
  obtain ⟨i, -, j, -, hp⟩ := hm
  exact ⟨i, j, hp⟩

/-- Every proposal of the interval closer is accepted by the checker. -/
theorem intervalCloser_checkClose {Γ : List Atom} {c : Comb} (h : intervalCloser Γ = some c) :
    checkClose Γ c = true := by
  obtain ⟨i, j, hp⟩ := pairOf_of_intervalCloser h
  exact pairOf_checkClose hp

/-- **G5.** On a store with a model the interval closer proposes nothing. -/
theorem intervalCloser_none_of_models {Γ : List Atom} {ρ : Nat → Int} (hm : Models ρ Γ) :
    intervalCloser Γ = none := by
  cases h : intervalCloser Γ with
  | none => rfl
  | some c => exact absurd hm (checkClose_sound (intervalCloser_checkClose h) ρ)

/-- **G5.** On a store with a model the solver with the interval closer is the box step, so the
enumeration's results are unchanged on every store with a model, at every radius. -/
theorem refSolverC_interval_of_models (r : Nat) {Γ : List Atom} {ρ : Nat → Int}
    (hm : Models ρ Γ) : refSolverC intervalCloser r Γ = boxStep r Γ := by
  exact refSolverC_boxStep_of (fun c hc => by rw [intervalCloser_none_of_models hm] at hc; cases hc) r

/-- **J1.** If two atoms of the store bound one column to an empty interval, the interval closer
proposes a combination that the checker accepts, and the solver closes with it at every radius. -/
theorem intervalCloser_closes {Γ : List Atom} {i j k : Nat} {a b : Atom} {m m' u l : Int}
    (ha : nth Γ i = some a) (hu : upperB a = some (k, m, u))
    (hb : nth Γ j = some b) (hl : lowerB b = some (k, m', l)) (hlt : u < l) :
    ∃ c, intervalCloser Γ = some c ∧ checkClose Γ c = true ∧
      ∀ r, refSolverC intervalCloser r Γ = .close c := by
  have hp : pairOf Γ i j = some [(i, m), (j, m')] :=
    pairOf_eq_some_iff.mpr ⟨a, b, k, m, u, m', l, ha, hb, hu, hl, hlt, rfl⟩
  have hmem : [(i, m), (j, m')] ∈ intervalCands Γ := by
    dsimp only [intervalCands]
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
    exact ⟨i, (List.getElem?_eq_some_iff.mp (nth_eq Γ _ ▸ ha)).1, j, (List.getElem?_eq_some_iff.mp (nth_eq Γ _ ▸ hb)).1, hp⟩
  cases hc : intervalCloser Γ with
  | none =>
    dsimp only [intervalCloser] at hc
    simp only [List.head?_eq_none_iff] at hc
    rw [hc] at hmem; cases hmem
  | some c =>
    have hk := intervalCloser_checkClose hc
    exact ⟨c, rfl, hk, refSolverC_close_of hc hk⟩

/-- **J2.** On a store with a model, the solver never answers `close`, for every closer and every
radius: an accepted closure would refute the model (`checkClose_sound`), and the box step never
closes. -/
theorem refSolverC_ne_close (closer : List Atom → Option Comb) (r : Nat) {Γ : List Atom}
    {ρ : Nat → Int} (hm : Models ρ Γ) (c : Comb) : refSolverC closer r Γ ≠ .close c := by
  intro h
  rcases refSolverC_cases closer r Γ with ⟨c', hc, -⟩ | hbox
  · exact checkClose_sound hc ρ hm
  · rw [hbox] at h
    rcases boxStep_cases r Γ with ⟨hs, -⟩ | ⟨_, _, _, hs⟩ | ⟨_, hs⟩ <;> rw [hs] at h <;> cases h

/-- **J2** for the interval closer. -/
theorem refSolverC_interval_ne_close (r : Nat) {Γ : List Atom} {ρ : Nat → Int} (hm : Models ρ Γ)
    (c : Comb) : refSolverC intervalCloser r Γ ≠ .close c :=
  refSolverC_ne_close intervalCloser r hm c

end KicsLean.Linear
