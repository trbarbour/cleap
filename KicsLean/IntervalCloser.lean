import KicsLean.RefSolver
theorem CleapLibraryModule.KicsLean.IntervalCloser.runtime : True := trivial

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
-/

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

/-- What `upperB` promises: an accepted multiplier, `m · a = x_k - u`. -/
theorem upperB_spec {a : Atom} {k : Nat} {m u : Int} (h : upperB a = some (k, m, u)) :
    MulOK a m ∧ (∀ ρ, dot (a.lin.scale m).coeffs ρ = ρ k) ∧ (a.lin.scale m).const = -u := by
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
        refine ⟨Int.le_of_lt Int.one_pos, fun ρ => ?_, ?_⟩
        · simp only [Atom.lin, Lin.scale]; rw [dot_map_mul, single_dot _ hs ρ]; omega
        · simp only [Atom.lin, Lin.scale, Int.one_mul, Int.neg_neg]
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
        refine ⟨trivial, fun ρ => ?_, ?_⟩
        · simp only [Atom.lin, Lin.scale]; rw [dot_map_mul, single_dot _ hs ρ]; omega
        · simp only [Atom.lin, Lin.scale, Int.one_mul, Int.neg_neg]
      · split at h
        · rename_i _ hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          subst hc
          refine ⟨trivial, fun ρ => ?_, ?_⟩
          · simp only [Atom.lin, Lin.scale]; rw [dot_map_mul, single_dot _ hs ρ]; omega
          · simp only [Atom.lin, Lin.scale]; omega
        · cases h
    · cases h

/-- What `lowerB` promises: an accepted multiplier, `m · a = l - x_k`. -/
theorem lowerB_spec {a : Atom} {k : Nat} {m l : Int} (h : lowerB a = some (k, m, l)) :
    MulOK a m ∧ (∀ ρ, dot (a.lin.scale m).coeffs ρ = -ρ k) ∧ (a.lin.scale m).const = l := by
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
        refine ⟨Int.le_of_lt Int.one_pos, fun ρ => ?_, ?_⟩
        · simp only [Atom.lin, Lin.scale]; rw [dot_map_mul, single_dot _ hs ρ]; omega
        · simp only [Atom.lin, Lin.scale, Int.one_mul]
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
        refine ⟨trivial, fun ρ => ?_, ?_⟩
        · simp only [Atom.lin, Lin.scale]; rw [dot_map_mul, single_dot _ hs ρ]; omega
        · simp only [Atom.lin, Lin.scale, Int.one_mul]
      · split at h
        · rename_i _ hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          subst hc
          refine ⟨trivial, fun ρ => ?_, ?_⟩
          · simp only [Atom.lin, Lin.scale]; rw [dot_map_mul, single_dot _ hs ρ]; omega
          · simp only [Atom.lin, Lin.scale]; omega
        · cases h
    · cases h

/-- The meaning of `upperB`: every model of the atom has `x_k ≤ u`. -/
theorem upperB_holds {a : Atom} {k : Nat} {m u : Int} (h : upperB a = some (k, m, u))
    {ρ : Nat → Int} (ha : a.holds ρ) : ρ k ≤ u := by
  obtain ⟨hm, hd, hc⟩ := upperB_spec h
  have he := Lin.eval_scale ρ m a.lin
  simp only [Lin.eval, hd, hc] at he
  cases a with
  | le p =>
    simp only [Atom.holds, MulOK, Atom.lin] at ha hm he
    have : m * (dot p.coeffs ρ + p.const) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hm ha
    omega
  | eq p =>
    simp only [Atom.holds, Atom.lin, Lin.eval] at ha he
    rw [ha, Int.mul_zero] at he; omega

/-- The meaning of `lowerB`: every model of the atom has `x_k ≥ l`. -/
theorem lowerB_holds {a : Atom} {k : Nat} {m l : Int} (h : lowerB a = some (k, m, l))
    {ρ : Nat → Int} (ha : a.holds ρ) : l ≤ ρ k := by
  obtain ⟨hm, hd, hc⟩ := lowerB_spec h
  have he := Lin.eval_scale ρ m a.lin
  simp only [Lin.eval, hd, hc] at he
  cases a with
  | le p =>
    simp only [Atom.holds, MulOK, Atom.lin] at ha hm he
    have : m * (dot p.coeffs ρ + p.const) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hm ha
    omega
  | eq p =>
    simp only [Atom.holds, Atom.lin, Lin.eval] at ha he
    rw [ha, Int.mul_zero] at he; omega

/-! ## The combination of two atoms -/

theorem dot_zero_env : ∀ cs : List Int, dot cs (fun _ => 0) = 0
  | [] => rfl
  | c :: cs => by simp only [dot, Int.mul_zero, Int.zero_add, dot_zero_env cs]

/-- A coefficient list that is zero in every environment is all zeros. -/
theorem all_zero_of_dot : ∀ cs : List Int, (∀ ρ, dot cs ρ = 0) → cs.all (· == 0) = true
  | [], _ => rfl
  | c :: cs, h => by
    have h0 : c * 1 + dot cs (fun _ => 0) = 0 := h (fun i => match i with | 0 => 1 | _ + 1 => 0)
    rw [dot_zero_env, Int.add_zero, Int.mul_one] at h0
    have hcs : ∀ ρ, dot cs ρ = 0 := fun ρ => by
      have : c * 0 + dot cs ρ = 0 := h (fun i => match i with | 0 => 0 | i + 1 => ρ i)
      rwa [Int.mul_zero, Int.zero_add] at this
    subst h0
    show ((0 : Int) == 0 && cs.all (· == 0)) = true
    rw [all_zero_of_dot cs hcs]; rfl

theorem combine_cons {Γ : List Atom} {i : Nat} {a : Atom} {m : Int} (hi : nth Γ i = some a)
    (hm : MulOK a m) (c : Comb) :
    combine Γ ((i, m) :: c) = (combine Γ c).map fun q => (a.lin.scale m).add q := by
  cases hc : combine Γ c with
  | none =>
    cases a <;> simp only [combine, hi, hc, Option.map_none]
  | some q =>
    cases a with
    | le p =>
      simp only [MulOK] at hm
      simp only [combine, hi, hc, ite_eq_left hm, Option.map_some, Atom.lin]
    | eq p => simp only [combine, hi, hc, Option.map_some, Atom.lin]

/-- **The interval combination is accepted.** If atom `i` bounds `x_k` above by `u` and atom `j`
bounds it below by `l > u`, the checker accepts `[(i, m), (j, m')]`. -/
theorem pair_checkClose {Γ : List Atom} {i j k : Nat} {a b : Atom} {m m' u l : Int}
    (ha : nth Γ i = some a) (hu : upperB a = some (k, m, u))
    (hb : nth Γ j = some b) (hl : lowerB b = some (k, m', l)) (hlt : u < l) :
    checkClose Γ [(i, m), (j, m')] = true := by
  obtain ⟨hmu, hdu, hcu⟩ := upperB_spec hu
  obtain ⟨hml, hdl, hcl⟩ := lowerB_spec hl
  have h₀ : combine Γ [] = some ⟨[], 0⟩ := rfl
  have h₁ := combine_cons hb hml []
  rw [h₀, Option.map_some] at h₁
  have h₂ := combine_cons ha hmu [(j, m')]
  rw [h₁, Option.map_some] at h₂
  simp only [checkClose, h₂, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨all_zero_of_dot _ fun ρ => ?_, ?_⟩
  · simp only [Lin.add, dot_addC, hdu, hdl, dot]; omega
  · simp only [Lin.add, hcu, hcl]; omega

/-! ## The closer -/

/-- The proposal for the pair `(i, j)`: atom `i`'s unit upper bound and atom `j`'s unit lower
bound on one column, when they cross. -/
def pairOf (Γ : List Atom) (i j : Nat) : Option Comb :=
  match (nth Γ i).bind upperB, (nth Γ j).bind lowerB with
  | some (k, m, u), some (k', m', l) => if k = k' ∧ u < l then some [(i, m), (j, m')] else none
  | _, _ => none

/-- Every proposal for a pair is accepted by the checker. -/
theorem pairOf_checkClose {Γ : List Atom} {i j : Nat} {c : Comb} (h : pairOf Γ i j = some c) :
    checkClose Γ c = true := by
  unfold pairOf at h
  split at h
  · rename_i k m u k' m' l hU hL
    split at h
    · rename_i hkl
      obtain ⟨rfl, hlt⟩ := hkl
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨a, ha, hu⟩ := Option.bind_eq_some_iff.mp hU
      obtain ⟨b, hb, hl⟩ := Option.bind_eq_some_iff.mp hL
      exact pair_checkClose ha hu hb hl hlt
    · cases h
  · cases h

/-- All the proposals, in the order of the pairs `(i, j)`. -/
def intervalCands (Γ : List Atom) : List Comb :=
  (List.range Γ.length).flatMap fun i => (List.range Γ.length).filterMap (pairOf Γ i)

/-- **The interval closer** (G1): the first combination of two atoms that bound one column to an
empty interval, or nothing. -/
def intervalCloser (Γ : List Atom) : Option Comb := (intervalCands Γ).head?

/-- Every proposal of the interval closer is accepted by the checker. -/
theorem intervalCloser_checkClose {Γ : List Atom} {c : Comb} (h : intervalCloser Γ = some c) :
    checkClose Γ c = true := by
  have hm : c ∈ intervalCands Γ := List.mem_of_head? h
  simp only [intervalCands, List.mem_flatMap, List.mem_filterMap] at hm
  obtain ⟨i, -, j, -, hp⟩ := hm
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
  simp only [refSolverC, intervalCloser_none_of_models hm]

/-- **J1.** If two atoms of the store bound one column to an empty interval, the interval closer
proposes a combination that the checker accepts, and the solver closes with it at every radius. -/
theorem intervalCloser_closes {Γ : List Atom} {i j k : Nat} {a b : Atom} {m m' u l : Int}
    (ha : nth Γ i = some a) (hu : upperB a = some (k, m, u))
    (hb : nth Γ j = some b) (hl : lowerB b = some (k, m', l)) (hlt : u < l) :
    ∃ c, intervalCloser Γ = some c ∧ checkClose Γ c = true ∧
      ∀ r, refSolverC intervalCloser r Γ = .close c := by
  have hp : pairOf Γ i j = some [(i, m), (j, m')] := by
    simp only [pairOf, ha, hb, Option.bind_some, hu, hl, true_and, ite_eq_left hlt]
  have hmem : [(i, m), (j, m')] ∈ intervalCands Γ := by
    simp only [intervalCands, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    exact ⟨i, (List.getElem?_eq_some_iff.mp (nth_eq Γ _ ▸ ha)).1, j, (List.getElem?_eq_some_iff.mp (nth_eq Γ _ ▸ hb)).1, hp⟩
  cases hc : intervalCloser Γ with
  | none =>
    simp only [intervalCloser, List.head?_eq_none_iff] at hc
    rw [hc] at hmem; cases hmem
  | some c =>
    have hk := intervalCloser_checkClose hc
    exact ⟨c, rfl, hk, fun r => by simp only [refSolverC, hc, hk, ite_true]⟩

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

/-! ## Pins -/

/-- info: 'KicsLean.Linear.intervalCloser_closes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms intervalCloser_closes
/-- info: 'KicsLean.Linear.refSolverC_ne_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refSolverC_ne_close
/-- info: 'KicsLean.Linear.refSolverC_interval_of_models' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refSolverC_interval_of_models

end KicsLean.Linear
