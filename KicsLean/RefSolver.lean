module

public import KicsLean.Solver

public theorem CleapLibraryModule.KicsLean.RefSolver.runtime : True := trivial

/-!
# KicsLean.RefSolver: a reference solver with staged progress (step K2, part A1)

doc/TASK-K2.md W1–W3, H2, H3; doc/DESIGN.md D40.

The test solver of step C1 tries coordinates `0..3` and then closures, so it answers unknown on
`x = 4` at every budget and fails `Progress` (`Cleap/Tests/ResourceContracts.lean`, H1). This
module gives a reference solver that does make progress, with its effort taken as an explicit
**radius** (W2):

* `refSolver r` reads, for every column the store mentions, the bounds the store states directly
  (atoms with one non-zero coefficient, `±1`), clipped to `[-(r+1), r+1]`. It answers unknown when
  a column's interval is empty or lies outside `[-r, r]`; otherwise it splits the first column
  whose interval is not a point at its lower end, and when every column is a point it proposes
  that point as a model. Negative values are enumerated for every column; a column the store
  restricts (say `x ≥ 0`) is enumerated only where the store allows it, because its bound is read.
* **What one unit of fuel buys.** The driver spends one unit per solver call (`solveW`), and one
  call of `refSolver r` makes one split or proposes one point, reading each atom once per column.
  No call stands for an enumeration.
* **A closer** (`refSolverC closer r`): before its step, the solver may try a closure proposed by
  any function and keep it if the checker accepts it. Every theorem here holds for every closer,
  since an accepted closure never meets a satisfiable store. The box alone refutes nothing (W3
  claims no refutation); the tests give it the old solver's closures to compare rows (Y2).
* **The staged law** (W3, H2, `refSolver_staged`): for a store with a model `ρ`, the radius
  `max |ρ x|` over its columns suffices: from fuel `refFuel r Γ = 2 * (2r + 3) ^ w` on (`w` the
  store's width), the driver returns a checked model. The proof counts the cells of the clipped
  box: a split divides the cells of a store between its children (`vol_split`), and a tree that
  divides `V` cells has at most `2V - 1` calls (`ref_explore`).
* **H3** (`refSolverC_not_progress`): no single radius meets `Progress` as stated, whatever the closer. The store
  `x = r + 1` is satisfiable, and `refSolver r` answers unknown on it at once, so at every budget.
  `Progress` quantifies over one function of the store alone, with the driver's budget as the only
  thing that grows; a solver that does bounded work per call and receives no fuel can grow its
  effort only through the store. The staged law is the contract this solver meets: the stage
  supplies the radius (D40: "an explicit stage input").

Soundness is inherited from the driver (`solve_models_iff`, `solve_model_sound`), as for every
solver: nothing here is trusted.

**What this module promises** (step I18, `doc/TASK-I18.md` N3; `doc/DESIGN.md` L25). It is a Lean `module` and exposes
no body. A client that is one too has the laws: what the solver answers (`refSolverC_close_of`,
`refSolverC_boxStep_of`, `refSolverC_cases`, `refSolver_eq`, `boxStep_cases`, `boxStep_unknown_of_lt`), what a bound is
(`lo_cons`, `hi_cons`, `lowerOf_*`, `upperOf_*`), what `single` reads (`single_dot`, `single_lt`, `single_var`,
`single_neg_var`) and what the width is (`storeWidth_cons`, `length_le_storeWidth`). A legacy client sees every body.
-/

public section

namespace KicsLean.Linear

/-! ## Reading the store -/

/-- The number of columns a store mentions. -/
def storeWidth (Γ : List Atom) : Nat := Γ.foldr (fun a w => max a.lin.coeffs.length w) 0

/-- The only non-zero coefficient of a coefficient list, with its column. -/
def single : List Int → Option (Nat × Int)
  | [] => none
  | c :: cs =>
    if c = 0 then (single cs).map fun p => (p.1 + 1, p.2)
    else if cs.all (· == 0) then some (0, c) else none

private theorem single_cons (c : Int) (cs : List Int) : single (c :: cs) =
    if c = 0 then (single cs).map fun p => (p.1 + 1, p.2)
    else if cs.all (· == 0) then some (0, c) else none := rfl

theorem storeWidth_cons (a : Atom) (Γ : List Atom) :
    storeWidth (a :: Γ) = max a.lin.coeffs.length (storeWidth Γ) := by rfl

theorem length_le_storeWidth : ∀ {Γ : List Atom} {a : Atom}, a ∈ Γ →
    a.lin.coeffs.length ≤ storeWidth Γ
  | _ :: Γ, a, h => by
    rw [storeWidth_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (length_le_storeWidth h) (Nat.le_max_right _ _)

theorem single_dot : ∀ (cs : List Int) {i : Nat} {c : Int}, single cs = some (i, c) →
    ∀ ρ : Nat → Int, dot cs ρ = c * ρ i
  | [], _, _, h, _ => nomatch h
  | c₀ :: cs, i, c, h, ρ => by
    simp only [single_cons] at h
    split at h
    · rename_i h0
      obtain ⟨⟨j, c'⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [dot, h0, Int.zero_mul, Int.zero_add]
      exact single_dot cs hj _
    · split at h
      · rename_i _ hz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [dot, dot_of_all_zero cs _ hz, Int.add_zero]
      · cases h

theorem single_lt : ∀ (cs : List Int) {k : Nat} {c : Int}, single cs = some (k, c) → k < cs.length
  | [], _, _, h => nomatch h
  | c₀ :: cs, k, c, h => by
    simp only [single_cons] at h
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

theorem single_var : ∀ i : Nat, single (List.replicate i 0 ++ [1]) = some (i, 1)
  | 0 => rfl
  | i + 1 => by
    simp [List.replicate_succ, single_cons, single_var i]

theorem single_neg_var : ∀ i : Nat,
    single ((List.replicate i (0 : Int) ++ [1]).map ((-1 : Int) * ·)) = some (i, -1)
  | 0 => rfl
  | i + 1 => by
    simp only [List.replicate_succ, List.cons_append, List.map_cons, single_cons]
    rw [ite_eq_left (by decide)]
    simp only [single_neg_var i, Option.map_some]

section Bounds

variable (r : Nat)

/-- The lower bound an atom states for column `i`, or `-(r+1)` if it states none. -/
def lowerOf (i : Nat) : Atom → Int
  | .le p => match single p.coeffs with
    | some (j, c) => if j = i ∧ c = -1 then p.const else -((r : Int) + 1)
    | none => -((r : Int) + 1)
  | .eq p => match single p.coeffs with
    | some (j, c) =>
      if j = i ∧ c = 1 then -p.const else if j = i ∧ c = -1 then p.const else -((r : Int) + 1)
    | none => -((r : Int) + 1)

/-- The upper bound an atom states for column `i`, or `r+1` if it states none. -/
def upperOf (i : Nat) : Atom → Int
  | .le p => match single p.coeffs with
    | some (j, c) => if j = i ∧ c = 1 then -p.const else (r : Int) + 1
    | none => (r : Int) + 1
  | .eq p => match single p.coeffs with
    | some (j, c) =>
      if j = i ∧ c = 1 then -p.const else if j = i ∧ c = -1 then p.const else (r : Int) + 1
    | none => (r : Int) + 1

/-- The store's lower bound for column `i`, clipped below at `-(r+1)`. -/
def lo (Γ : List Atom) (i : Nat) : Int := Γ.foldr (fun a acc => max (lowerOf r i a) acc) (-((r : Int) + 1))

/-- The store's upper bound for column `i`, clipped above at `r+1`. -/
def hi (Γ : List Atom) (i : Nat) : Int := Γ.foldr (fun a acc => min (upperOf r i a) acc) ((r : Int) + 1)

theorem lo_cons (Γ : List Atom) (a : Atom) (j : Nat) : lo r (a :: Γ) j = max (lowerOf r j a) (lo r Γ j) := by rfl
theorem hi_cons (Γ : List Atom) (a : Atom) (j : Nat) : hi r (a :: Γ) j = min (upperOf r j a) (hi r Γ j) := by rfl

theorem lo_ge : ∀ (Γ : List Atom) (i : Nat), -((r : Int) + 1) ≤ lo r Γ i
  | [], _ => Int.le_refl _
  | a :: Γ, i => by
    rw [lo_cons]
    exact Int.le_trans (lo_ge Γ i) (Int.le_max_right _ _)

theorem hi_le : ∀ (Γ : List Atom) (i : Nat), hi r Γ i ≤ (r : Int) + 1
  | [], _ => Int.le_refl _
  | a :: Γ, i => by
    rw [hi_cons]
    exact Int.le_trans (Int.min_le_right _ _) (hi_le Γ i)

theorem lowerOf_le {ρ : Nat → Int} {i : Nat} (hi' : -((r : Int) + 1) ≤ ρ i) :
    ∀ a : Atom, a.holds ρ → lowerOf r i a ≤ ρ i
  | .le p, h => by
    dsimp only [lowerOf]
    split
    · rename_i j c hs
      split
      · rename_i hjc
        obtain ⟨rfl, rfl⟩ := hjc
        have := single_dot _ hs ρ
        simp only [Atom.holds, Lin.eval, this] at h
        omega
      · exact hi'
    · exact hi'
  | .eq p, h => by
    dsimp only [lowerOf]
    split
    · rename_i j c hs
      have := single_dot _ hs ρ
      simp only [Atom.holds, Lin.eval, this] at h
      split
      · rename_i hjc; obtain ⟨rfl, rfl⟩ := hjc; omega
      · split
        · rename_i _ hjc; obtain ⟨rfl, rfl⟩ := hjc; omega
        · exact hi'
    · exact hi'

theorem le_upperOf {ρ : Nat → Int} {i : Nat} (hi' : ρ i ≤ (r : Int) + 1) :
    ∀ a : Atom, a.holds ρ → ρ i ≤ upperOf r i a
  | .le p, h => by
    dsimp only [upperOf]
    split
    · rename_i j c hs
      split
      · rename_i hjc
        obtain ⟨rfl, rfl⟩ := hjc
        have := single_dot _ hs ρ
        simp only [Atom.holds, Lin.eval, this] at h
        omega
      · exact hi'
    · exact hi'
  | .eq p, h => by
    dsimp only [upperOf]
    split
    · rename_i j c hs
      have := single_dot _ hs ρ
      simp only [Atom.holds, Lin.eval, this] at h
      split
      · rename_i hjc; obtain ⟨rfl, rfl⟩ := hjc; omega
      · split
        · rename_i _ hjc; obtain ⟨rfl, rfl⟩ := hjc; omega
        · exact hi'
    · exact hi'

/-- A model inside the clipped range lies between the store's bounds. -/
theorem lo_le_of_models {ρ : Nat → Int} {i : Nat} (hi' : -((r : Int) + 1) ≤ ρ i) :
    ∀ Γ : List Atom, Models ρ Γ → lo r Γ i ≤ ρ i
  | [], _ => hi'
  | a :: Γ, h => by
    rw [lo_cons]
    have h' := Models.cons.mp h
    exact Int.max_le.mpr ⟨lowerOf_le r hi' a h'.1, lo_le_of_models hi' Γ h'.2⟩

theorem le_hi_of_models {ρ : Nat → Int} {i : Nat} (hi' : ρ i ≤ (r : Int) + 1) :
    ∀ Γ : List Atom, Models ρ Γ → ρ i ≤ hi r Γ i
  | [], _ => hi'
  | a :: Γ, h => by
    rw [hi_cons]
    have h' := Models.cons.mp h
    exact Int.le_min.mpr ⟨le_upperOf r hi' a h'.1, le_hi_of_models hi' Γ h'.2⟩

theorem hi_le_upperOf (k : Nat) : ∀ {Γ : List Atom} {a : Atom}, a ∈ Γ →
    hi r Γ k ≤ upperOf r k a
  | _ :: Γ, a, h => by
    rw [hi_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (hi_le_upperOf k h)

theorem lowerOf_le_lo (k : Nat) : ∀ {Γ : List Atom} {a : Atom}, a ∈ Γ →
    lowerOf r k a ≤ lo r Γ k
  | _ :: Γ, a, h => by
    rw [lo_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.le_max_left _ _
    · exact Int.le_trans (lowerOf_le_lo k h) (Int.le_max_right _ _)

/-! What an atom with one coefficient `1` or `-1` states for that column. -/

theorem upperOf_of_single_one {a : Atom} {k : Nat} (h : single a.lin.coeffs = some (k, 1)) :
    upperOf r k a = -a.lin.const := by
  cases a <;> (dsimp only [Atom.lin] at h ⊢; dsimp only [upperOf]; simp only [h, and_self, ite_true])

theorem lowerOf_of_single_neg_one {a : Atom} {k : Nat} (h : single a.lin.coeffs = some (k, -1)) :
    lowerOf r k a = a.lin.const := by
  cases a with
  | le p => dsimp only [Atom.lin] at h ⊢; dsimp only [lowerOf]; simp only [h, and_self, ite_true]
  | eq p =>
    dsimp only [Atom.lin] at h ⊢; dsimp only [lowerOf]; simp only [h, true_and]
    rw [ite_eq_right (by decide), ite_eq_left trivial]

theorem upperOf_eq_of_single_neg_one {p : Lin} {k : Nat} (h : single p.coeffs = some (k, -1)) :
    upperOf r k (.eq p) = p.const := by
  dsimp only [upperOf]; simp only [h, true_and]
  rw [ite_eq_right (by decide), ite_eq_left trivial]

theorem lowerOf_eq_of_single_one {p : Lin} {k : Nat} (h : single p.coeffs = some (k, 1)) :
    lowerOf r k (.eq p) = -p.const := by
  dsimp only [lowerOf]; simp only [h, and_self, ite_true]

end Bounds

/-! ## The solver -/

/-- Column `i` has an empty interval, or one outside `[-r, r]`. -/
def badCol (r : Nat) (Γ : List Atom) (i : Nat) : Bool :=
  decide (hi r Γ i < lo r Γ i) || decide ((r : Int) < lo r Γ i) || decide (hi r Γ i < -(r : Int))

/-- **One step of the box enumeration** with radius `r`: unknown outside the box, else split the
first open column at its lower bound, else propose the point. -/
def boxStep (r : Nat) (Γ : List Atom) : Verdict :=
  if (List.range (storeWidth Γ)).any (badCol r Γ) then .unknown
  else match (List.range (storeWidth Γ)).find? (fun i => decide (lo r Γ i < hi r Γ i)) with
    | some i => .split i (lo r Γ i)
    | none => .model ((List.range (storeWidth Γ)).map (lo r Γ))

/-- **The reference solver with a closer**: if `closer` proposes a closure that the checker
accepts, close; otherwise take one step of the box enumeration. The closer is any function: the
staged law holds for all of them, since an accepted closure never meets a satisfiable store. -/
def refSolverC (closer : List Atom → Option Comb) (r : Nat) (Γ : List Atom) : Verdict :=
  match closer Γ with
  | some c => if checkClose Γ c then .close c else boxStep r Γ
  | none => boxStep r Γ

/-- **The reference solver** with radius `r`: the box enumeration alone. -/
def refSolver (r : Nat) : List Atom → Verdict := refSolverC (fun _ => none) r

theorem refSolver_eq (r : Nat) (Γ : List Atom) : refSolver r Γ = boxStep r Γ := by rfl

/-- The solver closes with what its closer proposes, if the checker accepts it. -/
theorem refSolverC_close_of {closer : List Atom → Option Comb} {Γ : List Atom} {c : Comb}
    (h : closer Γ = some c) (hc : checkClose Γ c = true) (r : Nat) :
    refSolverC closer r Γ = .close c := by
  dsimp only [refSolverC]
  simp only [h, hc, ite_true]

/-- With no accepted proposal the solver takes the box step. -/
theorem refSolverC_boxStep_of {closer : List Atom → Option Comb} {Γ : List Atom}
    (h : ∀ c, closer Γ = some c → checkClose Γ c ≠ true) (r : Nat) :
    refSolverC closer r Γ = boxStep r Γ := by
  unfold refSolverC
  split
  · rename_i c hc
    exact ite_eq_right (h c hc)
  · rfl

theorem refSolverC_cases (closer : List Atom → Option Comb) (r : Nat) (Γ : List Atom) :
    (∃ c, checkClose Γ c = true ∧ refSolverC closer r Γ = .close c) ∨
    refSolverC closer r Γ = boxStep r Γ := by
  unfold refSolverC
  split
  · rename_i c _
    split
    · rename_i h; exact .inl ⟨c, h, rfl⟩
    · exact .inr rfl
  · exact .inr rfl

/-- The three answers of `boxStep`, with what the proofs need of each. -/
theorem boxStep_cases (r : Nat) (Γ : List Atom) :
    (boxStep r Γ = .unknown ∧ ∃ i < storeWidth Γ, badCol r Γ i = true) ∨
    (∃ i, i < storeWidth Γ ∧ lo r Γ i < hi r Γ i ∧ boxStep r Γ = .split i (lo r Γ i)) ∨
    ((∀ i < storeWidth Γ, lo r Γ i = hi r Γ i) ∧
      boxStep r Γ = .model ((List.range (storeWidth Γ)).map (lo r Γ))) := by
  unfold boxStep
  split
  · rename_i h
    obtain ⟨i, hi', hb⟩ := List.any_eq_true.mp h
    exact .inl ⟨rfl, i, List.mem_range.mp hi', hb⟩
  · rename_i h
    split
    · rename_i i hf
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      exact .inr (.inl ⟨i, List.mem_range.mp hm, of_decide_eq_true hp, rfl⟩)
    · rename_i hf
      refine .inr (.inr ⟨fun i hi' => ?_, rfl⟩)
      have h1 : ¬ (lo r Γ i < hi r Γ i) := fun hlt => by
        have := List.find?_eq_none.mp hf i (List.mem_range.mpr hi')
        simp only [decide_eq_true_eq] at this
        exact this hlt
      have h2 : badCol r Γ i = false := by
        cases hb : badCol r Γ i
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi', hb⟩) h
      dsimp only [badCol] at h2
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
      omega

/-- A column whose bounds cross makes the box step answer unknown. -/
theorem boxStep_unknown_of_lt {r : Nat} {Γ : List Atom} {i : Nat} (hi' : i < storeWidth Γ)
    (h : hi r Γ i < lo r Γ i) : boxStep r Γ = .unknown := by
  have hbad : badCol r Γ i = true := by
    dsimp only [badCol]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact .inl (.inl h)
  unfold boxStep
  exact ite_eq_left (List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi', hbad⟩)

/-! ## Cells of the clipped box -/

/-- `∏_{i<n} f i`. -/
def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodTo f n * f n

private theorem prodTo_succ (f : Nat → Nat) (n : Nat) : prodTo f (n + 1) = prodTo f n * f n := rfl

theorem prodTo_congr {f g : Nat → Nat} : ∀ n, (∀ i < n, f i = g i) → prodTo f n = prodTo g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodTo_succ]
    rw [prodTo_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem prodTo_split {f f₁ f₂ : Nat → Nat} {i : Nat} (hs : f₁ i + f₂ i = f i)
    (h₁ : ∀ j, j ≠ i → f₁ j = f j) (h₂ : ∀ j, j ≠ i → f₂ j = f j) :
    ∀ n, i < n → prodTo f₁ n + prodTo f₂ n = prodTo f n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [prodTo_succ]
    by_cases hn : i = n
    · subst hn
      rw [prodTo_congr i (g := f) (fun j hj => h₁ j (by omega)),
        prodTo_congr i (f := f₂) (g := f) (fun j hj => h₂ j (by omega)), ← hs, Nat.mul_add]
    · rw [prodTo_split hs h₁ h₂ n (by omega) |>.symm, h₁ n (Ne.symm hn), h₂ n (Ne.symm hn),
        Nat.add_mul]

theorem prodTo_pos {f : Nat → Nat} : ∀ n, (∀ i < n, 0 < f i) → 0 < prodTo f n
  | 0, _ => Nat.one_pos
  | n + 1, h => Nat.mul_pos (prodTo_pos n (fun i hi => h i (by omega))) (h n (by omega))

theorem prodTo_zero {f : Nat → Nat} {j : Nat} : ∀ {n}, j < n → f j = 0 → prodTo f n = 0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, h0 => by
    simp only [prodTo_succ]
    by_cases hn : j = n
    · subst hn; rw [h0, Nat.mul_zero]
    · rw [prodTo_zero (n := n) (by omega) h0, Nat.zero_mul]

theorem prodTo_le_pow {f : Nat → Nat} {k : Nat} : ∀ n, (∀ i < n, f i ≤ k) → prodTo f n ≤ k ^ n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    simp only [prodTo_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (prodTo_le_pow n (fun i hi => h i (by omega))) (h n (by omega))

/-- The number of values left for column `i`. -/
def len (r : Nat) (Γ : List Atom) (i : Nat) : Nat := (hi r Γ i - lo r Γ i + 1).toNat

/-- The number of cells of the clipped box the store leaves. -/
def vol (r : Nat) (Γ : List Atom) : Nat := prodTo (len r Γ) (storeWidth Γ)

/-- **The fuel radius `r` costs** on a store of width `w`: `2 * (2r + 3) ^ w`. -/
def refFuel (r : Nat) (Γ : List Atom) : Nat := 2 * (2 * r + 3) ^ storeWidth Γ

theorem vol_le (r : Nat) (Γ : List Atom) : vol r Γ ≤ (2 * r + 3) ^ storeWidth Γ :=
  prodTo_le_pow _ fun i _ => by
    have := lo_ge r Γ i; have := hi_le r Γ i
    dsimp only [len]; omega

/-! ## A split divides the cells -/

theorem storeWidth_cons_le {a : Atom} {Γ : List Atom} (h : a.lin.coeffs.length ≤ storeWidth Γ) :
    storeWidth (a :: Γ) = storeWidth Γ := by
  rw [storeWidth_cons]
  exact Nat.max_eq_right h

theorem storeWidth_split₁ {i : Nat} {Γ : List Atom} (hi' : i < storeWidth Γ) (c : Int) :
    storeWidth ((splitAtoms i c).1 :: Γ) = storeWidth Γ := by
  apply storeWidth_cons_le
  rw [split₁_eq]; simp only [Atom.lin, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]; omega

theorem storeWidth_split₂ {i : Nat} {Γ : List Atom} (hi' : i < storeWidth Γ) (c : Int) :
    storeWidth ((splitAtoms i c).2 :: Γ) = storeWidth Γ := by
  apply storeWidth_cons_le
  rw [split₂_eq]; simp only [Atom.lin, List.length_map, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]; omega

section Split

variable (r : Nat) (Γ : List Atom) (i : Nat) (c : Int)

theorem lowerOf_split₁ (j : Nat) : lowerOf r j (splitAtoms i c).1 = -((r : Int) + 1) := by
  rw [split₁_eq]
  dsimp only [lowerOf]; simp only [single_var]
  rw [ite_eq_right (fun h => absurd h.2 (by decide))]

theorem upperOf_split₁ (j : Nat) :
    upperOf r j (splitAtoms i c).1 = if i = j then c else (r : Int) + 1 := by
  rw [split₁_eq]
  dsimp only [upperOf]; simp only [single_var]
  by_cases h : i = j
  · rw [ite_eq_left (by simp [h]), ite_eq_left h, Int.neg_neg]
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]

theorem lowerOf_split₂ (j : Nat) :
    lowerOf r j (splitAtoms i c).2 = if i = j then c + 1 else -((r : Int) + 1) := by
  rw [split₂_eq]
  dsimp only [lowerOf]; simp only [single_neg_var]
  by_cases h : i = j
  · rw [ite_eq_left (by simp [h]), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]

theorem upperOf_split₂ (j : Nat) : upperOf r j (splitAtoms i c).2 = (r : Int) + 1 := by
  rw [split₂_eq]
  dsimp only [upperOf]; simp only [single_neg_var]
  rw [ite_eq_right (fun h => absurd h.2 (by decide))]

theorem lo_split₁ (j : Nat) : lo r ((splitAtoms i c).1 :: Γ) j = lo r Γ j := by
  rw [lo_cons, lowerOf_split₁]
  exact Int.max_eq_right (lo_ge r Γ j)

theorem hi_split₁ (j : Nat) :
    hi r ((splitAtoms i c).1 :: Γ) j = if i = j then min c (hi r Γ j) else hi r Γ j := by
  rw [hi_cons, upperOf_split₁]
  split
  · rfl
  · exact Int.min_eq_right (hi_le r Γ j)

theorem lo_split₂ (j : Nat) :
    lo r ((splitAtoms i c).2 :: Γ) j = if i = j then max (c + 1) (lo r Γ j) else lo r Γ j := by
  rw [lo_cons, lowerOf_split₂]
  split
  · rfl
  · exact Int.max_eq_right (lo_ge r Γ j)

theorem hi_split₂ (j : Nat) : hi r ((splitAtoms i c).2 :: Γ) j = hi r Γ j := by
  rw [hi_cons, upperOf_split₂]
  exact Int.min_eq_right (hi_le r Γ j)

/-- **A split at the lower bound of an open column divides the cells** between the children, and
leaves each child at least one. -/
theorem vol_split (hi' : i < storeWidth Γ) (hlt : lo r Γ i < hi r Γ i) :
    vol r ((splitAtoms i (lo r Γ i)).1 :: Γ) + vol r ((splitAtoms i (lo r Γ i)).2 :: Γ) =
      vol r Γ ∧
    (0 < vol r Γ → 0 < vol r ((splitAtoms i (lo r Γ i)).1 :: Γ) ∧
      0 < vol r ((splitAtoms i (lo r Γ i)).2 :: Γ)) := by
  dsimp only [vol]; simp only [storeWidth_split₁ hi', storeWidth_split₂ hi']
  have hl₁ : ∀ j, len r ((splitAtoms i (lo r Γ i)).1 :: Γ) j =
      if i = j then 1 else len r Γ j := fun j => by
    dsimp only [len]; simp only [lo_split₁, hi_split₁]
    split
    · rename_i h; subst h; omega
    · rfl
  have hl₂ : ∀ j, len r ((splitAtoms i (lo r Γ i)).2 :: Γ) j =
      if i = j then (hi r Γ i - lo r Γ i).toNat else len r Γ j := fun j => by
    dsimp only [len]; simp only [lo_split₂, hi_split₂]
    split
    · rename_i h; subst h; omega
    · rfl
  refine ⟨prodTo_split (i := i) ?_ (fun j hj => ?_) (fun j hj => ?_) _ hi', fun hp => ⟨?_, ?_⟩⟩
  · rw [hl₁, hl₂]; dsimp only [len]; simp only [ite_true]; omega
  · rw [hl₁, ite_eq_right (Ne.symm hj)]
  · rw [hl₂, ite_eq_right (Ne.symm hj)]
  · refine prodTo_pos _ fun j hj => ?_
    rw [hl₁]; split
    · exact Nat.one_pos
    · exact Nat.pos_of_ne_zero fun h0 => by
        have := prodTo_zero hj h0; omega
  · refine prodTo_pos _ fun j hj => ?_
    rw [hl₂]; split
    · rename_i h; subst h; omega
    · exact Nat.pos_of_ne_zero fun h0 => by
        have := prodTo_zero hj h0; omega

end Split

/-! ## The driver on the reference solver -/

theorem solveW_le (solver : List Atom → Verdict) :
    ∀ (d b : Nat) (Γ : List Atom), (solveW solver d b Γ).2 ≤ b
  | 0, b, _ => Nat.le_refl b
  | _ + 1, 0, _ => Nat.le_refl 0
  | d + 1, b + 1, Γ => by
    simp only [solveW]
    split
    · split
      · exact Nat.le_succ_of_le (solveW_le solver d b _)
      · exact Nat.le_succ b
    · exact Nat.le_succ_of_le (Nat.le_trans (solveW_le solver d _ _) (solveW_le solver d b _))
    · exact Nat.le_succ b
    · exact Nat.le_succ b
    · exact Nat.le_succ b

/-- Every atom of a store mentions only columns below its width. -/
theorem atomsWithin_storeWidth (Γ : List Atom) : atomsWithin (storeWidth Γ) Γ = true :=
  atomsWithin_iff.mpr fun _ ha => length_le_storeWidth ha

/-- The point a model in the box pins, as a list, models the store. -/
theorem checkModel_point {r : Nat} {Γ : List Atom} {ρ : Nat → Int} (hm : Models ρ Γ)
    (hpt : ∀ i < storeWidth Γ, lo r Γ i = ρ i) :
    checkModel Γ ((List.range (storeWidth Γ)).map (lo r Γ)) = true := by
  have hagree : ∀ k, k < storeWidth Γ → envOf ((List.range (storeWidth Γ)).map (lo r Γ)) k = ρ k :=
    fun k hk => by
      simp only [envOf, nthD_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some]
      exact hpt k hk
  exact checkModel_iff.mpr ((models_congr (atomsWithin_storeWidth Γ) hagree).mpr hm)

/-- **Exploration.** On a store whose clipped box has `V ≥ 1` cells, a budget of `2V - 1` calls
is enough: the driver gives back at least the rest, and if a model lies in `[-r, r]` on every
column, one leaf carries a checked model. -/
theorem ref_explore (closer : List Atom → Option Comb) (r : Nat) :
    ∀ (d b : Nat) (Γ : List Atom), 0 < vol r Γ →
    2 * vol r Γ - 1 ≤ b → b ≤ d →
    b - (2 * vol r Γ - 1) ≤ (solveW (refSolverC closer r) d b Γ).2 ∧
    (∀ ρ : Nat → Int, Models ρ Γ → (∀ i < storeWidth Γ, -(r : Int) ≤ ρ i ∧ ρ i ≤ r) →
      ∃ m Δ, Leaf.model m Δ ∈ (solveW (refSolverC closer r) d b Γ).1)
  | 0, b, Γ, hv, hb, hd => by exfalso; omega
  | _ + 1, 0, Γ, hv, hb, hd => by exfalso; omega
  | d + 1, b + 1, Γ, hv, hb, hd => by
    rcases refSolverC_cases closer r Γ with ⟨c, hc, hs⟩ | hbox
    · simp only [solveW, hs, hc, ite_true]
      exact ⟨by omega, fun ρ hm _ => absurd hm (checkClose_sound hc ρ)⟩
    rcases boxStep_cases r Γ with ⟨hs, i, hi', hbad⟩ | ⟨i, hi', hlt, hs⟩ | ⟨hpt, hs⟩
    all_goals rw [← hbox] at hs
    · simp only [solveW, hs]
      refine ⟨by omega, fun ρ hm hbox => ?_⟩
      exfalso
      have h1 := lo_le_of_models r (i := i) (by have := hbox i hi'; omega) Γ hm
      have h2 := le_hi_of_models r (i := i) (by have := hbox i hi'; omega) Γ hm
      have := hbox i hi'
      dsimp only [badCol] at hbad
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      omega
    · obtain ⟨hsum, hpos⟩ := vol_split r Γ i hi' hlt
      obtain ⟨hp₁, hp₂⟩ := hpos hv
      clear hpos
      have e₁ := ref_explore closer r d b _ hp₁ (by omega) (by omega)
      have hle₁ := solveW_le (refSolverC closer r) d b ((splitAtoms i (lo r Γ i)).1 :: Γ)
      have e₂ := ref_explore closer r d
        (solveW (refSolverC closer r) d b ((splitAtoms i (lo r Γ i)).1 :: Γ)).2 _
        hp₂ (by omega) (by omega)
      simp only [solveW, hs]
      refine ⟨by omega, fun ρ hm hbox => ?_⟩
      rcases split_sound i (lo r Γ i) ρ with h | h
      · obtain ⟨m, Δ, hl⟩ := e₁.2 ρ (Models.cons.mpr ⟨h, hm⟩)
          (by rw [storeWidth_split₁ hi']; exact hbox)
        exact ⟨m, Δ, List.mem_append_left _ hl⟩
      · obtain ⟨m, Δ, hl⟩ := e₂.2 ρ (Models.cons.mpr ⟨h, hm⟩)
          (by rw [storeWidth_split₂ hi']; exact hbox)
        exact ⟨m, Δ, List.mem_append_right _ hl⟩
    · simp only [solveW, hs]
      refine ⟨by omega, fun ρ hm hbox => ?_⟩
      have hp : ∀ i < storeWidth Γ, lo r Γ i = ρ i := fun i hi' => by
        have h1 := lo_le_of_models r (i := i) (by have := hbox i hi'; omega) Γ hm
        have h2 := le_hi_of_models r (i := i) (by have := hbox i hi'; omega) Γ hm
        have := hpt i hi'
        omega
      rw [ite_eq_left (checkModel_point hm hp)]
      exact ⟨_, _, List.mem_singleton_self _⟩

theorem findSome?_model : ∀ {ls : List Leaf} {m : List Int} {Δ : List Atom},
    Leaf.model m Δ ∈ ls → ∃ m', ls.findSome? Leaf.modelOf = some m'
  | [], _, _, h => nomatch h
  | l :: ls, m, Δ, h => by
    cases l with
    | model m' Γ => exact ⟨m', rfl⟩
    | closed =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact findSome?_model (ls := ls) h
    | unresolved Γ =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact findSome?_model (ls := ls) h

/-- **H2, the staged law** (W3). For a store with a model `ρ`, the radius `max |ρ x|` over the
store's columns suffices: from fuel `refFuel r Γ` on, the driver returns a checked model. -/
theorem refSolverC_staged (closer : List Atom → Option Comb) {r : Nat} {Γ : List Atom}
    {ρ : Nat → Int} (hm : Models ρ Γ) (hbox : ∀ i < storeWidth Γ, (ρ i).natAbs ≤ r) :
    ∀ f, refFuel r Γ ≤ f → ∃ m, (solve (refSolverC closer r) f Γ).findSome? Leaf.modelOf = some m := by
  intro f hf
  have hb : ∀ i < storeWidth Γ, -(r : Int) ≤ ρ i ∧ ρ i ≤ r := fun i hi' => by
    have := hbox i hi'; exact ⟨by omega, by omega⟩
  have hv : 0 < vol r Γ := prodTo_pos _ fun i hi' => by
    have h1 := lo_le_of_models r (i := i) (by have := hb i hi'; omega) Γ hm
    have h2 := le_hi_of_models r (i := i) (by have := hb i hi'; omega) Γ hm
    dsimp only [len]; omega
  have := vol_le r Γ
  dsimp only [refFuel] at hf
  obtain ⟨m, Δ, hl⟩ := (ref_explore closer r f f Γ hv (by omega) (Nat.le_refl f)).2 ρ hm hb
  exact findSome?_model hl

/-- **H2** for the reference solver without a closer. -/
theorem refSolver_staged {r : Nat} {Γ : List Atom} {ρ : Nat → Int} (hm : Models ρ Γ)
    (hbox : ∀ i < storeWidth Γ, (ρ i).natAbs ≤ r) :
    ∀ f, refFuel r Γ ≤ f → ∃ m, (solve (refSolver r) f Γ).findSome? Leaf.modelOf = some m :=
  refSolverC_staged _ hm hbox

/-- The leaves of a model found by the driver are checked (inherited from the driver). -/
theorem refSolverC_sound (closer : List Atom → Option Comb) (r f : Nat) (Γ : List Atom)
    {m : List Int} (h : (solve (refSolverC closer r) f Γ).findSome? Leaf.modelOf = some m) :
    Models (envOf m) Γ := by
  obtain ⟨l, hl, hm⟩ := List.exists_of_findSome?_eq_some h
  cases l with
  | model m' Δ =>
    simp only [Leaf.modelOf, Option.some.injEq] at hm
    subst hm
    exact solve_model_sound _ f Γ _ Δ hl
  | closed => cases hm
  | unresolved _ => cases hm

/-! ## H3: no single radius meets `Progress` -/

/-- A solver that answers unknown on a store leaves it unresolved at every budget. -/
theorem solve_of_unknown {solver : List Atom → Verdict} {Γ : List Atom} (h : solver Γ = .unknown) :
    ∀ f, solve solver f Γ = [.unresolved Γ]
  | 0 => rfl
  | f + 1 => by simp only [solve, solveW, h]

/-- The store `x = n`. -/
def eqStore (n : Int) : List Atom := [.eq ⟨[1], -n⟩]

theorem eqStore_lo (r : Nat) : lo r (eqStore ((r : Int) + 1)) 0 = (r : Int) + 1 := by
  show max (-(-((r : Int) + 1))) (-((r : Int) + 1)) = _
  omega

/-- The store `x = r + 1` is satisfiable. -/
theorem eqStore_sat (r : Nat) : ∃ ρ, Models ρ (eqStore ((r : Int) + 1)) :=
  ⟨fun _ => (r : Int) + 1, fun a ha => by
    dsimp only [eqStore] at ha
    simp only [List.mem_singleton] at ha
    subst ha
    simp only [Atom.holds, Lin.eval, dot]
    omega⟩

theorem eqStore_unknown (closer : List Atom → Option Comb) (r : Nat) :
    refSolverC closer r (eqStore ((r : Int) + 1)) = .unknown := by
  have hb : badCol r (eqStore ((r : Int) + 1)) 0 = true := by
    dsimp only [badCol]
    simp only [eqStore_lo, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rcases refSolverC_cases closer r (eqStore ((r : Int) + 1)) with ⟨c, hc, -⟩ | hs
  · obtain ⟨ρ, hρ⟩ := eqStore_sat r
    exact absurd hρ (checkClose_sound hc ρ)
  · rw [hs]
    unfold boxStep
    exact ite_eq_left (List.any_eq_true.mpr ⟨0, List.mem_range.mpr
      (show 0 < storeWidth (eqStore ((r : Int) + 1)) from Nat.zero_lt_one), hb⟩)

/-- **H3.** For every radius `r` and every closer, the reference solver fails `Progress`: the
satisfiable store `x = r + 1` is unknown to it at every budget. -/
theorem refSolverC_not_progress (closer : List Atom → Option Comb) (r : Nat) :
    ¬ Progress (refSolverC closer r) := by
  intro hP
  obtain ⟨f₀, hf⟩ := hP _ (eqStore_sat r)
  obtain ⟨m, hm⟩ := hf f₀ (Nat.le_refl _)
  rw [solve_of_unknown (eqStore_unknown closer r)] at hm
  cases hm

theorem refSolver_not_progress (r : Nat) : ¬ Progress (refSolver r) :=
  refSolverC_not_progress _ r

end KicsLean.Linear
