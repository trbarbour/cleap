module

public import KicsLean.Linear
public theorem CleapLibraryModule.KicsLean.Solver.runtime : True := trivial

/-!
# KicsLean.Solver: a checked driver, projection, and one optimisation (step C1, C1.2–C1.3)

doc/TASK-C1.md, K4–K8, K14, T6–T8; doc/DESIGN.md D13, D14, Q8.

**The driver** (`solve`) runs an untrusted solver: a function from a store to a `Verdict`
(derive an atom, split on a variable, close, propose a model, or give up). Every step is
checked (`KicsLean.Linear`); a rejected step, `unknown`, or exhausted fuel leaves the store
**unresolved**, never closed (K4). One fuel counter per branch (K6). The driver theorem
(`solve_models_iff`, K5) holds for **every** solver: an environment models the store iff it
models a leaf that is not closed. So all leaves closed means no model, and a `model` leaf
carries a checked model (`solve_model_sound`).

**Projection** (`project`, K8): eliminate variable `y` through an equality whose coefficient
of `y` is `1` or `-1`, by substitution. Exact: `(∃ v, Models ρ[y ↦ v] Γ) ↔ Models ρ Γ'`
(`project_iff`). Otherwise `none`, and the caller keeps the residual (Q8): there is no
Fourier–Motzkin step, which over the integers is not exact.

**An optimisation** (`dropEntailed`, K14): drop the first atom when the rest derives it. Effect
precondition: a derivation certificate that `checkDerive` accepts. It preserves `Models`
(`dropEntailed_iff`); without the precondition it does not (`Cleap/Tests/Solver.lean`).

**What this module promises** (step I15.3, N7), beside its laws: the bodies of `Leaf.store`,
`Leaf.isClosed`, `Leaf.isUnresolved` and `update`, which state the laws, and of `solveW` and `solve`,
because the reference solver, the closers and the indexed rounds prove their own laws by the
driver's equations. Step I18.1 moved `Leaf.modelOf` and `Progress` here, the meaning of "the driver finds a
model": both are exposed, since `KicsLean.RefSolver` proves and refutes statements made with them. `project` and `dropEntailed` are hidden: `project_iff` and `dropEntailed_iff`
say all that a client needs, and the search for the pivot is private.
-/

public section

namespace KicsLean.Linear

/-! ## The driver -/

/-- What an untrusted solver proposes for a store. -/
inductive Verdict where
  | derive (a : Atom) (c : Comb)
  | split (x : Nat) (c : Int)
  | close (c : Comb)
  | model (m : List Int)
  | unknown
  deriving Repr

/-- A leaf of the driver's tree. -/
inductive Leaf where
  | closed
  | model (m : List Int) (Γ : List Atom)
  | unresolved (Γ : List Atom)
  deriving DecidableEq, Repr

namespace Leaf

/-- The store of a leaf that is not closed. -/
@[expose] def store : Leaf → Option (List Atom)
  | closed => none
  | model _ Γ => some Γ
  | unresolved Γ => some Γ

@[expose] def isClosed : Leaf → Bool
  | closed => true
  | _ => false

@[expose] def isUnresolved : Leaf → Bool
  | unresolved _ => true
  | _ => false

/-- The checked model of a leaf, if it is one. -/
@[expose] def modelOf : Leaf → Option (List Int)
  | .model m _ => some m
  | _ => none

end Leaf

/-- **The checked driver, with one work account** (W8 of doc/TASK-C1b.md). `solveW s d b Γ`
returns the leaves and the budget left. Every solver call spends one unit of the budget `b`, and
the budget left by the first child of a split is what the second child gets: one account across a
split, not one per branch. The depth `d` only makes the recursion structural; `solve` starts with
`d = b`, and since each call lowers both, the depth never runs out first. -/
@[expose] def solveW (solver : List Atom → Verdict) : Nat → Nat → List Atom → List Leaf × Nat
  | 0, b, Γ => ([.unresolved Γ], b)
  | _ + 1, 0, Γ => ([.unresolved Γ], 0)
  | d + 1, b + 1, Γ =>
    match solver Γ with
    | .derive a c => if checkDerive Γ a c then solveW solver d b (a :: Γ) else ([.unresolved Γ], b)
    | .split x c =>
      let r₁ := solveW solver d b ((splitAtoms x c).1 :: Γ)
      let r₂ := solveW solver d r₁.2 ((splitAtoms x c).2 :: Γ)
      (r₁.1 ++ r₂.1, r₂.2)
    | .close c => (if checkClose Γ c then [.closed] else [.unresolved Γ], b)
    | .model m => (if checkModel Γ m then [.model m Γ] else [.unresolved Γ], b)
    | .unknown => ([.unresolved Γ], b)

/-- **The checked driver** with budget `f`. -/
@[expose] def solve (solver : List Atom → Verdict) (f : Nat) (Γ : List Atom) : List Leaf :=
  (solveW solver f f Γ).1

/-- Every store of a leaf contains the original store. -/
theorem solveW_extends (solver : List Atom → Verdict) :
    ∀ (d b : Nat) (Γ : List Atom), ∀ l ∈ (solveW solver d b Γ).1, ∀ Δ, l.store = some Δ →
      ∀ a ∈ Γ, a ∈ Δ
  | 0, b, Γ, l, hl, Δ, hs, a, ha => by
    simp only [solveW, List.mem_singleton] at hl; subst hl
    simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
  | d + 1, 0, Γ, l, hl, Δ, hs, a, ha => by
    simp only [solveW, List.mem_singleton] at hl; subst hl
    simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
  | d + 1, b + 1, Γ, l, hl, Δ, hs, a, ha => by
    have unres : l = .unresolved Γ → a ∈ Δ := fun h => by
      subst h; simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
    simp only [solveW] at hl
    split at hl
    · split at hl
      · exact solveW_extends solver d b _ l hl Δ hs a (List.mem_cons_of_mem _ ha)
      · exact unres (List.mem_singleton.mp hl)
    · rcases List.mem_append.mp hl with hl | hl
      · exact solveW_extends solver d _ _ l hl Δ hs a (List.mem_cons_of_mem _ ha)
      · exact solveW_extends solver d _ _ l hl Δ hs a (List.mem_cons_of_mem _ ha)
    · split at hl
      · simp only [List.mem_singleton] at hl; subst hl; cases hs
      · exact unres (List.mem_singleton.mp hl)
    · split at hl
      · simp only [List.mem_singleton] at hl; subst hl
        simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
      · exact unres (List.mem_singleton.mp hl)
    · exact unres (List.mem_singleton.mp hl)

theorem solve_extends (solver : List Atom → Verdict) (f : Nat) (Γ : List Atom) :
    ∀ l ∈ solve solver f Γ, ∀ Δ, l.store = some Δ → ∀ a ∈ Γ, a ∈ Δ :=
  solveW_extends solver f f Γ

/-- The driver theorem for `solveW`, at every depth and budget. -/
theorem solveW_models (solver : List Atom → Verdict) (ρ : Nat → Int) :
    ∀ (d b : Nat) (Γ : List Atom), Models ρ Γ →
      ∃ l ∈ (solveW solver d b Γ).1, ∃ Δ, l.store = some Δ ∧ Models ρ Δ
  | 0, b, Γ, hΓ => ⟨.unresolved Γ, by simp [solveW], Γ, rfl, hΓ⟩
  | d + 1, 0, Γ, hΓ => ⟨.unresolved Γ, by simp [solveW], Γ, rfl, hΓ⟩
  | d + 1, b + 1, Γ, hΓ => by
    simp only [solveW]
    split
    · rename_i a c _
      split
      · rename_i hc
        exact solveW_models solver ρ d b (a :: Γ) (Models.cons.mpr ⟨checkDerive_sound hc hΓ, hΓ⟩)
      · exact ⟨.unresolved Γ, by simp, Γ, rfl, hΓ⟩
    · rename_i x c _
      rcases split_sound x c ρ with h | h
      · obtain ⟨l, hl, rest⟩ := solveW_models solver ρ d b _ (Models.cons.mpr ⟨h, hΓ⟩)
        exact ⟨l, List.mem_append_left _ hl, rest⟩
      · obtain ⟨l, hl, rest⟩ := solveW_models solver ρ d _ _ (Models.cons.mpr ⟨h, hΓ⟩)
        exact ⟨l, List.mem_append_right _ hl, rest⟩
    · rename_i c _
      split
      · rename_i hc; exact absurd hΓ (checkClose_sound hc ρ)
      · exact ⟨.unresolved Γ, by simp, Γ, rfl, hΓ⟩
    · rename_i m _
      split
      · exact ⟨.model m Γ, by simp, Γ, rfl, hΓ⟩
      · exact ⟨.unresolved Γ, by simp, Γ, rfl, hΓ⟩
    · exact ⟨.unresolved Γ, by simp, Γ, rfl, hΓ⟩

/-- **T6, the driver theorem** (K5), for every solver: `ρ` models the store iff it models the
store of some leaf that is not closed. Unchanged by the shared budget (W8). -/
theorem solve_models_iff (solver : List Atom → Verdict) (ρ : Nat → Int) :
    ∀ (f : Nat) (Γ : List Atom),
      Models ρ Γ ↔ ∃ l ∈ solve solver f Γ, ∃ Δ, l.store = some Δ ∧ Models ρ Δ := by
  intro f Γ
  constructor
  · exact solveW_models solver ρ f f Γ
  · rintro ⟨l, hl, Δ, hs, hΔ⟩
    exact Models.of_subset (solve_extends solver f Γ l hl Δ hs) hΔ

/-- All leaves closed: the store has no model. -/
theorem solve_all_closed (solver : List Atom → Verdict) {f : Nat} {Γ : List Atom}
    (h : (solve solver f Γ).all Leaf.isClosed = true) (ρ : Nat → Int) : ¬ Models ρ Γ := by
  intro hΓ
  obtain ⟨l, hl, Δ, hs, _⟩ := (solve_models_iff solver ρ f Γ).mp hΓ
  simp only [List.all_eq_true] at h
  have := h l hl
  cases l <;> simp_all [Leaf.isClosed, Leaf.store]

/-- A `model` leaf carries a model of the original store. -/
theorem solveW_model_sound (solver : List Atom → Verdict) :
    ∀ (d b : Nat) (Γ : List Atom) (m : List Int) (Δ : List Atom),
      Leaf.model m Δ ∈ (solveW solver d b Γ).1 → Models (envOf m) Γ
  | 0, _, _, _, _, hl => by simp [solveW] at hl
  | _ + 1, 0, _, _, _, hl => by simp [solveW] at hl
  | d + 1, b + 1, Γ, m, Δ, hl => by
    simp only [solveW] at hl
    split at hl
    · split at hl
      · exact Models.of_subset (fun a ha => List.mem_cons_of_mem _ ha)
          (solveW_model_sound solver d b _ m Δ hl)
      · simp at hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact Models.of_subset (fun a ha => List.mem_cons_of_mem _ ha)
          (solveW_model_sound solver d _ _ m Δ hl)
      · exact Models.of_subset (fun a ha => List.mem_cons_of_mem _ ha)
          (solveW_model_sound solver d _ _ m Δ hl)
    · split at hl <;> simp at hl
    · split at hl
      · rename_i hm
        simp only [List.mem_singleton, Leaf.model.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact checkModel_sound hm
      · simp at hl
    · simp at hl

theorem solve_model_sound (solver : List Atom → Verdict) (f : Nat) (Γ : List Atom) (m : List Int)
    (Δ : List Atom) (hl : Leaf.model m Δ ∈ solve solver f Γ) : Models (envOf m) Γ :=
  solveW_model_sound solver f f Γ m Δ hl

/-! ## The work account (W8, B1) -/

/-- The budget left never exceeds the budget given. -/
theorem solveW_left_le (solver : List Atom → Verdict) :
    ∀ (d b : Nat) (Γ : List Atom), (solveW solver d b Γ).2 ≤ b
  | 0, b, Γ => Nat.le_refl b
  | _ + 1, 0, Γ => Nat.le_refl 0
  | d + 1, b + 1, Γ => by
    simp only [solveW]
    split
    · split
      · exact Nat.le_succ_of_le (solveW_left_le solver d b _)
      · exact Nat.le_succ b
    · exact Nat.le_succ_of_le (Nat.le_trans (solveW_left_le solver d _ _)
        (solveW_left_le solver d b _))
    · exact Nat.le_succ b
    · exact Nat.le_succ b
    · exact Nat.le_succ b

/-- **B1, leaves.** The leaves number at most the budget spent plus one. Each solver call spends
one unit, so the solver calls number at most the budget spent, which is at most the budget. -/
theorem solveW_leaves_le (solver : List Atom → Verdict) :
    ∀ (d b : Nat) (Γ : List Atom),
      (solveW solver d b Γ).1.length + (solveW solver d b Γ).2 ≤ b + 1
  | 0, b, Γ => by simp [solveW]; omega
  | _ + 1, 0, Γ => by simp [solveW]
  | d + 1, b + 1, Γ => by
    simp only [solveW]
    split
    · rename_i a _ _
      split
      · have := solveW_leaves_le solver d b (a :: Γ); omega
      · simp; omega
    · rename_i x c _
      have h₁ := solveW_leaves_le solver d b ((splitAtoms x c).1 :: Γ)
      have h₂ := solveW_leaves_le solver d (solveW solver d b ((splitAtoms x c).1 :: Γ)).2
        ((splitAtoms x c).2 :: Γ)
      simp only [List.length_append]
      omega
    · split <;> (simp; omega)
    · split <;> (simp; omega)
    · simp; omega

/-- **B1 (`solve_leaves_le`).** With budget `f` the driver returns at most `f + 1` leaves, for
every solver; the per-branch fuel of step C1 allowed `2 ^ f`. -/
theorem solve_leaves_le (solver : List Atom → Verdict) (f : Nat) (Γ : List Atom) :
    (solve solver f Γ).length ≤ f + 1 := by
  have := solveW_leaves_le solver f f Γ
  simp only [solve]
  omega

/-! ## Projection (K8) -/

/-- `ρ` with `y` set to `v`. -/
@[expose] def update (ρ : Nat → Int) (y : Nat) (v : Int) : Nat → Int := fun i => if i = y then v else ρ i

theorem dot_update : ∀ (cs : List Int) (ρ : Nat → Int) (y : Nat) (v : Int),
    dot cs (update ρ y v) = dot cs ρ + cs.getD y 0 * (v - ρ y)
  | [], _, _, _ => by simp [dot]
  | c :: cs, ρ, 0, v => by
    have : (fun i => update ρ 0 v (i + 1)) = fun i => ρ (i + 1) := by
      funext i; exact ite_eq_right (Nat.succ_ne_zero i)
    simp only [dot]
    rw [this]
    simp only [update, ite_true, List.getD_cons_zero, Int.mul_sub]
    omega
  | c :: cs, ρ, y + 1, v => by
    have : (fun i => update ρ (y + 1) v (i + 1)) = update (fun i => ρ (i + 1)) y v := by
      funext i; simp [update]
    simp only [dot]
    rw [this, dot_update cs _ y v]
    simp only [List.getD_cons_succ]
    have h0 : update ρ (y + 1) v 0 = ρ 0 := ite_eq_right (Nat.succ_ne_zero y).symm
    rw [h0]
    omega

theorem eval_update (p : Lin) (ρ : Nat → Int) (y : Nat) (v : Int) :
    p.eval (update ρ y v) = p.eval ρ + coeffAt p y * (v - ρ y) := by
  simp only [Lin.eval, dot_update, coeffAt, nthD_eq]; omega

/-- Substitute the pivot `p` (coefficient `s = ±1` of `y`) into `q`: `q - (a s) p`, with `a`
the coefficient of `y` in `q`. -/
private def elimLin (y : Nat) (p : Lin) (s : Int) (q : Lin) : Lin := q.sub (p.scale (coeffAt q y * s))

private def elimAtom (y : Nat) (p : Lin) (s : Int) : Atom → Atom
  | .le q => .le (elimLin y p s q)
  | .eq q => .eq (elimLin y p s q)

-- Private lemmas and no equation lemmas of the hidden definitions, as in `KicsLean.Linear`.
private theorem elimLin_def (y : Nat) (p : Lin) (s : Int) (q : Lin) :
    elimLin y p s q = q.sub (p.scale (coeffAt q y * s)) := rfl
private theorem elimAtom_le (y : Nat) (p : Lin) (s : Int) (q : Lin) :
    elimAtom y p s (.le q) = .le (elimLin y p s q) := rfl
private theorem elimAtom_eq (y : Nat) (p : Lin) (s : Int) (q : Lin) :
    elimAtom y p s (.eq q) = .eq (elimLin y p s q) := rfl

private theorem coeffAt_elim {y : Nat} {p : Lin} {s : Int} (hp : coeffAt p y = s) (hs : s * s = 1) (q : Lin) :
    coeffAt (elimLin y p s q) y = 0 := by
  simp only [elimLin_def, coeffAt_sub, coeffAt_scale, hp, Int.mul_assoc, hs, Int.mul_one, Int.sub_self]

private theorem eval_elim (y : Nat) (p : Lin) (s : Int) (q : Lin) (ρ : Nat → Int) :
    (elimLin y p s q).eval ρ = q.eval ρ - coeffAt q y * s * p.eval ρ := by
  simp only [elimLin_def, Lin.eval_sub, Lin.eval_scale]

/-- The first equality whose coefficient of `y` is `1` or `-1`, its sign, and the rest. -/
private def pick (y : Nat) : List Atom → Option (Lin × Int × List Atom)
  | [] => none
  | a :: Γ =>
    match a with
    | .eq p =>
      if coeffAt p y = 1 then some (p, 1, Γ)
      else if coeffAt p y = -1 then some (p, -1, Γ)
      else (pick y Γ).map fun (p', s, r) => (p', s, a :: r)
    | .le _ => (pick y Γ).map fun (p', s, r) => (p', s, a :: r)

private theorem pick_eq (y : Nat) (p : Lin) (Γ : List Atom) : pick y (.eq p :: Γ) =
    if coeffAt p y = 1 then some (p, 1, Γ)
    else if coeffAt p y = -1 then some (p, -1, Γ)
    else (pick y Γ).map fun (p', s, r) => (p', s, .eq p :: r) := rfl

private theorem pick_spec (y : Nat) : ∀ (Γ : List Atom) {p : Lin} {s : Int} {r : List Atom},
    pick y Γ = some (p, s, r) →
      Atom.eq p ∈ Γ ∧ coeffAt p y = s ∧ s * s = 1 ∧ (∀ a ∈ r, a ∈ Γ) ∧ (∀ a ∈ Γ, a = .eq p ∨ a ∈ r)
  | [], _, _, _, h => by cases h
  | a :: Γ, p, s, r, h => by
    have tail : ∀ {p' s' r'}, (pick y Γ).map (fun (p', s, r) => (p', s, a :: r)) = some (p', s', r') →
        Atom.eq p' ∈ a :: Γ ∧ coeffAt p' y = s' ∧ s' * s' = 1 ∧ (∀ b ∈ r', b ∈ a :: Γ) ∧
          (∀ b ∈ a :: Γ, b = .eq p' ∨ b ∈ r') := by
      intro p' s' r' h'
      cases hq : pick y Γ with
      | none => simp [hq] at h'
      | some t =>
        obtain ⟨p'', s'', r''⟩ := t
        simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl⟩ := h'
        obtain ⟨h1, h2, h3, h4, h5⟩ := pick_spec y Γ hq
        refine ⟨List.mem_cons_of_mem _ h1, h2, h3, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h4 b hb)
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Or.inr List.mem_cons_self
          · rcases h5 b hb with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)
    cases a with
    | le q => exact tail h
    | eq q =>
      simp only [pick_eq] at h
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨List.mem_cons_self, h1, by decide, fun b hb => List.mem_cons_of_mem _ hb, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inl rfl
        · exact Or.inr hb
      · split at h
        · rename_i _ h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨List.mem_cons_self, h1, by decide, fun b hb => List.mem_cons_of_mem _ hb, ?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Or.inl rfl
          · exact Or.inr hb
        · exact tail h

/-- **Projection** of `y` out of `Γ` through a unit-coefficient equality, or `none`. -/
def project (y : Nat) (Γ : List Atom) : Option (List Atom) :=
  (pick y Γ).map fun (p, s, r) => r.map (elimAtom y p s)

private theorem holds_elim_iff {y : Nat} {p : Lin} {s : Int} {ρ : Nat → Int} (hp0 : p.eval ρ = 0) (a : Atom) :
    (elimAtom y p s a).holds ρ ↔ a.holds ρ := by
  cases a with
  | le q => simp only [elimAtom_le, Atom.holds, eval_elim, hp0, Int.mul_zero, Int.sub_zero]
  | eq q => simp only [elimAtom_eq, Atom.holds, eval_elim, hp0, Int.mul_zero, Int.sub_zero]

private theorem holds_update_of_coeff_zero {y : Nat} {ρ : Nat → Int} {v : Int} {a : Atom}
    (h : coeffAt a.lin y = 0) : a.holds (update ρ y v) ↔ a.holds ρ := by
  cases a with
  | le q => simp only [Atom.lin] at h; simp only [Atom.holds, eval_update, h, Int.zero_mul, Int.add_zero]
  | eq q => simp only [Atom.lin] at h; simp only [Atom.holds, eval_update, h, Int.zero_mul, Int.add_zero]

private theorem coeffAt_elimAtom {y : Nat} {p : Lin} {s : Int} (hp : coeffAt p y = s) (hs : s * s = 1)
    (a : Atom) : coeffAt (elimAtom y p s a).lin y = 0 := by
  cases a <;> exact coeffAt_elim hp hs _

/-- **T7, the projection law.** When `project` succeeds, `Γ` has a model that agrees with `ρ`
except at `y` exactly when `ρ` models the projected store, which does not mention `y`. -/
theorem project_iff {y : Nat} {Γ Γ' : List Atom} (h : project y Γ = some Γ') (ρ : Nat → Int) :
    (∃ v, Models (update ρ y v) Γ) ↔ Models ρ Γ' := by
  unfold project at h
  cases hq : pick y Γ with
  | none => simp [hq] at h
  | some t =>
    obtain ⟨p, s, r⟩ := t
    simp only [hq, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hpΓ, hps, hss, hrΓ, hΓr⟩ := pick_spec y Γ hq
    constructor
    · rintro ⟨v, hv⟩ a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hp0 : p.eval (update ρ y v) = 0 := hv (.eq p) hpΓ
      rw [← holds_update_of_coeff_zero (v := v) (coeffAt_elimAtom hps hss b), holds_elim_iff hp0]
      exact hv b (hrΓ b hb)
    · intro hΓ'
      refine ⟨ρ y - s * p.eval ρ, ?_⟩
      have hp0 : p.eval (update ρ y (ρ y - s * p.eval ρ)) = 0 := by
        rw [eval_update, hps]
        have : s * (ρ y - s * p.eval ρ - ρ y) = -(s * s * p.eval ρ) := by
          rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc]; omega
        rw [this, hss, Int.one_mul]; omega
      intro a ha
      rcases hΓr a ha with rfl | har
      · exact hp0
      · rw [← holds_elim_iff (y := y) (s := s) hp0,
          holds_update_of_coeff_zero (coeffAt_elimAtom hps hss a)]
        exact hΓ' _ (List.mem_map.mpr ⟨a, har, rfl⟩)

/-! ## An optimisation with its effect precondition (K14) -/

/-- Drop the first atom when the rest derives it (checked); otherwise leave the store. -/
def dropEntailed (c : Comb) : List Atom → List Atom
  | a :: Δ => if checkDerive Δ a c then Δ else a :: Δ
  | [] => []

private theorem dropEntailed_cons (c : Comb) (a : Atom) (Δ : List Atom) :
    dropEntailed c (a :: Δ) = if checkDerive Δ a c then Δ else a :: Δ := rfl

/-- **T8.** The optimisation preserves the model relation. -/
theorem dropEntailed_iff (c : Comb) (Γ : List Atom) (ρ : Nat → Int) :
    Models ρ (dropEntailed c Γ) ↔ Models ρ Γ := by
  cases Γ with
  | nil => rfl
  | cons a Δ =>
    simp only [dropEntailed_cons]
    split
    · rename_i hc
      exact ⟨fun h => Models.cons.mpr ⟨checkDerive_sound hc h, h⟩, fun h => (Models.cons.mp h).2⟩
    · exact Iff.rfl

end KicsLean.Linear

namespace KicsLean

open Linear

/-! ## Progress (moved from `KicsLean.SolverProgress`, step I18.1) -/

/-- **`Progress solver`**: every satisfiable list of atoms gets a checked model from some fuel on
(C4). -/
@[expose] def Progress (solver : List Atom → Verdict) : Prop :=
  ∀ Γ : List Atom, (∃ ρ, Linear.Models ρ Γ) →
    ∃ f₀, ∀ f, f₀ ≤ f → ∃ m, (solve solver f Γ).findSome? Leaf.modelOf = some m

end KicsLean
