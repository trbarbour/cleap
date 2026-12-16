import KicsLean.Linear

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
-/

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
def store : Leaf → Option (List Atom)
  | closed => none
  | model _ Γ => some Γ
  | unresolved Γ => some Γ

def isClosed : Leaf → Bool
  | closed => true
  | _ => false

def isUnresolved : Leaf → Bool
  | unresolved _ => true
  | _ => false

end Leaf

/-- **The checked driver.** -/
def solve (solver : List Atom → Verdict) : Nat → List Atom → List Leaf
  | 0, Γ => [.unresolved Γ]
  | f + 1, Γ =>
    match solver Γ with
    | .derive a c => if checkDerive Γ a c then solve solver f (a :: Γ) else [.unresolved Γ]
    | .split x c => solve solver f ((splitAtoms x c).1 :: Γ) ++ solve solver f ((splitAtoms x c).2 :: Γ)
    | .close c => if checkClose Γ c then [.closed] else [.unresolved Γ]
    | .model m => if checkModel Γ m then [.model m Γ] else [.unresolved Γ]
    | .unknown => [.unresolved Γ]

/-- Every store of a leaf contains the original store. -/
theorem solve_extends (solver : List Atom → Verdict) :
    ∀ (f : Nat) (Γ : List Atom), ∀ l ∈ solve solver f Γ, ∀ Δ, l.store = some Δ → ∀ a ∈ Γ, a ∈ Δ
  | 0, Γ, l, hl, Δ, hs, a, ha => by
    simp only [solve, List.mem_singleton] at hl; subst hl
    simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
  | f + 1, Γ, l, hl, Δ, hs, a, ha => by
    simp only [solve] at hl
    split at hl
    · split at hl
      · exact solve_extends solver f _ l hl Δ hs a (List.mem_cons_of_mem _ ha)
      · simp only [List.mem_singleton] at hl; subst hl
        simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
    · rcases List.mem_append.mp hl with hl | hl
      · exact solve_extends solver f _ l hl Δ hs a (List.mem_cons_of_mem _ ha)
      · exact solve_extends solver f _ l hl Δ hs a (List.mem_cons_of_mem _ ha)
    · split at hl
      · simp only [List.mem_singleton] at hl; subst hl; cases hs
      · simp only [List.mem_singleton] at hl; subst hl
        simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
    · split at hl
      · simp only [List.mem_singleton] at hl; subst hl
        simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
      · simp only [List.mem_singleton] at hl; subst hl
        simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha
    · simp only [List.mem_singleton] at hl; subst hl
      simp only [Leaf.store, Option.some.injEq] at hs; subst hs; exact ha

/-- **T6, the driver theorem** (K5), for every solver: `ρ` models the store iff it models the
store of some leaf that is not closed. -/
theorem solve_models_iff (solver : List Atom → Verdict) (ρ : Nat → Int) :
    ∀ (f : Nat) (Γ : List Atom),
      Models ρ Γ ↔ ∃ l ∈ solve solver f Γ, ∃ Δ, l.store = some Δ ∧ Models ρ Δ := by
  intro f Γ
  constructor
  · intro hΓ
    induction f generalizing Γ with
    | zero => exact ⟨.unresolved Γ, by simp [solve], Γ, rfl, hΓ⟩
    | succ f ih =>
      simp only [solve]
      split
      · rename_i a c _
        split
        · rename_i hc
          exact ih (a :: Γ) (Models.cons.mpr ⟨checkDerive_sound hc hΓ, hΓ⟩)
        · exact ⟨.unresolved Γ, by simp, Γ, rfl, hΓ⟩
      · rename_i x c _
        rcases split_sound x c ρ with h | h
        · obtain ⟨l, hl, rest⟩ := ih _ (Models.cons.mpr ⟨h, hΓ⟩)
          exact ⟨l, List.mem_append_left _ hl, rest⟩
        · obtain ⟨l, hl, rest⟩ := ih _ (Models.cons.mpr ⟨h, hΓ⟩)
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
theorem solve_model_sound (solver : List Atom → Verdict) :
    ∀ (f : Nat) (Γ : List Atom) (m : List Int) (Δ : List Atom), Leaf.model m Δ ∈ solve solver f Γ →
      Models (envOf m) Γ := by
  intro f Γ m Δ hl
  induction f generalizing Γ with
  | zero => simp [solve] at hl
  | succ f ih =>
    simp only [solve] at hl
    split at hl
    · split at hl
      · exact Models.of_subset (fun a ha => List.mem_cons_of_mem _ ha) (ih _ hl)
      · simp at hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact Models.of_subset (fun a ha => List.mem_cons_of_mem _ ha) (ih _ hl)
      · exact Models.of_subset (fun a ha => List.mem_cons_of_mem _ ha) (ih _ hl)
    · split at hl <;> simp at hl
    · split at hl
      · rename_i hm
        simp only [List.mem_singleton, Leaf.model.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact checkModel_sound hm
      · simp at hl
    · simp at hl

/-! ## Projection (K8) -/

/-- The coefficient of variable `y`. -/
def coeffAt (p : Lin) (y : Nat) : Int := p.coeffs.getD y 0

/-- `ρ` with `y` set to `v`. -/
def update (ρ : Nat → Int) (y : Nat) (v : Int) : Nat → Int := fun i => if i = y then v else ρ i

theorem dot_update : ∀ (cs : List Int) (ρ : Nat → Int) (y : Nat) (v : Int),
    dot cs (update ρ y v) = dot cs ρ + cs.getD y 0 * (v - ρ y)
  | [], _, _, _ => by simp [dot]
  | c :: cs, ρ, 0, v => by
    have : (fun i => update ρ 0 v (i + 1)) = fun i => ρ (i + 1) := by
      funext i; exact if_neg (Nat.succ_ne_zero i)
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
    have h0 : update ρ (y + 1) v 0 = ρ 0 := if_neg (Nat.succ_ne_zero y).symm
    rw [h0]
    omega

theorem eval_update (p : Lin) (ρ : Nat → Int) (y : Nat) (v : Int) :
    p.eval (update ρ y v) = p.eval ρ + coeffAt p y * (v - ρ y) := by
  simp only [Lin.eval, dot_update, coeffAt]; omega

theorem getD_addC : ∀ (cs ds : List Int) (y : Nat), (addC cs ds).getD y 0 = cs.getD y 0 + ds.getD y 0
  | [], ds, y => by simp [addC]
  | c :: cs, [], y => by simp [addC]
  | c :: cs, d :: ds, 0 => by simp [addC]
  | c :: cs, d :: ds, y + 1 => by simp only [addC, List.getD_cons_succ]; exact getD_addC cs ds y

theorem getD_map_mul (k : Int) : ∀ (cs : List Int) (y : Nat), (cs.map (k * ·)).getD y 0 = k * cs.getD y 0
  | [], y => by simp
  | c :: cs, 0 => by simp
  | c :: cs, y + 1 => by simp only [List.map_cons, List.getD_cons_succ]; exact getD_map_mul k cs y

theorem coeffAt_sub (p q : Lin) (y : Nat) : coeffAt (p.sub q) y = coeffAt p y - coeffAt q y := by
  simp only [coeffAt, Lin.sub, Lin.add, Lin.scale, getD_addC, getD_map_mul]; omega

theorem coeffAt_scale (k : Int) (p : Lin) (y : Nat) : coeffAt (p.scale k) y = k * coeffAt p y := by
  simp only [coeffAt, Lin.scale, getD_map_mul]

/-- Substitute the pivot `p` (coefficient `s = ±1` of `y`) into `q`: `q - (a s) p`, with `a`
the coefficient of `y` in `q`. -/
def elimLin (y : Nat) (p : Lin) (s : Int) (q : Lin) : Lin := q.sub (p.scale (coeffAt q y * s))

def elimAtom (y : Nat) (p : Lin) (s : Int) : Atom → Atom
  | .le q => .le (elimLin y p s q)
  | .eq q => .eq (elimLin y p s q)

theorem coeffAt_elim {y : Nat} {p : Lin} {s : Int} (hp : coeffAt p y = s) (hs : s * s = 1) (q : Lin) :
    coeffAt (elimLin y p s q) y = 0 := by
  simp only [elimLin, coeffAt_sub, coeffAt_scale, hp, Int.mul_assoc, hs, Int.mul_one, Int.sub_self]

theorem eval_elim (y : Nat) (p : Lin) (s : Int) (q : Lin) (ρ : Nat → Int) :
    (elimLin y p s q).eval ρ = q.eval ρ - coeffAt q y * s * p.eval ρ := by
  simp only [elimLin, Lin.eval_sub, Lin.eval_scale]

/-- The first equality whose coefficient of `y` is `1` or `-1`, its sign, and the rest. -/
def pick (y : Nat) : List Atom → Option (Lin × Int × List Atom)
  | [] => none
  | a :: Γ =>
    match a with
    | .eq p =>
      if coeffAt p y = 1 then some (p, 1, Γ)
      else if coeffAt p y = -1 then some (p, -1, Γ)
      else (pick y Γ).map fun (p', s, r) => (p', s, a :: r)
    | .le _ => (pick y Γ).map fun (p', s, r) => (p', s, a :: r)

theorem pick_spec (y : Nat) : ∀ (Γ : List Atom) {p : Lin} {s : Int} {r : List Atom},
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
      simp only [pick] at h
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

theorem holds_elim_iff {y : Nat} {p : Lin} {s : Int} {ρ : Nat → Int} (hp0 : p.eval ρ = 0) (a : Atom) :
    (elimAtom y p s a).holds ρ ↔ a.holds ρ := by
  cases a with
  | le q => simp only [elimAtom, Atom.holds, eval_elim, hp0, Int.mul_zero, Int.sub_zero]
  | eq q => simp only [elimAtom, Atom.holds, eval_elim, hp0, Int.mul_zero, Int.sub_zero]

theorem holds_update_of_coeff_zero {y : Nat} {ρ : Nat → Int} {v : Int} {a : Atom}
    (h : coeffAt a.lin y = 0) : a.holds (update ρ y v) ↔ a.holds ρ := by
  cases a with
  | le q => simp only [Atom.lin] at h; simp only [Atom.holds, eval_update, h, Int.zero_mul, Int.add_zero]
  | eq q => simp only [Atom.lin] at h; simp only [Atom.holds, eval_update, h, Int.zero_mul, Int.add_zero]

theorem coeffAt_elimAtom {y : Nat} {p : Lin} {s : Int} (hp : coeffAt p y = s) (hs : s * s = 1)
    (a : Atom) : coeffAt (elimAtom y p s a).lin y = 0 := by
  cases a <;> exact coeffAt_elim hp hs _

/-- **T7, the projection law.** When `project` succeeds, `Γ` has a model that agrees with `ρ`
except at `y` exactly when `ρ` models the projected store, which does not mention `y`. -/
theorem project_iff {y : Nat} {Γ Γ' : List Atom} (h : project y Γ = some Γ') (ρ : Nat → Int) :
    (∃ v, Models (update ρ y v) Γ) ↔ Models ρ Γ' := by
  simp only [project] at h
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

/-- **T8.** The optimisation preserves the model relation. -/
theorem dropEntailed_iff (c : Comb) (Γ : List Atom) (ρ : Nat → Int) :
    Models ρ (dropEntailed c Γ) ↔ Models ρ Γ := by
  cases Γ with
  | nil => rfl
  | cons a Δ =>
    simp only [dropEntailed]
    split
    · rename_i hc
      exact ⟨fun h => Models.cons.mpr ⟨checkDerive_sound hc h, h⟩, fun h => (Models.cons.mp h).2⟩
    · exact Iff.rfl

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Linear.solve_models_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solve_models_iff

/-- info: 'KicsLean.Linear.project_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms project_iff

/-- info: 'KicsLean.Linear.dropEntailed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dropEntailed_iff

/-- info: 'KicsLean.Linear.solve' does not depend on any axioms -/
#guard_msgs in #print axioms solve

end KicsLean.Linear
