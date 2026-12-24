import KicsLean.IntervalCloser

/-!
# Cleap.Bridge.REP19Solver: what the reference solver's answer owes to the order of columns (step REP19)

doc/TASK-LEAN-PARALLEL-501.md, "REP19". This file is about stores of column atoms, and about the solver that a leaf really gets:
`refSolverC intervalCloser r` under the checked driver `solve`, whose credit is the number of solver calls.

* **When it refutes** (`dropped_iff`): with a credit of at least one, exactly when two atoms bound one column to an empty interval
  (`Crossing`). More credit never refutes more.
* **When it finds a point** (`found_settled`): from `refFuel r Γ` on, exactly when the store has a model with every column in
  `[-r, r]` (`InBox`). With any less credit it may only fail to find one (`found_inBox`).
* **Rows** may come in any order: the answer is the same at every credit, down to the point (`rows`).
* **Columns** may not. What is left is `Renames f Γ Δ`: each atom of `Γ` is in `Δ` with its columns renamed by `f`. Then a crossing
  goes from `Γ` to `Δ`, and a point in the box comes back (`Renames.crossing`, `Renames.inBox`).
-/

namespace Cleap.REP19

open KicsLean KicsLean.Linear

/-! ## Refutation -/

/-- Two atoms of the store bound one column to an empty interval. -/
def Crossing (Γ : List Atom) : Prop :=
  ∃ a ∈ Γ, ∃ b ∈ Γ, ∃ k m u m' l, upperB a = some (k, m, u) ∧ lowerB b = some (k, m', l) ∧ u < l

theorem mem_of_nth {Γ : List Atom} {i : Nat} {a : Atom} (h : nth Γ i = some a) : a ∈ Γ :=
  List.mem_of_getElem? (nth_eq Γ i ▸ h)

theorem crossing_of_closer {Γ : List Atom} {c : Comb} (h : intervalCloser Γ = some c) : Crossing Γ := by
  obtain ⟨_, _, h⟩ := pairOf_of_intervalCloser h
  obtain ⟨a, b, k, m, u, m', l, x, y, p, q, r, _⟩ := pairOf_eq_some_iff.mp h
  exact ⟨a, mem_of_nth x, b, mem_of_nth y, k, m, u, m', l, p, q, r⟩

/-- A crossing store is closed by the first call. -/
theorem crossing_closes {Γ : List Atom} (h : Crossing Γ) (r : Nat) :
    ∃ c, checkClose Γ c = true ∧ refSolverC intervalCloser r Γ = .close c := by
  obtain ⟨a, x, b, y, k, m, u, m', l, p, q, z⟩ := h
  obtain ⟨i, _, x⟩ := List.getElem_of_mem x
  obtain ⟨j, _, y⟩ := List.getElem_of_mem y
  obtain ⟨c, _, e, s⟩ := intervalCloser_closes (i := i) (j := j)
    (by rw [nth_eq]; exact List.getElem?_eq_some_iff.mpr ⟨_, x⟩) p (by rw [nth_eq]; exact List.getElem?_eq_some_iff.mpr ⟨_, y⟩) q z
  exact ⟨c, e, s r⟩

/-- A store that doesn't cross gets a step of the box. -/
theorem box_of_open {Γ : List Atom} (h : ¬ Crossing Γ) (r : Nat) : refSolverC intervalCloser r Γ = boxStep r Γ :=
  refSolverC_boxStep_of (fun _ e => absurd (crossing_of_closer e) h) r

theorem lower_le_lo (r : Nat) {Γ : List Atom} {b : Atom} (m : b ∈ Γ) {k : Nat} {n l : Int} (h : lowerB b = some (k, n, l)) :
    l ≤ lo r Γ k := by
  refine Int.le_trans ?_ (lowerOf_le_lo r k m)
  rcases lowerB_eq_some_iff.mp h with ⟨s, _, rfl⟩ | ⟨p, rfl, s, _, rfl⟩
  · rw [lowerOf_of_single_neg_one r s]; exact Int.le_refl _
  · rw [lowerOf_eq_of_single_one r s]; exact Int.le_refl _

/-- The lower half of a split at a lower bound doesn't cross if the store doesn't. -/
theorem open_split {r : Nat} {Γ : List Atom} (h : ¬ Crossing Γ) (i : Nat) : ¬ Crossing ((splitAtoms i (lo r Γ i)).1 :: Γ) := by
  rintro ⟨a, x, b, y, k, m, u, m', l, p, q, z⟩
  have nb : b ∈ Γ := by
    rcases List.mem_cons.mp y with rfl | y
    · rw [split₁_eq] at q
      rcases lowerB_eq_some_iff.mp q with ⟨s, _⟩ | ⟨_, e, _⟩
      · rw [show (Atom.le _).lin.coeffs = List.replicate i 0 ++ [1] from rfl, single_var] at s; cases s
      · cases e
    · exact y
  rcases List.mem_cons.mp x with rfl | x
  · rw [split₁_eq] at p
    rcases upperB_eq_some_iff.mp p with ⟨s, _, e⟩ | ⟨_, e, _⟩
    · rw [show (Atom.le _).lin.coeffs = List.replicate i 0 ++ [1] from rfl, single_var] at s
      cases s
      have := lower_le_lo r nb q
      simp only [Atom.lin] at e
      omega
    · cases e
  · exact h ⟨a, x, b, nb, k, m, u, m', l, p, q, z⟩

/-- Without a crossing some leaf stays open, whatever the credit. -/
theorem open_leaf (r : Nat) : ∀ (d b : Nat) (Γ : List Atom), ¬ Crossing Γ →
    ∃ l ∈ (solveW (refSolverC intervalCloser r) d b Γ).1, l.isClosed = false
  | 0, _, _, _ => ⟨_, List.mem_cons_self, rfl⟩
  | _ + 1, 0, _, _ => ⟨_, List.mem_cons_self, rfl⟩
  | d + 1, b + 1, Γ, h => by
    simp only [solveW, box_of_open h]
    rcases boxStep_cases r Γ with ⟨s, _⟩ | ⟨i, _, _, s⟩ | ⟨_, s⟩ <;> rw [s]
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨l, m, o⟩ := open_leaf r d b _ (open_split h i)
      exact ⟨l, List.mem_append_left _ m, o⟩
    · dsimp only
      split <;> exact ⟨_, List.mem_cons_self, rfl⟩

/-- **When the solver refutes.** The credit matters only by being zero or not. -/
theorem dropped_iff (r f : Nat) (Γ : List Atom) :
    (solve (refSolverC intervalCloser r) f Γ).all Leaf.isClosed = true ↔ 0 < f ∧ Crossing Γ := by
  constructor
  · intro h
    match f with
    | 0 => simp [solve, solveW, Leaf.isClosed] at h
    | f + 1 =>
      refine ⟨Nat.succ_pos _, Decidable.byContradiction (dec := ?_) fun n => ?_⟩
      · exact decidable_of_iff ((intervalCloser Γ).isSome = true)
          ⟨fun e => by obtain ⟨c, e⟩ := Option.isSome_iff_exists.mp e; exact crossing_of_closer e, fun x => by
            cases e : intervalCloser Γ with
            | some _ => rfl
            | none =>
              obtain ⟨c, _, s⟩ := crossing_closes x 0
              have := refSolverC_boxStep_of (closer := intervalCloser) (Γ := Γ) (fun c h => by rw [e] at h; cases h) 0
              rw [s] at this
              rcases boxStep_cases 0 Γ with ⟨t, _⟩ | ⟨_, _, _, t⟩ | ⟨_, t⟩ <;> rw [t] at this <;> cases this⟩
      · obtain ⟨l, m, o⟩ := open_leaf r (f + 1) (f + 1) Γ n
        rw [List.all_eq_true.mp h l m] at o; cases o
  · rintro ⟨p, h⟩
    obtain ⟨c, e, s⟩ := crossing_closes h r
    match f, p with
    | f + 1, _ => simp only [solve, solveW, s, e, ite_true, List.all_cons, List.all_nil, Leaf.isClosed, Bool.and_self]

/-! ## A point -/

/-- The store has a model with every column in `[-r, r]`. -/
def InBox (r : Nat) (Γ : List Atom) : Prop := ∃ ρ : Nat → Int, Models ρ Γ ∧ ∀ i < storeWidth Γ, (ρ i).natAbs ≤ r

/-- A point that the solver finds lies in the box, for every closer and credit. -/
theorem model_inBox (closer : List Atom → Option Comb) (r : Nat) : ∀ (d b : Nat) (Γ : List Atom) {m : List Int} {Δ : List Atom},
    Leaf.model m Δ ∈ (solveW (refSolverC closer r) d b Γ).1 → InBox r Γ
  | 0, _, _, _, _, h => by simp [solveW] at h
  | _ + 1, 0, _, _, _, h => by simp [solveW] at h
  | d + 1, b + 1, Γ, m, Δ, h => by
    rcases refSolverC_cases closer r Γ with ⟨c, e, s⟩ | s
    · simp [solveW, s, e] at h
    simp only [solveW, s] at h
    rcases boxStep_cases r Γ with ⟨s, _⟩ | ⟨i, w, _, s⟩ | ⟨e, s⟩
    · simp [s] at h
    · rw [s] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨ρ, x, y⟩ := model_inBox closer r d b _ h
        exact ⟨ρ, (Models.cons.mp x).2, by rwa [storeWidth_split₁ w] at y⟩
      · obtain ⟨ρ, x, y⟩ := model_inBox closer r d _ _ h
        exact ⟨ρ, (Models.cons.mp x).2, by rwa [storeWidth_split₂ w] at y⟩
    · have good : ∀ i < storeWidth Γ, badCol r Γ i = false := fun i w => by
        cases x : badCol r Γ i with
        | false => rfl
        | true =>
          have : boxStep r Γ = .unknown := by
            unfold boxStep; exact ite_eq_left (List.any_eq_true.mpr ⟨i, List.mem_range.mpr w, x⟩)
          rw [s] at this; cases this
      rw [s] at h
      dsimp only at h
      split at h
      · rename_i k
        refine ⟨_, checkModel_iff.mp k, fun i w => ?_⟩
        have g := good i w
        have e := e i w
        dsimp only [badCol] at g
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at g
        simp only [envOf, nthD_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range w, Option.map_some, Option.getD_some]
        omega
      · simp at h

/-- The first point among the leaves. -/
def found (r f : Nat) (Γ : List Atom) : Option (List Int) := (solve (refSolverC intervalCloser r) f Γ).findSome? Leaf.modelOf

theorem found_inBox {r f : Nat} {Γ : List Atom} {m : List Int} (h : found r f Γ = some m) : InBox r Γ := by
  obtain ⟨l, x, e⟩ := List.exists_of_findSome?_eq_some h
  cases l with
  | model m' Δ => exact model_inBox _ r f f Γ x
  | closed => cases e
  | unresolved _ => cases e

/-- **With enough credit the answer is settled**: a point is found exactly when the box has one. -/
theorem found_settled {r f : Nat} {Γ : List Atom} (h : refFuel r Γ ≤ f) : (∃ m, found r f Γ = some m) ↔ InBox r Γ :=
  ⟨fun ⟨_, e⟩ => found_inBox e, fun ⟨_, m, b⟩ => refSolverC_staged _ m b f h⟩

/-! ## The order of rows -/

/-- What `leafLabel` reads of a leaf. -/
def shape (l : Leaf) : Bool × Option (List Int) := (l.isClosed, l.modelOf)

theorem crossing_perm {Γ Δ : List Atom} (h : Γ.Perm Δ) (x : Crossing Γ) : Crossing Δ := by
  obtain ⟨a, x, b, y, z⟩ := x
  exact ⟨a, h.mem_iff.mp x, b, h.mem_iff.mp y, z⟩

theorem models_perm {Γ Δ : List Atom} (h : Γ.Perm Δ) (ρ : Nat → Int) : Models ρ Γ ↔ Models ρ Δ :=
  ⟨fun m a x => m a (h.mem_iff.mpr x), fun m a x => m a (h.mem_iff.mp x)⟩

theorem checkModel_perm {Γ Δ : List Atom} (h : Γ.Perm Δ) (m : List Int) : checkModel Γ m = checkModel Δ m :=
  Bool.eq_iff_iff.mpr (checkModel_iff.trans ((models_perm h _).trans checkModel_iff.symm))

theorem width_perm {Γ Δ : List Atom} (h : Γ.Perm Δ) : storeWidth Γ = storeWidth Δ := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [storeWidth_cons, storeWidth_cons, ih]
  | swap a b _ => simp only [storeWidth_cons]; omega
  | trans _ _ x y => exact x.trans y

theorem lo_perm (r : Nat) {Γ Δ : List Atom} (h : Γ.Perm Δ) (i : Nat) : lo r Γ i = lo r Δ i := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [lo_cons, lo_cons, ih]
  | swap a b _ => simp only [lo_cons]; omega
  | trans _ _ x y => exact x.trans y

theorem hi_perm (r : Nat) {Γ Δ : List Atom} (h : Γ.Perm Δ) (i : Nat) : hi r Γ i = hi r Δ i := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [hi_cons, hi_cons, ih]
  | swap a b _ => simp only [hi_cons]; omega
  | trans _ _ x y => exact x.trans y

theorem boxStep_perm (r : Nat) {Γ Δ : List Atom} (h : Γ.Perm Δ) : boxStep r Γ = boxStep r Δ := by
  have l : lo r Γ = lo r Δ := funext (lo_perm r h)
  have u : hi r Γ = hi r Δ := funext (hi_perm r h)
  have b : badCol r Γ = badCol r Δ := by funext i; simp only [badCol, l, u]
  simp only [boxStep, width_perm h, l, u, b]

/-- Crossing is decided by the closer. -/
theorem closer_or_open (Γ : List Atom) : Crossing Γ ∨ ¬ Crossing Γ := by
  cases e : (solve (refSolverC intervalCloser 0) 1 Γ).all Leaf.isClosed with
  | true => exact .inl ((dropped_iff 0 1 Γ).mp e).2
  | false => exact .inr fun h => by rw [(dropped_iff 0 1 Γ).mpr ⟨Nat.one_pos, h⟩] at e; cases e

theorem rowsW (r : Nat) : ∀ (d b : Nat) {Γ Δ : List Atom}, Γ.Perm Δ →
    (solveW (refSolverC intervalCloser r) d b Γ).1.map shape = (solveW (refSolverC intervalCloser r) d b Δ).1.map shape ∧
    (solveW (refSolverC intervalCloser r) d b Γ).2 = (solveW (refSolverC intervalCloser r) d b Δ).2
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | _ + 1, 0, _, _, _ => ⟨rfl, rfl⟩
  | d + 1, b + 1, Γ, Δ, h => by
    rcases closer_or_open Γ with x | x
    · obtain ⟨c, e, s⟩ := crossing_closes x r
      obtain ⟨c', e', s'⟩ := crossing_closes (crossing_perm h x) r
      simp only [solveW, s, s', e, e', ite_true]
      exact ⟨trivial, trivial⟩
    · simp only [solveW, box_of_open x, box_of_open fun y => x (crossing_perm h.symm y), boxStep_perm r h]
      rcases boxStep_cases r Δ with ⟨s, _⟩ | ⟨i, _, _, s⟩ | ⟨_, s⟩ <;> simp only [s]
      · exact ⟨rfl, trivial⟩
      · have p := rowsW r d b (h.cons (splitAtoms i (lo r Δ i)).1)
        have q := rowsW r d (solveW (refSolverC intervalCloser r) d b ((splitAtoms i (lo r Δ i)).1 :: Δ)).2
          (h.cons (splitAtoms i (lo r Δ i)).2)
        simp only [List.map_append, p.1, p.2, q.1, q.2, and_self]
      · simp only [checkModel_perm h]
        split <;> exact ⟨rfl, trivial⟩

/-- **The order of rows doesn't matter**: the same leaves, in the same order, with the same points, at every credit. -/
theorem rows (r f : Nat) {Γ Δ : List Atom} (h : Γ.Perm Δ) :
    (solve (refSolverC intervalCloser r) f Γ).map shape = (solve (refSolverC intervalCloser r) f Δ).map shape := (rowsW r f f h).1

/-! ## The order of columns -/

/-- `b` is `a` with its columns renamed by `f`. -/
def Carries (f : Nat → Nat) : Atom → Atom → Prop
  | .le p, .le q => ∀ ρ, q.eval ρ = p.eval (ρ ∘ f)
  | .eq p, .eq q => ∀ ρ, q.eval ρ = p.eval (ρ ∘ f)
  | _, _ => False

/-- Each atom of `Γ` is in `Δ`, with its columns renamed by `f`. The renaming may send two columns to one. -/
structure Renames (f : Nat → Nat) (Γ Δ : List Atom) : Prop where
  width : ∀ i < storeWidth Γ, f i < storeWidth Δ
  atoms : ∀ a ∈ Γ, ∃ b ∈ Δ, Carries f a b

theorem Carries.holds {f : Nat → Nat} {a b : Atom} (h : Carries f a b) (ρ : Nat → Int) : b.holds ρ ↔ a.holds (ρ ∘ f) := by
  cases a <;> cases b <;> first | exact h.elim | (simp only [Atom.holds, h ρ])

theorem Renames.models {f : Nat → Nat} {Γ Δ : List Atom} (h : Renames f Γ Δ) {ρ : Nat → Int} (m : Models ρ Δ) : Models (ρ ∘ f) Γ := by
  intro a x
  obtain ⟨b, y, c⟩ := h.atoms a x
  exact (c.holds ρ).mp (m b y)

/-- **A point comes back.** -/
theorem Renames.inBox {f : Nat → Nat} {Γ Δ : List Atom} (h : Renames f Γ Δ) {r : Nat} : InBox r Δ → InBox r Γ :=
  fun ⟨ρ, m, b⟩ => ⟨ρ ∘ f, h.models m, fun i w => b _ (h.width i w)⟩

theorem all_zero_of_dot : ∀ {cs : List Int}, (∀ ρ, dot cs ρ = 0) → cs.all (· == 0) = true
  | [], _ => rfl
  | c :: cs, h => by
    have x := h fun | 0 => 1 | _ + 1 => 0
    have z : ∀ ds : List Int, dot ds (fun _ => 0) = 0 := fun ds => by
      induction ds with
      | nil => rfl
      | cons _ _ ih => simp only [dot, Int.mul_zero, Int.zero_add]; exact ih
    simp only [dot, Int.mul_one, z, Int.add_zero] at x
    subst x
    refine Bool.and_eq_true_iff.mpr ⟨rfl, all_zero_of_dot fun ρ => ?_⟩
    have := h fun | 0 => 0 | n + 1 => ρ n
    simpa only [dot, Int.mul_zero, Int.zero_add] using this

/-- What `single` reads is what the form means, so it doesn't depend on how the coefficients are written. -/
theorem single_of_dot : ∀ {cs : List Int} {k : Nat} {c : Int}, c ≠ 0 → (∀ ρ, dot cs ρ = c * ρ k) → single cs = some (k, c)
  | [], k, c, n, h => by have := h fun _ => 1; simp only [dot] at this; omega
  | d :: cs, 0, c, n, h => by
    have z : ∀ ρ, dot cs ρ = 0 := fun ρ => by
      have := h fun | 0 => 0 | n + 1 => ρ n
      simpa only [dot, Int.mul_zero, Int.zero_add] using this
    have e := h fun _ => 1
    simp only [dot, z, Int.mul_one, Int.add_zero] at e
    subst e
    unfold single
    rw [ite_eq_right n, ite_eq_left (all_zero_of_dot z)]
  | d :: cs, k + 1, c, n, h => by
    have z : ∀ ρ, dot cs ρ = c * ρ k := fun ρ => by
      have := h fun | 0 => 0 | n + 1 => ρ n
      simpa only [dot, Int.mul_zero, Int.zero_add] using this
    have e := h fun | 0 => 1 | _ + 1 => 0
    simp only [dot, z, Int.mul_one, Int.mul_zero, Int.add_zero] at e
    subst e
    unfold single
    rw [ite_eq_left rfl, single_of_dot n z]
    rfl

theorem dot_zero (cs : List Int) : dot cs (fun _ => 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp only [dot, Int.mul_zero, Int.zero_add]; exact ih

/-- A renamed form with one coefficient has one coefficient, at the renamed column. -/
theorem single_ren {f : Nat → Nat} {p q : Lin} (h : ∀ ρ, q.eval ρ = p.eval (ρ ∘ f)) :
    q.const = p.const ∧ ∀ {k c}, c ≠ 0 → single p.coeffs = some (k, c) → single q.coeffs = some (f k, c) := by
  have e : q.const = p.const := by
    have := h fun _ => 0
    rwa [Lin.eval, Lin.eval, show (fun _ => (0 : Int)) ∘ f = fun _ => 0 from rfl, dot_zero, dot_zero, Int.zero_add, Int.zero_add] at this
  refine ⟨e, fun {k c} n s => single_of_dot n fun ρ => ?_⟩
  have := h ρ
  rw [Lin.eval, Lin.eval, single_dot _ s, e, Function.comp_apply] at this
  omega

theorem Carries.upperB {f : Nat → Nat} {a b : Atom} (h : Carries f a b) {k : Nat} {m u : Int} (x : upperB a = some (k, m, u)) :
    Linear.upperB b = some (f k, m, u) := by
  have one : (1 : Int) ≠ 0 := by decide
  have neg : (-1 : Int) ≠ 0 := by decide
  cases a <;> cases b <;> first | exact h.elim | skip
  all_goals
    obtain ⟨e, s⟩ := single_ren h
    rcases upperB_eq_some_iff.mp x with ⟨t, rfl, rfl⟩ | ⟨p, y, t, rfl, rfl⟩
    · exact upperB_eq_some_iff.mpr (.inl ⟨s one t, rfl, congrArg _ e.symm⟩)
    · cases y <;> exact upperB_eq_some_iff.mpr (.inr ⟨_, rfl, s neg t, rfl, e.symm⟩)

theorem Carries.lowerB {f : Nat → Nat} {a b : Atom} (h : Carries f a b) {k : Nat} {m l : Int} (x : lowerB a = some (k, m, l)) :
    Linear.lowerB b = some (f k, m, l) := by
  have one : (1 : Int) ≠ 0 := by decide
  have neg : (-1 : Int) ≠ 0 := by decide
  cases a <;> cases b <;> first | exact h.elim | skip
  all_goals
    obtain ⟨e, s⟩ := single_ren h
    rcases lowerB_eq_some_iff.mp x with ⟨t, rfl, rfl⟩ | ⟨p, y, t, rfl, rfl⟩
    · exact lowerB_eq_some_iff.mpr (.inl ⟨s neg t, rfl, e.symm⟩)
    · cases y <;> exact lowerB_eq_some_iff.mpr (.inr ⟨_, rfl, s one t, rfl, congrArg _ e.symm⟩)

/-- **A crossing goes on.** Only in this direction: two columns that become one may cross where they didn't before. -/
theorem Renames.crossing {f : Nat → Nat} {Γ Δ : List Atom} (h : Renames f Γ Δ) : Crossing Γ → Crossing Δ := by
  rintro ⟨a, x, b, y, k, m, u, m', l, p, q, z⟩
  obtain ⟨a', x, p'⟩ := h.atoms a x
  obtain ⟨b', y, q'⟩ := h.atoms b y
  exact ⟨a', x, b', y, f k, m, u, m', l, p'.upperB p, q'.lowerB q, z⟩

end Cleap.REP19
