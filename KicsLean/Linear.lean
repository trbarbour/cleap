module

public import KicsLean.Instances
public import KicsLean.Nth

public theorem CleapLibraryModule.KicsLean.Linear.runtime : True := trivial
/-!
# KicsLean.Linear: linear integer constraints and their checker laws (step C1, C1.0–C1.1)

doc/TASK-C1.md, K1–K4, T0–T5; doc/DESIGN.md D13–D15, L17.

The **model relation is written first** (K1): an environment `ρ : Nat → Int` models a store
`Γ` when every atom holds. Variables are numbered; a linear expression is a **dense** list of
coefficients (variable `i` has coefficient `coeffs[i]`, missing ones are 0) and a constant, so
that "all coefficients cancel" is a check on a list, with no normal form to prove.

* `Lin`, `Lin.eval`, `Lin.add`, `Lin.scale`, `Lin.sub` with `eval_add`, `eval_scale`, `eval_sub`
  (T0);
* `Atom` (`le p`: `p ≤ 0`; `eq p`: `p = 0`), `Atom.holds`, `Models`;
* certificates: a **combination** `[(i, m)]` of atoms of the store (index, multiplier), valid
  when every multiplier of an inequality is non-negative; it denotes `Σ m · pᵢ ≤ 0`;
* the four checkers and their laws (T1–T4): `checkDerive` (derivation), `checkClose`
  (closure), `splitAtoms` (splitting) and `checkModel` (model validation).

Every checker is a computable Boolean function, axiom-free and structural. A solver is never
trusted: only these checkers are (K4, `KicsLean.Solver`).

**What this module promises** (step I15.3, `doc/TASK-I15.md` N7; `doc/DESIGN.md` L25). It is a Lean `module`:
a client that is one too sees the statements, and the bodies marked `@[expose]`. Those are the
meaning of the statements: `dot`, `Lin.eval`, `Atom.lin`, `Atom.holds`, `Models`, `envOf` and
`coeffAt`. The rest is implementation, and its laws are the promise: the arithmetic of `Lin`
(`eval_*`, `coeffAt_*`), certificates and checkers (`*_sound`). They still run. A legacy client
sees every body, as before.
-/

public section

namespace KicsLean.Linear

/-! ## Linear expressions -/

/-- `Σ cs[i] · ρ i`. -/
@[expose] def dot : List Int → (Nat → Int) → Int
  | [], _ => 0
  | c :: cs, ρ => c * ρ 0 + dot cs (fun i => ρ (i + 1))

/-- Pointwise sum, padding the shorter list with zeros. -/
def addC : List Int → List Int → List Int
  | [], ds => ds
  | c :: cs, [] => c :: cs
  | c :: cs, d :: ds => (c + d) :: addC cs ds

-- What each hidden definition is, for the proofs of this file. They are private lemmas, and no proof here names the
-- definition itself in `simp`, `rw` or a recursive `unfold`: Lean would write its equation lemmas, which state the
-- body, to this module's public file, and an edit of the body would rebuild every client (`doc/reports/REPORT-I15.md`
-- section 2; `scripts/checks.d/151-I15-hidden-bodies.sh`).
private theorem addC_nil (ds : List Int) : addC [] ds = ds := rfl
private theorem addC_cons_nil (c : Int) (cs : List Int) : addC (c :: cs) [] = c :: cs := rfl
private theorem addC_cons_cons (c d : Int) (cs ds : List Int) :
    addC (c :: cs) (d :: ds) = (c + d) :: addC cs ds := rfl

theorem dot_addC : ∀ (cs ds : List Int) (ρ : Nat → Int), dot (addC cs ds) ρ = dot cs ρ + dot ds ρ
  | [], ds, ρ => by simp [addC_nil, dot]
  | c :: cs, [], ρ => by simp [addC_cons_nil, dot]
  | c :: cs, d :: ds, ρ => by
    simp only [addC_cons_cons, dot, dot_addC cs ds]
    rw [Int.add_mul]; omega

theorem dot_map_mul (k : Int) : ∀ (cs : List Int) (ρ : Nat → Int),
    dot (cs.map (k * ·)) ρ = k * dot cs ρ
  | [], _ => by simp [dot]
  | c :: cs, ρ => by
    simp only [List.map_cons, dot, dot_map_mul k cs, Int.mul_add, Int.mul_assoc]

/-- A list of zero coefficients contributes nothing. -/
theorem dot_of_all_zero : ∀ (cs : List Int) (ρ : Nat → Int), cs.all (· == 0) = true → dot cs ρ = 0
  | [], _, _ => rfl
  | c :: cs, ρ, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [dot, h.1, Int.zero_mul, Int.zero_add]
    exact dot_of_all_zero cs _ h.2

/-- A linear expression: coefficients of the variables `0, 1, …` and a constant. -/
structure Lin where
  coeffs : List Int
  const : Int
  deriving DecidableEq, Repr

namespace Lin

/-- The value of a linear expression in an environment. -/
@[expose] def eval (ρ : Nat → Int) (p : Lin) : Int := dot p.coeffs ρ + p.const

def add (p q : Lin) : Lin := ⟨addC p.coeffs q.coeffs, p.const + q.const⟩

def scale (k : Int) (p : Lin) : Lin := ⟨p.coeffs.map (k * ·), k * p.const⟩

def sub (p q : Lin) : Lin := p.add (q.scale (-1))

/-- The variable `x`. -/
def var (x : Nat) : Lin := ⟨(List.replicate x 0) ++ [1], 0⟩

/-- The constant `c`. -/
def const' (c : Int) : Lin := ⟨[], c⟩

/-- All coefficients are zero: the expression is its constant. -/
def isConst (p : Lin) : Bool := p.coeffs.all (· == 0)

private theorem add_def (p q : Lin) : p.add q = ⟨addC p.coeffs q.coeffs, p.const + q.const⟩ := rfl
private theorem scale_def (k : Int) (p : Lin) : p.scale k = ⟨p.coeffs.map (k * ·), k * p.const⟩ := rfl
private theorem sub_def (p q : Lin) : p.sub q = p.add (q.scale (-1)) := rfl
private theorem var_def (x : Nat) : var x = ⟨(List.replicate x 0) ++ [1], 0⟩ := rfl
private theorem const'_def (c : Int) : const' c = ⟨[], c⟩ := rfl

theorem eval_add (ρ : Nat → Int) (p q : Lin) : (p.add q).eval ρ = p.eval ρ + q.eval ρ := by
  simp only [eval, add_def, dot_addC]; omega

theorem eval_scale (ρ : Nat → Int) (k : Int) (p : Lin) : (p.scale k).eval ρ = k * p.eval ρ := by
  simp only [eval, scale_def, dot_map_mul, Int.mul_add]

theorem eval_sub (ρ : Nat → Int) (p q : Lin) : (p.sub q).eval ρ = p.eval ρ - q.eval ρ := by
  simp only [sub_def, eval_add, eval_scale]; omega

theorem eval_of_isConst {p : Lin} (h : p.isConst = true) (ρ : Nat → Int) : p.eval ρ = p.const := by
  simp only [eval, dot_of_all_zero _ _ h, Int.zero_add]

private theorem dot_replicate_zero (ρ : Nat → Int) : ∀ x (cs : List Int),
    dot (List.replicate x 0 ++ cs) ρ = dot cs (fun i => ρ (i + x))
  | 0, cs => rfl
  | x + 1, cs => by
    simp only [List.replicate_succ, List.cons_append, dot, Int.zero_mul, Int.zero_add]
    rw [dot_replicate_zero (fun i => ρ (i + 1)) x cs]
    congr 1

theorem eval_var (ρ : Nat → Int) (x : Nat) : (var x).eval ρ = ρ x := by
  simp only [eval, var_def, dot_replicate_zero, dot, Int.one_mul, Int.add_zero]
  first | rfl | (congr 1; omega) | simp

theorem eval_const' (ρ : Nat → Int) (c : Int) : (const' c).eval ρ = c := by
  simp [eval, const'_def, dot]

end Lin

/-! ## The coefficient of a variable (used by the projection, `KicsLean.Solver`) -/

/-- The coefficient of variable `y`. -/
@[expose] def coeffAt (p : Lin) (y : Nat) : Int := nthD p.coeffs y 0

theorem getD_addC : ∀ (cs ds : List Int) (y : Nat), (addC cs ds).getD y 0 = cs.getD y 0 + ds.getD y 0
  | [], ds, y => by simp [addC_nil]
  | c :: cs, [], y => by simp [addC_cons_nil]
  | c :: cs, d :: ds, 0 => by simp [addC_cons_cons]
  | c :: cs, d :: ds, y + 1 => by simp only [addC_cons_cons, List.getD_cons_succ]; exact getD_addC cs ds y

theorem getD_map_mul (k : Int) : ∀ (cs : List Int) (y : Nat), (cs.map (k * ·)).getD y 0 = k * cs.getD y 0
  | [], y => by simp
  | c :: cs, 0 => by simp
  | c :: cs, y + 1 => by simp only [List.map_cons, List.getD_cons_succ]; exact getD_map_mul k cs y

theorem coeffAt_sub (p q : Lin) (y : Nat) : coeffAt (p.sub q) y = coeffAt p y - coeffAt q y := by
  simp only [coeffAt, Lin.sub_def, Lin.add_def, Lin.scale_def, nthD_eq, getD_addC, getD_map_mul]; omega

theorem coeffAt_scale (k : Int) (p : Lin) (y : Nat) : coeffAt (p.scale k) y = k * coeffAt p y := by
  simp only [coeffAt, Lin.scale_def, nthD_eq, getD_map_mul]

/-! ## Atoms and the model relation (K1) -/

/-- An atom: `le p` is `p ≤ 0`, `eq p` is `p = 0`. -/
inductive Atom where
  | le (p : Lin)
  | eq (p : Lin)
  deriving DecidableEq, Repr

namespace Atom

@[expose] def lin : Atom → Lin
  | le p => p
  | eq p => p

/-- The meaning of an atom in an environment. -/
@[expose] def holds (ρ : Nat → Int) : Atom → Prop
  | le p => p.eval ρ ≤ 0
  | eq p => p.eval ρ = 0

instance (ρ : Nat → Int) (a : Atom) : Decidable (a.holds ρ) := by
  cases a <;> simp only [holds] <;> infer_instance

end Atom

/-- **The model relation** (K1): `ρ` models the store `Γ`. -/
@[expose] def Models (ρ : Nat → Int) (Γ : List Atom) : Prop := ∀ a ∈ Γ, a.holds ρ

theorem Models.cons {ρ : Nat → Int} {a : Atom} {Γ : List Atom} :
    Models ρ (a :: Γ) ↔ a.holds ρ ∧ Models ρ Γ := by
  constructor
  · intro h; exact ⟨h a List.mem_cons_self, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  · rintro ⟨ha, hΓ⟩ b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hΓ b hb

theorem Models.nil (ρ : Nat → Int) : Models ρ [] := fun _ h => nomatch h

theorem Models.singleton {ρ : Nat → Int} {a : Atom} : Models ρ [a] ↔ a.holds ρ :=
  Models.cons.trans ⟨fun h => h.1, fun h => ⟨h, Models.nil ρ⟩⟩

theorem Models.of_subset {ρ : Nat → Int} {Γ Δ : List Atom} (h : ∀ a ∈ Γ, a ∈ Δ)
    (hΔ : Models ρ Δ) : Models ρ Γ := fun a ha => hΔ a (h a ha)

/-! ## Certificates: combinations of the store -/

/-- A combination: pairs (index into the store, multiplier). -/
abbrev Comb := List (Nat × Int)

/-- The combined expression `Σ m · pᵢ`, and whether the combination is valid: every index is in
range and every inequality has a non-negative multiplier. Equalities take any multiplier. -/
def combine (Γ : List Atom) : Comb → Option Lin
  | [] => some ⟨[], 0⟩
  | (i, m) :: c =>
    match nth Γ i, combine Γ c with
    | some (.le p), some q => if 0 ≤ m then some ((p.scale m).add q) else none
    | some (.eq p), some q => some ((p.scale m).add q)
    | _, _ => none

/-- Whether a combination uses only equalities (then it means `= 0`). -/
def onlyEqs (Γ : List Atom) (c : Comb) : Bool :=
  c.all fun (i, _) => match nth Γ i with
    | some (.eq _) => true
    | _ => false

private theorem combine_nil (Γ : List Atom) : combine Γ [] = some ⟨[], 0⟩ := rfl
private theorem combine_cons (Γ : List Atom) (i : Nat) (m : Int) (c : Comb) : combine Γ ((i, m) :: c) =
    match nth Γ i, combine Γ c with
    | some (.le p), some q => if 0 ≤ m then some ((p.scale m).add q) else none
    | some (.eq p), some q => some ((p.scale m).add q)
    | _, _ => none := rfl
private theorem onlyEqs_def (Γ : List Atom) (c : Comb) : onlyEqs Γ c =
    c.all fun (i, _) => match nth Γ i with
      | some (.eq _) => true
      | _ => false := rfl

/-- **The combination law.** A valid combination of a modelled store is `≤ 0`, and `= 0` if
it uses only equalities. -/
theorem combine_sound {ρ : Nat → Int} {Γ : List Atom} (hΓ : Models ρ Γ) :
    ∀ (c : Comb) {q : Lin}, combine Γ c = some q →
      q.eval ρ ≤ 0 ∧ (onlyEqs Γ c = true → q.eval ρ = 0)
  | [], q, h => by
    simp only [combine_nil, Option.some.injEq] at h; subst h
    simp [Lin.eval, dot]
  | (i, m) :: c, q, h => by
    simp only [combine_cons] at h
    split at h
    · rename_i p q' hi hc
      split at h
      · rename_i hm
        simp only [Option.some.injEq] at h; subst h
        have hp : p.eval ρ ≤ 0 := hΓ (.le p) (mem_of_nth hi)
        obtain ⟨hq, _⟩ := combine_sound hΓ c hc
        refine ⟨?_, fun he => ?_⟩
        · rw [Lin.eval_add, Lin.eval_scale]
          have : m * p.eval ρ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hm hp
          omega
        · simp [onlyEqs_def, hi] at he
      · cases h
    · rename_i p q' hi hc
      simp only [Option.some.injEq] at h; subst h
      have hp : p.eval ρ = 0 := hΓ (.eq p) (mem_of_nth hi)
      obtain ⟨hq, hq0⟩ := combine_sound hΓ c hc
      refine ⟨?_, fun he => ?_⟩
      · rw [Lin.eval_add, Lin.eval_scale, hp, Int.mul_zero, Int.zero_add]; exact hq
      · have he' : onlyEqs Γ c = true := by
          simp only [onlyEqs_def, List.all_cons, Bool.and_eq_true] at he ⊢; exact he.2
        rw [Lin.eval_add, Lin.eval_scale, hp, Int.mul_zero, Int.zero_add]; exact hq0 he'
    · cases h

/-! ## The four checkers and their laws -/

/-- **Derivation checker.** `le t` follows when `t = q + d` with `q` the combination and `d ≤ 0`
a constant; `eq t` follows when the combination uses only equalities and `t = q`. -/
def checkDerive (Γ : List Atom) (a : Atom) (c : Comb) : Bool :=
  match combine Γ c with
  | none => false
  | some q =>
    let r := a.lin.sub q
    r.isConst && match a with
      | .le _ => decide (r.const ≤ 0)
      | .eq _ => onlyEqs Γ c && decide (r.const = 0)

/-- **T1, the derivation law.** An accepted derived atom holds in every model of the store. -/
theorem checkDerive_sound {Γ : List Atom} {a : Atom} {c : Comb} (h : checkDerive Γ a c = true)
    {ρ : Nat → Int} (hΓ : Models ρ Γ) : a.holds ρ := by
  unfold checkDerive at h
  split at h
  · cases h
  · rename_i q hc
    obtain ⟨hq, hq0⟩ := combine_sound hΓ c hc
    simp only [Bool.and_eq_true] at h
    have hr := Lin.eval_of_isConst h.1 ρ
    rw [Lin.eval_sub] at hr
    cases a with
    | le t =>
      simp only [decide_eq_true_eq] at h
      show t.eval ρ ≤ 0
      simp only [Atom.lin] at hr h; omega
    | eq t =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      show t.eval ρ = 0
      have := hq0 h.2.1
      simp only [Atom.lin] at hr h; omega

/-- **Closure checker.** A combination that is a positive constant. -/
def checkClose (Γ : List Atom) (c : Comb) : Bool :=
  match combine Γ c with
  | none => false
  | some q => q.isConst && decide (0 < q.const)

/-- **T2, the closure law.** An accepted closure means the store has no model. -/
theorem checkClose_sound {Γ : List Atom} {c : Comb} (h : checkClose Γ c = true) (ρ : Nat → Int) :
    ¬ Models ρ Γ := by
  intro hΓ
  unfold checkClose at h
  split at h
  · cases h
  · rename_i q hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := (combine_sound hΓ c hc).1
    rw [Lin.eval_of_isConst h.1] at this
    omega

/-- **Split.** On variable `x` at `c`: `x - c ≤ 0` or `c + 1 - x ≤ 0`. -/
def splitAtoms (x : Nat) (c : Int) : Atom × Atom :=
  (.le ((Lin.var x).sub (Lin.const' c)), .le ((Lin.const' (c + 1)).sub (Lin.var x)))

/-- **T3, the split law.** Every environment satisfies one of the two alternatives. -/
theorem split_sound (x : Nat) (c : Int) (ρ : Nat → Int) :
    (splitAtoms x c).1.holds ρ ∨ (splitAtoms x c).2.holds ρ := by
  unfold splitAtoms
  simp only [Atom.holds, Lin.eval_sub, Lin.eval_var, Lin.eval_const']
  omega

/-- The environment of a finite assignment: variable `i` is `m[i]`, missing ones are 0. -/
@[expose] def envOf (m : List Int) : Nat → Int := fun i => nthD m i 0

/-- **Model checker.** Every atom holds at the assignment. -/
def checkModel (Γ : List Atom) (m : List Int) : Bool := Γ.all fun a => decide (a.holds (envOf m))

/-- **T4, the model law.** An accepted model models the store. -/
theorem checkModel_sound {Γ : List Atom} {m : List Int} (h : checkModel Γ m = true) :
    Models (envOf m) Γ := by
  intro a ha
  unfold checkModel at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h a ha

end KicsLean.Linear
