import Cleap.Bridge.M7One
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M7Least: the least numbers that satisfy the guards (step M7.2)

doc/TASK-M7.md X3 to X6, H2. A guard `Σ c · x + k ≤ 0` with at most one negative coefficient can be
repaired in one way only: raise the unknown with the negative coefficient. So the solutions of such
guards have a least one, and raising one unknown at a time from zero finds it. An equation is two such
inequalities, where each side has at most one unknown pushed up.

* `solve`, `solve_least`, `solve_spec`: the search over a system of constraints. What is returned
  satisfies each; every point passed is below every solution, so a constraint that nothing can raise
  refutes the system.
* `system`: the leading atoms of a body under its private numbers, as constraints, each with the number
  of its guard.
* `clash?`, `clash?_excl` (X4): the refutation read off a term: the guard that can't be met, and the
  point reached. It excludes every value. The checker computes it again, so it believes no point.
* `leastOf`: the proposal of a witness (X3), checked elsewhere (`Cleap/Bridge/M7Any.lean`).

The search has a fixed fuel (X6). Running out says nothing: `a ≤ b` with `b + 1 ≤ a` climbs for ever.
-/

namespace Cleap.Bridge.LeastPoint

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Rel linVal)
open Cleap.Bridge.AbsRules (Atom leadAtoms leadAtoms_holds Excl)
open Cleap.Bridge.SumFibre (numIx sumIx ixs sumIx_ixs)

/-! ## The search -/

/-- `Σ c · x`. -/
def dot : List Int → List Nat → Int
  | c :: cs, x :: xs => c * x + dot cs xs
  | _, _ => 0

/-- Pointwise order. -/
inductive LE : List Nat → List Nat → Prop
  | nil : LE [] []
  | cons {x y : Nat} {xs ys : List Nat} : x ≤ y → LE xs ys → LE (x :: xs) (y :: ys)

theorem LE.zeros : ∀ ys : List Nat, LE (List.replicate ys.length 0) ys
  | [] => .nil
  | y :: ys => .cons (Nat.zero_le y) (LE.zeros ys)

theorem LE.length : ∀ {xs ys : List Nat}, LE xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

def nonneg (cs : List Int) : Bool := cs.all (fun c => decide (0 ≤ c))

/-- **The class** (X4): at most one negative coefficient. -/
def oneNeg : List Int → Bool
  | [] => true
  | c :: cs => if c < 0 then nonneg cs else oneNeg cs

/-- The least `d` with `s ≤ m · d`. -/
def up (s m : Int) : Nat := (-((-s) / m)).toNat

/-- Raise the one unknown with a negative coefficient until the constraint can hold. -/
def lift (s : Int) : List Int → List Nat → Option (List Nat)
  | c :: cs, x :: xs => if c < 0 then some ((x + up s (-c)) :: xs) else (lift s cs xs).map (x :: ·)
  | _, _ => none

theorem dot_mono : ∀ {cs : List Int} {xs ys : List Nat}, nonneg cs = true → LE xs ys → dot cs xs ≤ dot cs ys
  | [], _, _, _, _ => by simp [dot]
  | _ :: _, _, _, _, .nil => by simp [dot]
  | c :: cs, _, _, h, .cons (x := x) (y := y) hxy hl => by
    simp only [nonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := dot_mono (cs := cs) h.2 hl
    have h2 : c * (x : Int) ≤ c * y := Int.mul_le_mul_of_nonneg_left (by omega) h.1
    simp only [dot]; omega

theorem up_le {s m d : Int} (hm : 0 < m) (hd : 0 ≤ d) (h : s ≤ m * d) : (up s m : Int) ≤ d := by
  have : -d ≤ (-s) / m := (Int.le_ediv_iff_mul_le hm).mpr (by rw [Int.neg_mul, Int.mul_comm]; omega)
  unfold up; omega

theorem lift_le : ∀ {cs : List Int} {xs ys : List Nat} {k s : Int}, oneNeg cs = true → LE xs ys →
    dot cs xs + k = s → 0 < s → dot cs ys + k ≤ 0 → ∃ xs', lift s cs xs = some xs' ∧ LE xs' ys
  | [], _, _, _, _, _, _, h, hs, hy => by simp only [dot, Int.zero_add] at h hy; exfalso; omega
  | _ :: _, _, _, _, _, _, .nil, h, hs, hy => by simp only [dot, Int.zero_add] at h hy; exfalso; omega
  | c :: cs, _, _, k, s, h1, .cons (x := x) (y := y) (xs := xs) hxy hl, h, hs, hy => by
    simp only [dot] at h hy
    unfold oneNeg at h1
    unfold lift
    split at h1
    · rename_i hc
      rw [ite_eq_left hc]
      refine ⟨_, rfl, .cons ?_ hl⟩
      have h2 := dot_mono h1 hl
      have h3 : s ≤ (-c) * ((y : Int) - x) := by
        rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]; omega
      have := up_le (by omega) (by omega) h3
      omega
    · rename_i hc
      rw [ite_eq_right hc]
      have h2 : c * (x : Int) ≤ c * y := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      obtain ⟨xs', e, hle⟩ := lift_le (k := k + c * x) (s := s) h1 hl (by omega) hs (by omega)
      exact ⟨x :: xs', by rw [e]; rfl, .cons hxy hle⟩

/-- **A constraint** `Σ c · x + k ≤ 0`, with the number of the guard it comes from. -/
structure Con where
  guard : Nat
  cs : List Int
  k : Int
  deriving DecidableEq, Repr

def Con.holds (c : Con) (x : List Nat) : Bool := decide (dot c.cs x + c.k ≤ 0)

/-- **What the search gives**: the least solution; the guard that nothing can raise, with the point
reached; or no answer, still climbing. -/
inductive Res where
  | least (x : List Nat)
  | clash (guard : Nat) (reached : List Nat)
  | climbing
  deriving DecidableEq, Repr

/-- Raise until every constraint holds; a constraint that nothing can raise refutes the system. -/
def solve (gs : List Con) : Nat → List Nat → Res
  | 0, _ => .climbing
  | n + 1, x =>
    match gs.find? (fun c => !c.holds x) with
    | none => .least x
    | some c => match lift (dot c.cs x + c.k) c.cs x with
      | some x' => solve gs n x'
      | none => .clash c.guard x

/-- A solution of every constraint. -/
def Sol (gs : List Con) (x : List Nat) : Prop := ∀ c ∈ gs, c.holds x = true

theorem solve_least {gs : List Con} : ∀ {n x x'}, solve gs n x = .least x' → Sol gs x'
  | 0, _, _, h => nomatch h
  | n + 1, x, x', h => by
    unfold solve at h
    split at h
    · rename_i hf; cases h
      intro c hc; simpa using List.find?_eq_none.mp hf c hc
    · split at h
      · exact solve_least h
      · cases h

/-- **Every point passed is below every solution**: with a solution there is no clash, and what is found
is the least. -/
theorem solve_spec {gs : List Con} (h1 : ∀ c ∈ gs, oneNeg c.cs = true) {y : List Nat} (hy : Sol gs y) :
    ∀ {n x}, LE x y → (∀ g p, solve gs n x ≠ .clash g p) ∧ ∀ x', solve gs n x = .least x' → LE x' y
  | 0, _, _ => ⟨nofun, nofun⟩
  | n + 1, x, hx => by
    unfold solve
    split
    · exact ⟨nofun, fun _ h => by cases h; exact hx⟩
    · rename_i c hf
      have hm := List.mem_of_find?_eq_some hf
      have hv := List.find?_some hf
      have hyc := hy c hm
      simp only [Con.holds, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv hyc
      obtain ⟨x', e, hle⟩ := lift_le (h1 c hm) hx rfl (by omega) hyc
      rw [e]
      exact solve_spec h1 hy hle

/-! ## The constraints of a body

Positions count from the innermost binder, as in step M5: the first `n` are the private numbers, the rest
the public inputs. -/

/-- `c` added at a position. -/
def addAt : Nat → Int → List Int → List Int
  | 0, c, d :: ds => (c + d) :: ds
  | i + 1, c, d :: ds => d :: addAt i c ds
  | _, _, [] => []

/-- The coefficients of the `n` private numbers in a list of terms by position. -/
def coefs (n : Nat) : List (Int × Nat) → List Int
  | [] => List.replicate n 0
  | (c, i) :: ts => addAt i c (coefs n ts)

/-- The public part of the terms, evaluated. -/
def pubSum (n : Nat) (pub : Nat → Int) : List (Int × Nat) → Int
  | [] => 0
  | (c, i) :: ts => (if i < n then 0 else c * pub (i - n)) + pubSum n pub ts

/-- The numbers at the first `n` positions (`0` where there is none). -/
def nums : Nat → {Γ : Ctx} → Env Γ → List Nat
  | n + 1, _, .cons u σ => u.num?.getD 0 :: nums n σ
  | _, _, _ => []

theorem addAt_length : ∀ (i : Nat) (c : Int) (ds : List Int), (addAt i c ds).length = ds.length
  | 0, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, c, _ :: ds => congrArg (· + 1) (addAt_length i c ds)

theorem coefs_length (n : Nat) : ∀ ts, (coefs n ts).length = n
  | [] => List.length_replicate
  | (c, i) :: ts => (addAt_length i c _).trans (coefs_length n ts)

/-- The number at a position of a list. -/
def at0 : List Nat → Nat → Nat
  | x :: _, 0 => x
  | _ :: xs, i + 1 => at0 xs i
  | [], _ => 0

theorem dot_addAt : ∀ (i : Nat) (c : Int) (ds : List Int) (xs : List Nat), ds.length = xs.length →
    dot (addAt i c ds) xs = (if i < ds.length then c * at0 xs i else 0) + dot ds xs
  | 0, _, [], [], _ => by simp [addAt, dot]
  | _ + 1, _, [], [], _ => by simp [addAt, dot]
  | 0, c, d :: ds, x :: xs, _ => by
    simp only [addAt, dot, at0, Int.add_mul, List.length_cons, Nat.zero_lt_succ, ite_true]; omega
  | i + 1, c, d :: ds, x :: xs, h => by
    have ih := dot_addAt i c ds xs (Nat.succ.inj h)
    simp only [addAt, dot, ih, at0, List.length_cons, Nat.add_lt_add_iff_right]; omega

theorem dot_zeros : ∀ (n : Nat) (xs : List Nat), dot (List.replicate n 0) xs = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => by
    show 0 * (x : Int) + dot (List.replicate n 0) xs = 0
    rw [dot_zeros n xs]; omega

theorem at0_nums : ∀ (n : Nat) {Γ : Ctx} (σ : Env Γ) (i : Nat), i < n → (at0 (nums n σ) i : Int) = numIx σ i
  | _ + 1, _, .nil, _, _ => rfl
  | _ + 1, _, .cons _ _, 0, _ => rfl
  | n + 1, _, .cons _ σ, i + 1, h => at0_nums n σ i (Nat.lt_of_succ_lt_succ h)

/-- **`σ` is `ρ` under `n` private numbers**, as the readings by position see it. -/
structure Under (n : Nat) {Γ Δ : Ctx} (σ : Env Δ) (ρ : Env Γ) : Prop where
  length : (nums n σ).length = n
  pub : ∀ i, numIx σ (n + i) = numIx ρ i

theorem Under.zero {Γ : Ctx} (ρ : Env Γ) : Under 0 ρ ρ :=
  ⟨by cases ρ <;> rfl, fun i => by rw [Nat.zero_add]⟩

theorem Under.cons {n : Nat} {Γ Δ : Ctx} {σ : Env Δ} {ρ : Env Γ} (h : Under n σ ρ) {b : Ty} (u : Val b) :
    Under (n + 1) (.cons u σ) ρ :=
  ⟨congrArg (· + 1) h.length, fun i => by rw [Nat.add_right_comm]; exact h.pub i⟩

/-- **The terms split**: the private part and the public part. -/
theorem sumIx_split {n : Nat} {Γ Δ : Ctx} {σ : Env Δ} {ρ : Env Γ} (h : Under n σ ρ) :
    ∀ ts, sumIx σ ts = dot (coefs n ts) (nums n σ) + pubSum n (numIx ρ) ts
  | [] => by simp only [sumIx, coefs, dot_zeros, pubSum]; rfl
  | (c, i) :: ts => by
    simp only [sumIx, coefs, pubSum,
      dot_addAt _ _ _ _ ((coefs_length n ts).trans h.length.symm), coefs_length, sumIx_split h ts]
    split
    · rename_i hi; rw [at0_nums n σ i hi]; omega
    · rename_i hi
      have := h.pub (i - n)
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt hi)] at this
      rw [this]; omega

/-- An atom as constraints: one for an inequality, two for an equation. -/
def atomCons {Δ : Ctx} (n : Nat) (pub : Nat → Int) (g : Nat) (a : Atom Δ) : List Con :=
  let cs := coefs n (ixs a.ts)
  let k := pubSum n pub (ixs a.ts) + a.k
  match a.rel with
  | .le => [⟨g, cs, k⟩]
  | .eq => [⟨g, cs, k⟩, ⟨g, cs.map (-·), -k⟩]

theorem dot_neg : ∀ (cs : List Int) (xs : List Nat), dot (cs.map (-·)) xs = -dot cs xs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, x :: xs => by
    show -c * (x : Int) + dot (cs.map (-·)) xs = -(c * x + dot cs xs)
    rw [dot_neg cs xs, Int.neg_mul]; omega

/-- **An atom that holds satisfies its constraints**, at the numbers of the private unknowns. -/
theorem atomCons_holds {n : Nat} {Γ Δ : Ctx} {σ : Env Δ} {ρ : Env Γ} (h : Under n σ ρ) {g : Nat}
    {a : Atom Δ} (ha : a.Holds σ) : Sol (atomCons n (numIx ρ) g a) (nums n σ) := by
  unfold Atom.Holds Atom.tm at ha
  obtain ⟨s, hs, ht⟩ := Derives.atom_one_iff.mp ha
  have he := sumIx_split h (ixs a.ts)
  rw [sumIx_ixs hs] at he
  intro c hc
  unfold atomCons at hc
  cases hr : a.rel with
  | le =>
    rw [hr] at hc ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    have ht : s + a.k ≤ 0 := of_decide_eq_true ht
    simp only [Con.holds, decide_eq_true_eq]; omega
  | eq =>
    rw [hr] at hc ht
    have ht : s + a.k = 0 := of_decide_eq_true ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [Con.holds, decide_eq_true_eq]; omega
    · simp only [Con.holds, decide_eq_true_eq, dot_neg]; omega

/-- The constraints of a list of atoms, numbered from `g`. -/
def atomsCons {Δ : Ctx} (n : Nat) (pub : Nat → Int) : Nat → List (Atom Δ) → List Con
  | _, [] => []
  | g, a :: as => atomCons n pub g a ++ atomsCons n pub (g + 1) as

theorem atomsCons_holds {n : Nat} {Γ Δ : Ctx} {σ : Env Δ} {ρ : Env Γ} (h : Under n σ ρ) :
    ∀ {g : Nat} {as : List (Atom Δ)}, (∀ a ∈ as, a.Holds σ) → Sol (atomsCons n (numIx ρ) g as) (nums n σ)
  | _, [], _ => fun _ hc => nomatch hc
  | _, a :: as, ha => fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact atomCons_holds h (ha a (.head _)) c hc
    · exact atomsCons_holds h (fun b hb => ha b (.tail _ hb)) c hc

/-- **The system of a body**: how many private numbers it binds first, and the constraints of its leading
atoms, guards numbered from 1. -/
def system (pub : Nat → Int) : Nat → {Δ : Ctx} → {c : Ty} → Tm Δ c → Nat × List Con
  | n, _, _, .let_ (a := .nat) .free body => system pub (n + 1) body
  | n, _, _, e => (n, atomsCons n pub 1 (leadAtoms e))

/-- **A result gives a solution** of the system, one number for each private unknown. -/
theorem system_sol {Γ : Ctx} {ρ : Env Γ} : ∀ {n : Nat} {Δ : Ctx} {σ : Env Δ} {c : Ty} {e : Tm Δ c}
    {v : Val c}, Under n σ ρ → Total v → Derives σ e v →
      ∃ y : List Nat, y.length = (system (numIx ρ) n e).1 ∧ Sol (system (numIx ρ) n e).2 y := by
  intro n Δ σ c e
  fun_induction system (numIx ρ) n e with
  | case1 n Δ c body ih =>
    intro v h hv hd
    obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
    exact ih (h.cons u) hv hd
  | case2 n Δ c e _ =>
    intro v h hv hd
    exact ⟨nums n σ, h.length, atomsCons_holds h (leadAtoms_holds hv hd)⟩

/-- The constraints in the class (X4): those that push up at most one unknown. The others are left out,
which can only add solutions. -/
def inClass (gs : List Con) : List Con := gs.filter fun c => oneNeg c.cs

/-- **The fuel** (X6): a fixed number of steps. Running out has no meaning. -/
def fuel : Nat := 200

/-- **The search for a body**: over the constraints in the class, from zero. -/
def solveOf {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Res :=
  let s := system (numIx ρ) 0 e
  solve (inClass s.2) fuel (List.replicate s.1 0)

/-- **The refutation** (X4): the guard that nothing can raise and the numbers reached, outermost binder
first. -/
def clash? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (Nat × List Nat) :=
  match solveOf ρ e with
  | .clash g x => some (g, x.reverse)
  | _ => none

/-- **The proposal** (X3): the least numbers for the constraints in the class, outermost binder first. -/
def leastOf {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (List Nat) :=
  match solveOf ρ e with
  | .least x => some x.reverse
  | _ => none

theorem inClass_sol {gs : List Con} {y : List Nat} (h : Sol gs y) : Sol (inClass gs) y :=
  fun c hc => h c (List.mem_filter.mp hc).1

theorem inClass_ok (gs : List Con) : ∀ c ∈ inClass gs, oneNeg c.cs = true :=
  fun _ hc => (List.mem_filter.mp hc).2

/-- **H2, refutation**: a clash excludes every value. The guards outside the class play no part. -/
theorem clash?_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {p : Nat × List Nat}
    (h : clash? ρ e = some p) : Excl ρ e := by
  intro v hv hd
  obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  unfold clash? at h
  split at h
  · rename_i g x hs
    exact (solve_spec (inClass_ok _) (inClass_sol hy) (hl ▸ LE.zeros y)).1 g x hs
  · cases h

/-- **The proposal is least**: every solution of the system has at least its numbers. -/
theorem leastOf_le {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {us y : List Nat}
    (h : leastOf ρ e = some us) (hl : y.length = (system (numIx ρ) 0 e).1)
    (hy : Sol (system (numIx ρ) 0 e).2 y) : LE us.reverse y := by
  unfold leastOf at h
  split at h
  · rename_i x hs
    cases h
    rw [List.reverse_reverse]
    exact (solve_spec (inClass_ok _) (inClass_sol hy) (hl ▸ LE.zeros y)).2 x hs
  · cases h

end Cleap.Bridge.LeastPoint
