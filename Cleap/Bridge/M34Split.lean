import Cleap.Bridge.M23Round

/-!
# Cleap.Bridge.M34Split: certificates that split an unknown (step M34, an experiment)

doc/TASK-LEAN-AFTER-588.md M34; doc/reports/REPORT-M34.md. Step M23's derivations are straight lines: each row holds for every solution. Here a
certificate may also branch. A whole number `y` is at most `k` or at least `k + 1`, so a system without solutions on both sides has none.
**No rule and no table reads this module**, and step M23's check is used as it is, for the leaves alone.

* `Tree`: a derivation of step M23, or a split: an unknown, the number `k`, and a tree for each side. **It has no form for an open side**, and it
  doesn't say which rows the sides get. So neither can be claimed.
* `below`, `above`: the rows of the two sides. The check builds both from one parent and one `k`, and puts the new row last. The places of all rows
  that were there stay the same.
* `check`: accepts a tree, or names the side and the reason.
* `sides_iff`: the two sides have exactly the parent's solutions, and `sides_apart`: none twice. `check_sound`: an accepted tree leaves none.
* `value_excl`, `guards_excl`: what that says of the original term.
* `Size`: what a tree costs to store and to check.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M34Split

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.AbsCases (unit)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round (Derivation)

/-! ## The two sides -/

/-- `y ≤ k`, for the unknown at position `j`. No guard has the number 0. -/
def atMost (n j k : Nat) : Con := ⟨0, unit n j 1, -(k : Int)⟩

/-- `k + 1 ≤ y`. -/
def atLeast (n j k : Nat) : Con := ⟨0, unit n j (-1), (k : Int) + 1⟩

def below (n j k : Nat) (gs : List Con) : List Con := gs ++ [atMost n j k]
def above (n j k : Nat) (gs : List Con) : List Con := gs ++ [atLeast n j k]

theorem dot_unit : ∀ {n j : Nat} (l : Int) (y : List Nat), j < n → dot (unit n j l) y = l * (y.getD j 0 : Nat)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, l, [], _ | _ + 1, _ + 1, l, [], _ => (Int.mul_zero l).symm
  | n + 1, 0, l, x :: xs, _ => by
    show l * (x : Int) + dot (List.replicate n 0) xs = l * (x : Int)
    rw [dot_zeros, Int.add_zero]
  | n + 1, j + 1, l, x :: xs, h => by
    show 0 * (x : Int) + dot (unit n j l) xs = l * (xs.getD j 0 : Nat)
    rw [dot_unit l xs (Nat.lt_of_succ_lt_succ h), Int.zero_mul, Int.zero_add]

variable {n j k : Nat} {gs : List Con} {y : List Nat}

theorem atMost_iff (h : j < n) : (atMost n j k).holds y = true ↔ y.getD j 0 ≤ k := by
  unfold Con.holds atMost
  rw [decide_eq_true_iff, dot_unit 1 y h]
  show 1 * ((y.getD j 0 : Nat) : Int) + -(k : Int) ≤ 0 ↔ _
  constructor <;> intro h <;> omega

theorem atLeast_iff (h : j < n) : (atLeast n j k).holds y = true ↔ k + 1 ≤ y.getD j 0 := by
  unfold Con.holds atLeast
  rw [decide_eq_true_iff, dot_unit (-1) y h]
  show -1 * ((y.getD j 0 : Nat) : Int) + ((k : Int) + 1) ≤ 0 ↔ _
  constructor <;> intro h <;> omega

theorem sol_snoc {c : Con} : Sol (gs ++ [c]) y ↔ Sol gs y ∧ c.holds y = true := by
  constructor
  · exact fun h => ⟨fun c hc => h c (List.mem_append_left _ hc), h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
  · intro ⟨h, hc⟩ b hb
    cases List.mem_append.mp hb with
    | inl hb => exact h b hb
    | inr hb => cases List.mem_singleton.mp hb; exact hc

theorem below_iff (h : j < n) : Sol (below n j k gs) y ↔ Sol gs y ∧ y.getD j 0 ≤ k := by
  unfold below; rw [sol_snoc, atMost_iff h]

theorem above_iff (h : j < n) : Sol (above n j k gs) y ↔ Sol gs y ∧ k + 1 ≤ y.getD j 0 := by
  unfold above; rw [sol_snoc, atLeast_iff h]

/-- **The two sides cover the parent, and add nothing.** The case distinction is a comparison of two numbers. -/
theorem sides_iff (h : j < n) : Sol gs y ↔ Sol (below n j k gs) y ∨ Sol (above n j k gs) y := by
  rw [below_iff h, above_iff h]
  exact ⟨fun hy => (Nat.lt_or_ge k (y.getD j 0)).elim (fun hk => .inr ⟨hy, hk⟩) (fun hk => .inl ⟨hy, hk⟩), fun hy => hy.elim (·.1) (·.1)⟩

/-- **No solution is on both sides.** -/
theorem sides_apart (h : j < n) : ¬ (Sol (below n j k gs) y ∧ Sol (above n j k gs) y) := by
  rw [below_iff h, above_iff h]
  exact fun ⟨⟨_, h1⟩, _, h2⟩ => Nat.not_succ_le_self k (Nat.le_trans h2 h1)

/-! ## The certificate and its check -/

/-- **A certificate that some rows have no solution.** A row of the system keeps its place at every depth. After the last one come the rows of the
splits, the outermost first. -/
inductive Tree where
  | leaf (D : Derivation)
  | split (unknown k : Nat) (below above : Tree)
  deriving DecidableEq, Repr

/-- **Why a tree is refused**, and at which side. -/
inductive Refused where
  /-- Step M23's reason, for the derivation at this leaf. -/
  | leaf (why : M23Round.Refused)
  /-- The split isn't at one of the unknowns, which are counted from 0. -/
  | noUnknown (j : Nat)
  | onBelow (why : Refused)
  | onAbove (why : Refused)
  deriving DecidableEq, Repr

/-- **The check**, for `n` unknowns and the rows `gs`: nothing where the tree is accepted. -/
def check (n : Nat) : List Con → Tree → Option Refused
  | gs, .leaf D => (M23Round.check n gs D).map .leaf
  | gs, .split j k T U =>
    if j < n then match check n (below n j k gs) T with
      | some w => some (.onBelow w)
      | none => (check n (above n j k gs) U).map .onAbove
    else some (.noUnknown j)

theorem check_leaf {D : Derivation} : check n gs (.leaf D) = none ↔ M23Round.check n gs D = none := Option.map_eq_none_iff

/-- **A split is accepted exactly when both sides are**, each for its own rows. -/
theorem check_split {T U : Tree} :
    check n gs (.split j k T U) = none ↔ j < n ∧ check n (below n j k gs) T = none ∧ check n (above n j k gs) U = none := by
  constructor
  · intro h
    unfold check at h
    split at h
    · rename_i hj
      split at h
      · cases h
      · rename_i hT; exact ⟨hj, hT, Option.map_eq_none_iff.mp h⟩
    · cases h
  · intro ⟨hj, hT, hU⟩
    unfold check
    rw [ite_eq_left hj, hT]
    exact Option.map_eq_none_iff.mpr hU

/-- **Soundness**: an accepted tree leaves no natural numbers for the rows. -/
theorem check_sound : ∀ {T : Tree} {gs : List Con}, check n gs T = none → ¬ Sol gs y
  | .leaf _, _, h => M23Round.check_sound (check_leaf.mp h)
  | .split _ _ _ _, _, h => fun hy =>
    let ⟨hj, hT, hU⟩ := check_split.mp h
    ((sides_iff hj).mp hy).elim (check_sound hT) (check_sound hU)

/-- **One solution rules every tree out**, wherever it splits. -/
theorem check_of_sol (hy : Sol gs y) (T : Tree) : (check n gs T).isSome = true := by
  cases h : check n gs T with
  | some _ => rfl
  | none => exact absurd hy (check_sound h)

/-! ## The rows of a request, and of the guards alone -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {T : Tree}

/-- The tree against the rows of one requested value, which are built here from the request. -/
def checkValue (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (T : Tree) : Option Refused := check (valueSystem ρ e v).1 (valueSystem ρ e v).2 T

/-- The tree against the guards alone. -/
def checkGuards (ρ : Env Γ) (e : Tm Γ a) (T : Tree) : Option Refused := check (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 T

/-- **An accepted tree about a requested value excludes it**, where it is total. It says nothing about another value. -/
theorem value_excl (h : checkValue ρ e v T = none) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨_, _, hy⟩ := valueSystem_sol hv hd
  check_sound h hy

/-- **One about the guards alone excludes every value.** -/
theorem guards_excl (h : checkGuards ρ e T = none) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨_, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  check_sound h hy

/-- **A value with a derivation is never excluded.** -/
theorem checkValue_of_derives (hv : Total v) (hd : Derives ρ e v) (T : Tree) : (checkValue ρ e v T).isSome = true := by
  cases h : checkValue ρ e v T with
  | some _ => rfl
  | none => exact absurd hd (value_excl h hv)

end Request

/-! ## Size -/

/-- **What a tree has.** The rows of the splits aren't counted, since the check builds them from two numbers each. -/
structure Size where
  splits : Nat := 0
  /-- Lines of all derivations. -/
  lines : Nat := 0
  /-- Rows that are named in them, once for each use. -/
  uses : Nat := 0
  depth : Nat := 0
  deriving DecidableEq, Repr

def ruleUses : M23Round.Rule → Nat
  | .sum ps => ps.length
  | .div _ _ => 1

def Tree.size : Tree → Size
  | .leaf D => { lines := D.lines.length, uses := (D.lines.map (ruleUses ·.how)).sum + 1 }
  | .split _ _ T U =>
    let t := T.size; let u := U.size
    ⟨t.splits + u.splits + 1, t.lines + u.lines, t.uses + u.uses, max t.depth u.depth + 1⟩

/-- Every split adds one leaf. -/
def Tree.leaves : Tree → Nat
  | .leaf _ => 1
  | .split _ _ T U => T.leaves + U.leaves

theorem Tree.leaves_eq : ∀ T : Tree, T.leaves = T.size.splits + 1
  | .leaf _ => rfl
  | .split _ _ T U => by
    show T.leaves + U.leaves = T.size.splits + U.size.splits + 1 + 1
    rw [T.leaves_eq, U.leaves_eq]; omega

end Cleap.Bridge.M34Split
