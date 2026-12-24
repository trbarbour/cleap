import Cleap.Bridge.M13Sum

/-!
# Cleap.Bridge.M16Root: one sum of guards above the bounds reached from zero (step M16, an experiment)

doc/TASK-LEAN-AFTER-451.md M16; doc/reports/REPORT-M16.md. The rule `freeN` adds the guards up and reads the sum at zero: no
number is below zero. More is known without any case split. A guard such as `1 ≤ 2a` can be repaired only by raising `a`, so
every solution **in natural numbers** has `a` at least 1. Here the sum is read at the point that raising reaches from zero.

**No rule and no table reads this module.** It isolates finding F3 of step M13: no split, no requested value, and no node of a
tree.

* `rootBound`, `rootBound_le`: the point, `boundAt` of `M13Sum` from zero, and why each solution is above it.
* `rootOk`, `rootOk_sound`, `rootCheck_excl`: the check. **A certificate is a list of multipliers.** It names no bound; the
  check computes the bound from the guards again.
* `rootOk_of_zero`: raising loses nothing. Multipliers that refute at zero refute above the raised bounds too.
* `no_sum_above`: what no multipliers can do. A solution in fractions that is above a point rules out every sum above that point.
  With the point zero this tells a certificate that a proposer missed from one that doesn't exist.

**Why the bound may be used although a solution in fractions is below it.** `1 ≤ 2a` has the solution one half, and the bound
says `1 ≤ a`. The claim to prove is about results, whose unknowns are natural numbers (`system_sol`). Dividing by 2 and rounding
up is sound for those and only for those. So a sum above the bound can refute a system that has solutions in fractions, and no
sum at zero can.
-/

namespace Cleap.Bridge.M16Root

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.Diff (maxEach raisedBy round rounds roundsDone)
open Cleap.Bridge.AbsCases (Proposer pairProposer firstOk firstOk_spec)
open Cleap.Bridge.M13Sum
open Cleap.Source (Ctx Ty Tm Val Env)
open Cleap.Bridge.SumFibre (numIx)

/-! ## The check -/

/-- No bound but that the unknowns are natural numbers. -/
def zeros (n : Nat) : List Nat := List.replicate n 0

/-- **The bounds of the root**: what raising reaches from zero. -/
def rootBound (n : Nat) (gs : List Con) : List Nat := boundAt gs (zeros n) .raised

/-- **Every solution is above them.** -/
theorem rootBound_le {n : Nat} {gs : List Con} {y : List Nat} (hy : Sol gs y) (hl : y.length = n) :
    LE (rootBound n gs) y :=
  boundAt_le hy (hl ▸ LE.zeros y : LE (zeros n) y) .raised

/-- **The check**: one sum of the guards, positive at the bounds, which are computed here. -/
def rootOk (n : Nat) (gs : List Con) (ls : List Int) : Bool := sumOk gs (rootBound n gs) ls

/-- **Soundness**: what the check accepts has no solution. -/
theorem rootOk_sound {n : Nat} {gs : List Con} {ls : List Int} (h : rootOk n gs ls = true) {y : List Nat}
    (hl : y.length = n) : ¬ Sol gs y := fun hy => sumOk_sound h hy (rootBound_le hy hl)

/-- **A system with a solution is never refuted**, whatever the multipliers. -/
theorem rootOk_of_sol {n : Nat} {gs : List Con} {y : List Nat} (hy : Sol gs y) (hl : y.length = n) (ls : List Int) :
    rootOk n gs ls = false := by
  cases h : rootOk n gs ls with
  | false => rfl
  | true => exact absurd hy (rootOk_sound h hl)

/-- The check is that of a tree of step M13 with one node. -/
theorem refutesSum_root (n : Nat) (gs : List Con) (ls : List Int) :
    refutesSum n gs [.sum .raised ls] = rootOk n gs ls := by
  show (match (if rootOk n gs ls then some [] else none : Option (List (List Nat))) with
    | some ys => nodesOk gs [] (ys ++ [])
    | none => false) = _
  cases rootOk n gs ls <;> rfl

/-- The check of a certificate for the guards of a term. -/
def rootCheck {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (ls : List Int) : Bool :=
  rootOk (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 ls

/-- **An accepted certificate excludes every value of the term.** -/
theorem rootCheck_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {ls : List Int} (h : rootCheck ρ e ls = true) :
    Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨_, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  rootOk_sound h hl hy

/-! ## Raising loses nothing -/

theorem LE.refl : ∀ xs : List Nat, LE xs xs
  | [] => .nil
  | _ :: xs => .cons (Nat.le_refl _) (LE.refl xs)

theorem LE.trans : ∀ {xs ys zs : List Nat}, LE xs ys → LE ys zs → LE xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hl, .cons h' hl' => .cons (Nat.le_trans h h') (LE.trans hl hl')

theorem lift_ge {s : Int} : ∀ {cs : List Int} {xs xs' : List Nat}, lift s cs xs = some xs' → LE xs xs'
  | [], _, _, h | _ :: _, [], _, h => nomatch h
  | c :: cs, x :: xs, xs', h => by
    unfold lift at h
    split at h
    · cases h; exact .cons (Nat.le_add_right _ _) (LE.refl xs)
    · obtain ⟨ys, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .cons (Nat.le_refl _) (lift_ge hs)

theorem solve_ge {gs : List Con} : ∀ {k : Nat} {x x' : List Nat}, solve gs k x = .least x' → LE x x'
  | 0, _, _, h => nomatch h
  | k + 1, x, x', h => by
    unfold solve at h
    split at h
    · cases h; exact LE.refl x
    · split at h
      · rename_i hl; exact LE.trans (lift_ge hl) (solve_ge h)
      · cases h

theorem raisedBy_ge (x : List Nat) (c : Con) : LE x (raisedBy x c) := by
  unfold raisedBy
  split
  · cases h : lift (dot c.cs x + c.k) c.cs x with
    | none => exact LE.refl x
    | some x' => exact lift_ge h
  · exact LE.refl x

theorem maxEach_ge : ∀ {xs ys : List Nat}, xs.length = ys.length → LE xs (maxEach xs ys)
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => .cons (Nat.le_max_left _ _) (maxEach_ge (Nat.succ.inj h))

theorem round_ge (gs : List Con) (x : List Nat) : LE x (round gs x) := by
  suffices h : ∀ (cs : List Con) (z : List Nat), LE x z → LE x (cs.foldl (fun y c => maxEach y (raisedBy x c)) z) from
    h gs x (LE.refl x)
  intro cs
  induction cs with
  | nil => exact fun _ hz => hz
  | cons c cs ih => exact fun z hz => ih _ (LE.trans hz (maxEach_ge (hz.length.symm.trans (raisedBy_ge x c).length)))

theorem rounds_ge (gs : List Con) : ∀ (k : Nat) (x : List Nat), LE x (rounds gs k x)
  | 0, x => LE.refl x
  | k + 1, x => LE.trans (round_ge gs x) (rounds_ge gs k (round gs x))

/-- **Raising never goes down.** -/
theorem rootBound_ge (n : Nat) (gs : List Con) : LE (zeros n) (rootBound n gs) := by
  unfold rootBound
  rw [boundAt_raised]
  split
  · rename_i hs; exact solve_ge hs
  · exact rounds_ge gs roundsDone (zeros n)

/-- **Raising loses nothing**: multipliers that refute at zero, as `freeN` reads them, refute above the raised bounds. -/
theorem rootOk_of_zero {n : Nat} {gs : List Con} {ls : List Int} (h : sumOk gs (zeros n) ls = true) :
    rootOk n gs ls = true := sumOk_mono (rootBound_ge n gs) h

/-! ## What no multipliers can do -/

theorem dot_scale (d : Nat) : ∀ (A : List Int) (p : List Nat), dot A (p.map (d * ·)) = d * dot A p
  | [], _ | _ :: _, [] => (Int.mul_zero _).symm
  | a :: A, x :: p => by
    show a * ((d * x : Nat) : Int) + dot A (p.map (d * ·)) = d * (a * x + dot A p)
    rw [dot_scale d A p, Int.mul_add, Int.natCast_mul, Int.mul_left_comm]

/-- **A solution in fractions above a point rules out every sum above that point**: `y` over the common denominator `d`. With the
point zero it is `no_sum_of_fraction` of step M13. -/
theorem no_sum_above {gs : List Con} {p y : List Nat} {d : Nat} (hd : 0 < d)
    (hy : ∀ c ∈ gs, dot c.cs y + d * c.k ≤ 0) (hl : LE (p.map (d * ·)) y) (ls : List Int) : sumOk gs p ls = false := by
  cases h : sumOk gs p ls with
  | false => rfl
  | true =>
    exfalso
    unfold sumOk at h
    split at h
    · rename_i A K hc
      have h := Bool.and_eq_true_iff.mp h
      have h1 := combine_le hc hy
      have h2 := dot_mono h.1 hl
      rw [dot_scale] at h2
      have h3 : 0 < (d : Int) * (dot A p + K) := Int.mul_pos (Int.natCast_pos.mpr hd) (of_decide_eq_true h.2)
      rw [Int.mul_add] at h3
      omega
    · cases h

/-! ## A finder

With the proposers of `freeN`, unchanged. Both see the same coefficients; only the constants of the rows are those at the bounds. -/

theorem firstOk_mem {p : List Int → Bool} : ∀ {ls : List (List Int)} {l : List Int}, firstOk p ls = some l → l ∈ ls
  | [], _, h => nomatch h
  | l' :: ls, l, h => by
    unfold firstOk at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (firstOk_mem h)

/-- The first proposal that the check accepts, at zero or above the raised bounds. -/
def find? (P : Proposer) (n : Nat) (gs : List Con) (b : Bound) : Option (List Int) :=
  let p := boundAt gs (zeros n) b
  firstOk (sumOk gs p) (P n (rowsAt gs p))

theorem rowsAt_coeffs (gs : List Con) (p : List Nat) (i : Nat) :
    ((rowsAt gs p).getD i ⟨[], none, .le⟩).coeffs = (gs.getD i ⟨0, [], 0⟩).cs := by
  unfold rowsAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases gs[i]? <;> rfl

/-- **The bounds don't change what pairs propose**: the proposer reads the coefficients alone. So two runs differ in the check only. -/
theorem pairProposer_rowsAt (n : Nat) (gs : List Con) (p q : List Nat) :
    pairProposer n (rowsAt gs p) = pairProposer n (rowsAt gs q) := by
  have hl : ∀ p, (rowsAt gs p).length = gs.length := fun _ => List.length_map _
  unfold pairProposer
  simp only [rowsAt_coeffs, hl]

/-- **Where pairs find a sum at zero they find one above the raised bounds**, among the same proposals. -/
theorem find?_pairs {n : Nat} {gs : List Con} {ls : List Int} (h : find? pairProposer n gs .start = some ls) :
    (find? pairProposer n gs .raised).isSome := by
  refine Cleap.Bridge.AbsCases.firstOk_isSome (l := ls) ?_ (rootOk_of_zero (firstOk_spec h))
  exact pairProposer_rowsAt n gs _ _ ▸ firstOk_mem h

/-- **What is found above the raised bounds checks**, whatever the proposer. -/
theorem find?_raised {P : Proposer} {n : Nat} {gs : List Con} {ls : List Int} (h : find? P n gs .raised = some ls) :
    rootOk n gs ls = true := firstOk_spec h

end Cleap.Bridge.M16Root
