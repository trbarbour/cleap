import Cleap.Bridge.M30Bound
import Cleap.Bridge.M34Split

/-!
# Cleap.Bridge.M34Find: a finder that splits where step M30 stops (step M34, an experiment)

doc/TASK-LEAN-AFTER-588.md M34; doc/reports/REPORT-M34.md. Where step M30's finder stops, its method has a corner of the region that the rows
allow in fractions, and some number there isn't whole. The finder here splits that unknown just below the number, so that the corner is on neither side,
and asks step M30 about each side. **Nothing here is trusted**: a reply carries its evidence.

* `Reply n gs`: a tree that `M34Split.check` accepts, or numbers that satisfy the rows, each with the proof, or the reason of the stop.
  **An exclusion needs both sides; a point needs one** (`join`). A side without an answer leaves the whole without one, unless the other has a point.
* `Limits`: one budget of splits and one of simplex steps, for the whole tree. With no split allowed this is step M30's finder.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the replies say of the original term.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M34Find

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round (Src)
open Cleap.Bridge.M30Bound (Tab)
open Cleap.Bridge.M34Split

/-! ## Replies -/

/-- **Why there is no answer.** None of these says anything about the rows. The reason is that of the first side that was left open. -/
inductive Stop where
  /-- The budget of splits is used up. In brackets, why step M30's finder stopped there. -/
  | splits (last : M30Bound.Stop)
  /-- Step M30's finder came to a limit of its own, or the simplex steps are used up. -/
  | finder (why : M30Bound.Stop)
  /-- No corner with a fraction to split at. -/
  | noFraction
  deriving DecidableEq, Repr

inductive Reply (n : Nat) (gs : List Con) where
  | excluded (T : Tree) (ok : check n gs T = none)
  | point (y : List Nat) (length : y.length = n) (solves : Sol gs y)
  | stopped (why : Stop)

structure Limits where
  /-- In the whole tree, so also the most that one path can have. -/
  splits : Nat := 20
  /-- Steps of the simplex method, in the whole tree. -/
  pivots : Nat := 2000
  /-- For step M30's finder, at each node. -/
  rounds : Nat := 8
  facts : Nat := 60

/-- What is left of the two budgets. -/
structure Left where
  splits : Nat
  pivots : Nat

structure Work where
  /-- Splits that were tried. -/
  splits : Nat
  pivots : Nat
  deriving DecidableEq, Repr

/-! ## Where to split -/

/-- The first unknown whose number at the corner isn't whole, and that number rounded down. -/
def fraction (n : Nat) (t : Tab) : Option (Nat × Nat) :=
  (List.range n).findSome? fun j => (t.eqns.find? (·.owner == Src.unknown j)).bind fun r =>
    if r.const % t.den = 0 then none else some (j, (r.const / t.den).toNat)

/-- The place to split, from the corner that step M30's method reaches with the rows alone, and the steps that are left. -/
def place (n : Nat) (gs : List Con) (pivots : Nat) : Except Stop (Nat × Nat) × Nat :=
  match (M30Bound.start n (gs.zipIdx.map fun (c, i) => (Src.row i, (c.cs, c.k)))).settle pivots with
  | (.reached t, left) => ((fraction n t).elim (.error .noFraction) .ok, left)
  | (.spent, left) => (.error (.finder .pivots), left)
  | (.clash .., left) => (.error .noFraction, left)

/-! ## The finder -/

variable {n : Nat} {gs : List Con}

/-- **The replies of the two sides as one for the parent.** No case lets one side alone exclude. -/
def join {j k : Nat} (h : j < n) : Reply n (below n j k gs) → Reply n (above n j k gs) → Reply n gs
  | .point y hl hy, _ => .point y hl ((sides_iff h).mpr (.inl hy))
  | _, .point y hl hy => .point y hl ((sides_iff h).mpr (.inr hy))
  | .excluded T hT, .excluded U hU => .excluded (.split j k T U) (check_split.mpr ⟨h, hT, hU⟩)
  | .stopped w, _ | _, .stopped w => .stopped w

/-- Whether the parent needs no second side. -/
def Reply.solves : Reply n gs → Bool
  | .point .. => true
  | _ => false

def Reply.excludes : Reply n gs → Bool
  | .excluded .. => true
  | _ => false

/-- The tree. The first number is a bound on the depth, for the recursion alone. -/
def grow (lim : Limits) (n : Nat) : Nat → Left → (gs : List Con) → Reply n gs × Left
  | depth, left, gs =>
    let (r, w) := M30Bound.find { rounds := lim.rounds, pivots := left.pivots, facts := lim.facts } n gs
    let left := { left with pivots := left.pivots - w.pivots }
    match r with
    | .excluded D ok => (.excluded (.leaf D) (check_leaf.mpr ok), left)
    | .point y hl hy => (.point y hl hy, left)
    | .stopped .pivots => (.stopped (.finder .pivots), left)
    | .stopped (.refused why) => (.stopped (.finder (.refused why)), left)
    | .stopped why => match depth, left.splits with
      | 0, _ | _, 0 => (.stopped (.splits why), left)
      | depth + 1, splits + 1 => match place n gs left.pivots with
        | (.error why, pivots) => (.stopped why, { left with pivots })
        | (.ok (j, k), pivots) =>
          if h : j < n then
            let (T, left) := grow lim n depth ⟨splits, pivots⟩ (below n j k gs)
            if T.solves then (join h T (.stopped .noFraction), left) else
            let (U, left) := grow lim n depth left (above n j k gs)
            (join h T U, left)
          else (.stopped .noFraction, { left with pivots })

/-- **The finder**, for `n` unknowns and the rows `gs`. -/
def find (lim : Limits) (n : Nat) (gs : List Con) : Reply n gs × Work :=
  let (r, left) := grow lim n lim.splits ⟨lim.splits, lim.pivots⟩ gs
  (r, ⟨lim.splits - left.splits, lim.pivots - left.pivots⟩)

/-! ## What a reply says -/

theorem Reply.unsolvable {r : Reply n gs} (h : r.excludes = true) (y : List Nat) : ¬ Sol gs y := by
  cases r with
  | excluded T ok => exact check_sound ok
  | point | stopped => cases h

theorem Reply.solvable {r : Reply n gs} (h : r.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := by
  cases r with
  | point y hl hy => exact ⟨y, hl, hy⟩
  | excluded | stopped => cases h

/-- **An exclusion of the parent is one of each side.** So a side that was left open is no part of any exclusion. -/
theorem join_excludes {j k : Nat} {h : j < n} {T : Reply n (below n j k gs)} {U : Reply n (above n j k gs)} :
    (join h T U).excludes = true ↔ T.excludes = true ∧ U.excludes = true := by
  cases T <;> cases U <;> constructor <;> intro h <;>
    first | exact ⟨rfl, rfl⟩ | rfl | exact nomatch h | exact nomatch h.1 | exact nomatch h.2

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Reply (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work := find lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Reply (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work := find lim _ _

/-- **An exclusion is one of the original term**: it has no total value. -/
theorem seek_excl (h : (seek lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Reply.unsolvable h y hy

theorem seekValue_excl (h : (seekValue lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Reply.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. Outside it the rows can leave out what the term needs. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Reply.solvable h)

end Request

end Cleap.Bridge.M34Find
