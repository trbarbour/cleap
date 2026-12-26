import Cleap.Bridge.M67Miss

/-!
# Finding the evidence that a rule failed (step M67), private to this directory

Nothing here is trusted: `Failure.ok` checks what is found. `points`: fractions that satisfy the guards, by the simplex method on exact fractions, with the
smallest index first so that it ends. `shortWay`: a shortest way to an open case, one level after the other; `firstWay`: the way of first cases.
-/

open Cleap.Source (Ctx Ty Tm Env Rel)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsRules (leadAtoms)
open Cleap.Bridge.AbsCases
open Cleap.Bridge.LeastPoint (look Con system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M67Miss

namespace M67

/-! ## Fractions -/

/-- `coeffs · y + const ≤ 0`, or `= 0`. -/
structure Row where
  coeffs : Array Rat
  equation : Bool
  const : Rat

/-- A row of the simplex method: its unknown in the basis, the coefficients, the right side. -/
structure Basic where
  unknown : Nat
  coeffs : Array Rat
  right : Rat
  deriving Inhabited

def Basic.minus (r p : Basic) (c : Rat) : Basic := { r with coeffs := r.coeffs.zipWith (fun a b => a - c * b) p.coeffs, right := r.right - c * p.right }

/-- Unknowns from `real` on are artificial. They are driven to zero, and none comes in again. -/
def solve (real : Nat) : Nat → Array Basic → Option (Array Basic)
  | 0, _ => none
  | fuel + 1, rows =>
    let bad := rows.filter (·.unknown ≥ real)
    if bad.all (·.right == 0) then some rows else
    match (List.range real).find? fun j => bad.foldl (fun s r => s + r.coeffs[j]!) 0 > 0 with
    | none => none
    | some j =>
      let better (a b : Nat) : Bool :=
        let (ra, rb) := (rows[a]!, rows[b]!)
        let (qa, qb) := (ra.right / ra.coeffs[j]!, rb.right / rb.coeffs[j]!)
        qa < qb || (qa == qb && ra.unknown < rb.unknown)
      let leaving := (List.range rows.size).foldl (init := none) fun best i =>
        if rows[i]!.coeffs[j]! > 0 then match best with
          | none => some i
          | some b => if better i b then some i else some b
        else best
      match leaving with
      | none => none
      | some i =>
        let c := rows[i]!.coeffs[j]!
        let p : Basic := ⟨j, rows[i]!.coeffs.map (· / c), rows[i]!.right / c⟩
        solve real fuel (rows.mapIdx fun k r => if k == i then p else r.minus p r.coeffs[j]!)

/-- Fractions `≥ 0` that satisfy all rows, over one divisor. -/
def points (n : Nat) (rows : Array Row) : Option (Nat × List Nat) := do
  let m := rows.size
  let start := rows.mapIdx fun i r =>
    let slack := (Array.range m).map fun k => if k == i && !r.equation then (1 : Rat) else 0
    let sign : Rat := if r.const > 0 then -1 else 1
    { unknown := n + m + i, coeffs := (r.coeffs ++ slack).map (sign * ·), right := -r.const * sign : Basic }
  let done ← solve (n + m) 10000 start
  let ys : List Rat := (List.range n).map fun j => ((done.find? (·.unknown == j)).map (·.right)).getD 0
  let d := ys.foldl (fun (d : Nat) (y : Rat) => Nat.lcm d y.den) 1
  return (d, ys.map fun y => (y * (d : Rat)).num.toNat)

variable {Γ : Ctx} {a : Ty}

def sumFor (ρ : Env Γ) (e : Tm Γ a) : Option Failure := do
  let ps ← (List.range (chainLen e + 1)).mapM fun n => match peel n e with
    | none => some (1, [])
    | some body => points n <| ((leadAtoms body).filterMap fun c =>
        let s := splitN n ρ c.ts
        s.rest.map fun r => (⟨(Array.range n).map fun j => ((s.row j : Int) : Rat), c.rel == .eq, ((r + c.k : Int) : Rat)⟩ : Row)).toArray
  return .sum ps

/-! ## Ways -/

/-- One level after the other, up to `fuel` cases. -/
def shortest (gs : List Con) : Nat → List (List Nat × List Nat) → List (List Nat × List Nat) → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, [], [] => none
  | fuel + 1, [], next => shortest gs fuel next.reverse []
  | fuel + 1, (x, way) :: now, next => match look gs x with
    | .step _ ys => shortest gs fuel now ((ys.zipIdx.map fun (y, i) => (y, i :: way)).reverse ++ next)
    | _ => some way.reverse

/-- The first open case in the order of the search. -/
def deepest (gs : List Con) : Nat → List (List Nat × List Nat × Nat) → Option (List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, (x, way, depth) :: rest =>
    if depth ≥ Cleap.Bridge.LeastPoint.points then some way.reverse else
    match look gs x with
    | .step _ ys => deepest gs fuel (ys.zipIdx.map (fun (y, i) => (y, i :: way, depth + 1)) ++ rest)
    | _ => some way.reverse

def shortWay (ρ : Env Γ) (e : Tm Γ a) : Option (List Nat) :=
  let (n, gs) := system (numIx ρ) 0 e
  let x := List.replicate n 0
  (shortest gs 5000 [(x, [])] []).orElse fun _ => deepest gs 20000 [(x, [], 0)]

/-- The way of first cases up to a case that isn't split, or to the search's budget; none if that case is closed. -/
def firstWay (ρ : Env Γ) (e : Tm Γ a) : Option (List Nat) :=
  let (n, gs) := system (numIx ρ) 0 e
  let rec go : Nat → List Nat → Nat → Option (List Nat)
    | 0, _, m => some (List.replicate m 0)
    | k + 1, x, m => match look gs x with
      | .step _ [] => none
      | .step _ (y :: _) => go k y (m + 1)
      | _ => some (List.replicate m 0)
  go Cleap.Bridge.LeastPoint.points (List.replicate n 0) 0

/-- The evidence for a rule: what was found if it passes the check, else a run. -/
def seek (ρ : Env Γ) (e : Tm Γ a) : libXV.Root → Failure
  | .inl .freeN => ((sumFor ρ e).filter fun w => w.ok ρ e (fun _ => false) (.inl .freeN)).getD .run
  | .inr .guardsClash => (((shortWay ρ e).map Failure.case).filter fun w => w.ok ρ e (fun _ => false) (.inr .guardsClash)).getD
    (if searchOk ρ e then .search else .run)
  | _ => .run

end M67
