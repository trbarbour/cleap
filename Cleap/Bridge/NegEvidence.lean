import Cleap.Bridge.M19Cert
import Cleap.Bridge.M81Shown

/-!
# Cleap.Bridge.NegEvidence: finding evidence that no rule beside the table answers (step M81A)

doc/reports/REPORT-M81.md, section 3. `#logic_neg_show` runs these ordinary programs on the rows of the guards. **Nothing here is trusted**: the kernel checks what is found
(`M81Shown.absentOk`), and a wrong guess only costs time.

* `points`: fractions that satisfy the guards, by the simplex method on exact fractions, with the smallest index first so that it ends.
* `pairSum`: whether the rule `freeN` would have answered.
-/

namespace Cleap.Bridge.NegEvidence

open Cleap.Bridge.AbsCases (Row pairProposer admits)
open Cleap.Bridge.M81Shown (Evidence)

/-- A row of the simplex method: its unknown in the basis, the coefficients, the right side. -/
private structure Basic where
  unknown : Nat
  coeffs : Array Rat
  right : Rat
  deriving Inhabited

private def Basic.minus (r p : Basic) (c : Rat) : Basic := { r with coeffs := r.coeffs.zipWith (fun a b => a - c * b) p.coeffs, right := r.right - c * p.right }

/-- Unknowns from `real` on are artificial. They are driven to zero, and none comes in again. -/
private def solve (real : Nat) : Nat → Array Basic → Option (Array Basic)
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

/-- **Fractions `≥ 0` that satisfy all rows**, over one divisor. A row without a constant is left out: no check reads it. -/
def points (n : Nat) (guards : List Row) : Option (Nat × List Nat) := do
  let rows := (guards.filterMap fun r => r.const.map fun (k : Int) => ((r.coeffs.map fun (c : Int) => (c : Rat)).toArray, r.rel, ((k : Int) : Rat))).toArray
  let m := rows.size
  let start := rows.mapIdx fun i (coeffs, rel, k0) =>
    let slack := (Array.range m).map fun k => if k == i && rel == .le then (1 : Rat) else 0
    let sign : Rat := if k0 > 0 then -1 else 1
    { unknown := n + m + i, coeffs := (coeffs ++ slack).map (sign * ·), right := -k0 * sign : Basic }
  let done ← solve (n + m) 10000 start
  let ys : List Rat := (List.range n).map fun j => ((done.find? (·.unknown == j)).map (·.right)).getD 0
  let d := ys.foldl (fun (d : Nat) (y : Rat) => Nat.lcm d y.den) 1
  return (d, ys.map fun y => (y * (d : Rat)).num.toNat)

/-- Whether a sum of one or two guards refutes them, by the numbers that `leftOut?` tries for the rule `freeN`. -/
def pairSum (n : Nat) (rows : List Row) : Bool :=
  (pairProposer n rows).any fun ls =>
    let used := (rows.zip ls).filter (·.2 != 0)
    let sum (f : Row → Int) := (used.map fun (r, l) => (l : Int) * f r : List Int).foldl (· + ·) (0 : Int)
    used.all (fun (r, l) => admits r.rel l && r.const.isSome) && (List.range n).all (fun j => decide (0 ≤ sum (·.coeffs.getD j 0))) && decide (0 < sum (·.const.getD 0))

/-- **The evidence for these rows**, or `none` where `freeN` would have answered, so that there is none. `freeN` peels off each number of unknowns up to `n`, and only the last has guards. -/
def propose (n : Nat) (rows : List Row) : Option Evidence :=
  match points n rows with
  | some p => some (.fractions (List.replicate n (1, []) ++ [p]))
  | none => if pairSum n rows then none else some .run

end Cleap.Bridge.NegEvidence
