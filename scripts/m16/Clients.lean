import Cleap.Bridge.A4Tests
import Cleap.Bridge.A5Tests
import Cleap.Bridge.E11Client
import Cleap.Bridge.M10Client
import Cleap.Bridge.M11Client
import Cleap.Bridge.M12Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M16Client
import Cleap.Bridge.M1Client
import Cleap.Bridge.M1Tests
import Cleap.Bridge.M2Client
import Cleap.Bridge.M2Tests
import Cleap.Bridge.M3Client
import Cleap.Bridge.M3Tests
import Cleap.Bridge.M4Client
import Cleap.Bridge.M4Tests
import Cleap.Bridge.M5Client
import Cleap.Bridge.M5Fixtures
import Cleap.Bridge.M5Tests
import Cleap.Bridge.M6Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M7Max
import Cleap.Bridge.M8Client
import Cleap.Bridge.M9Client
import Cleap.Bridge.R1Client
import Cleap.Bridge.R1Tests
import Cleap.Bridge.R2Tests
import Cleap.Bridge.R4Tests
import Measure

/-!
# The queries of the repository (step M16)

Run by `run.sh`. For each query with a table of absence rules, at every input with numbers up to 6 (up to 40 where there is one, or
any), whether a sum above the raised bounds refutes its leading guards where the search of `guardsClash` and a sum at zero don't. The
imports are the modules that declare such a table.
-/

open Lean Elab Command Meta
open Cleap.Source (Ctx Ty Tm Val Env)
open Cleap.Bridge.LeastPoint Cleap.Bridge.NegTable Cleap.Bridge.M13Sum
open Cleap.Bridge.AbsCases (pairProposer)

/-- The environments with numbers up to `m`; none where an input is no number. -/
def envs (m : Nat) : (Γ : Ctx) → List (Env Γ)
  | [] => [.nil]
  | .nat :: Γ => (envs m Γ).flatMap fun ρ => (List.range (m + 1)).map fun k => .cons (.ofNat k) ρ
  | _ => []

/-- Over the inputs: how many systems, open ones, those with a sum at zero, and those with one above the raised bounds only. -/
def scan {Γ : Ctx} {a : Ty} (body : Tm Γ a) : Nat × Nat × Nat × Nat × Nat :=
  (envs (if Γ.length ≤ 1 then 40 else 6) Γ).foldl (init := (0, 0, 0, 0, 0)) fun (k, g, o, z, r) ρ =>
    let (n, gs) := system (Cleap.Bridge.SumFibre.numIx ρ) 0 body
    if gs.isEmpty then (k + 1, g, o, z, r) else
    if (searchFrom n gs) matches .undecided .. then
      let some? (b : Bound) := (Cleap.Bridge.M16Root.find? pairProposer n gs b).isSome || (Cleap.Bridge.M16Root.find? elim n gs b).isSome
      if some? .start then (k + 1, g + 1, o + 1, z + 1, r) else (k + 1, g + 1, o + 1, z, if some? .raised then r + 1 else r)
    else (k + 1, g + 1, o, z, r)

run_cmd liftTermElabM do
  let mut total := (0, 0, 0, 0, 0, 0)
  for (c, i) in (← getEnv).constants.map₁.toList do
    if c.isInternal || !i.type.isAppOfArity ``NegQuery 2 || i.levelParams != [] then continue
    -- the body in full, since the compiler of Lean 4.36.0 fails on the record around it
    let body ← withTransparency .all <| reduce (← mkAppM ``NegQuery.body #[mkConst c])
    let e ← mkAppM ``scan #[body]
    let (k, g, o, z, r) ← unsafe evalExpr (Nat × Nat × Nat × Nat × Nat) (← inferType e) e
    let (q, k', g', o', z', r') := total
    total := (q + 1, k' + k, g' + g, o' + o, z' + z, r' + r)
    if o > 0 || k = 0 then logInfo m!"{c}: {k} inputs, {g} with guards, {o} open, {z} a sum at zero, {r} above the raised bounds only"
  logInfo m!"in all (queries, inputs, with guards, open, at zero, above the raised bounds only): {total}"
