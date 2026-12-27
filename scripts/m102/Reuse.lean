import Cleap.Bridge.M84Once
import Cleap.Bridge.M9Client
import Cleap.Bridge.M12Client
import Cleap.Bridge.M13Client

/-!
# What the kernel does with a search that is asked for several times (step M102, private to this directory)

A reply without a certificate asks three questions about one system: is there a tree (`refute?`), does its absence mean anything (`settled`), and what is the reason (`searchFrom`).
Here the kernel alone answers them, together in one term, for five requests that depend on this search. `ask` has the ways: `look_only` is the first question alone; `old` has a pass for
each trial; `onePass` is step M84's search; in `onePassShared` the first question uses its pass too; `rows` and `rowsOnce` put a tree into words. Milliseconds, the median of five.
-/

open Lean Meta Elab Command
open Cleap.Bridge.LeastPoint

namespace M102

def isOpen : Shared → Bool
  | .undecided .. => true
  | _ => false

/-- The three questions for one search `f`, where `g` looks for the tree. -/
def three (g f : Nat → List Con → Shared) (s : Nat × List Con) : Bool :=
  shares s.2 && ((Cleap.Bridge.M84Once.tree (g s.1 s.2)).isNone && (Cleap.Bridge.M84Once.exact s.1 (f s.1 s.2) || isOpen (f s.1 s.2)))

def first (n : Nat) (gs : List Con) : Shared := search gs points [List.replicate n 0]
def kept (n : Nat) (gs : List Con) : Shared := (Cleap.Bridge.M84Once.scan gs points [List.replicate n 0]).shared

/-- One question alone. -/
def one (g : Nat → List Con → Shared) (s : Nat × List Con) : Bool := (Cleap.Bridge.M84Once.tree (g s.1 s.2)).isNone

def words (rows : List Con → List Step → List (Nat × List Nat) → List Row) (s : Nat × List Con) : Nat :=
  ((refute? s.1 s.2).map fun ss => (rows s.2 ss [(0, List.replicate s.1 0)]).length).getD 0

def kernelMs (e : Expr) : MetaM Nat := do
  let mut ts := #[]
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    let v ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
    let t1 ← IO.monoNanosNow
    if v.isAppOf ``Bool.rec then throwError "stuck"
    ts := ts.push ((t1 - t0) / 1000)
  return (ts.qsort (· < ·))[2]!

def ask : List (Name × (Expr → MetaM Expr)) :=
  let on (g f : Name) : Expr → MetaM Expr := fun s => mkAppM ``three #[mkConst g, mkConst f, s]
  [(`look_only, fun s => mkAppM ``one #[mkConst ``first, s]), (`old, on ``first ``searchFrom), (`onePass, on ``first ``Cleap.Bridge.M84Once.searchFromOnce), (`onePassShared, on ``kept ``Cleap.Bridge.M84Once.searchFromOnce),
   (`rows, fun s => mkAppM ``words #[mkConst ``Cleap.Bridge.LeastPoint.rows, s]), (`rowsOnce, fun s => mkAppM ``words #[mkConst ``Cleap.Bridge.M84Once.rowsOnce, s])]

/-- `reuse KEY SYSTEM` -/
syntax "reuse " str term : command
elab_rules : command
  | `(reuse $key:str $s:term) => liftTermElabM do
    let s ← instantiateMVars (← Term.elabTermEnsuringType s (some (← mkAppM ``Prod #[mkConst ``Nat, ← mkAppM ``List #[mkConst ``Con]])))
    let ts ← ask.mapM fun (n, f) => return s!"{n} {(← kernelMs (← f s)).toFloat / 1000}"
    IO.println s!"REUSE\t{key.getString}\t{"\t".intercalate ts}"

end M102

open Cleap.Bridge Cleap.Bridge.NegTable
open Cleap.Bridge.SumFibre (numIx)
set_option maxRecDepth 100000
reuse "nested(13, 12)" system (numIx (Inp.env (M9Client.nested.input 13 12))) 0 M9Client.nested.negQuery.body
reuse "nested(2, 1)" system (numIx (Inp.env (M9Client.nested.input 2 1))) 0 M9Client.nested.negQuery.body
reuse "chase" system (numIx (Inp.env M9Client.chase.input)) 0 M9Client.chase.negQuery.body
reuse "gap" system (numIx (Inp.env M12Client.gap.input)) 0 M12Client.gap.negQuery.body
reuse "round3H" system (numIx (Inp.env M13Client.round3H.input)) 0 M13Client.round3H.negQuery.body
