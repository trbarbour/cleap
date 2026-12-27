import Lean
import Measure

/-!
# Step M121: the applications' derivations, read and checked

For each line of the file `M121_CORPUS`: the derivation is parsed and elaborated as source text, made as a term by program, checked by the kernel as `check n rows D = none` with `rfl`, and checked by the compiled function. Medians of
three, in microseconds. An axiom isn't possible in such a proof. The control is the last line's constant raised by one: the kernel must refuse it. `run.sh` runs this.
-/

open Lean Meta Elab Command
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round M121Measure

deriving instance ToExpr for Con
deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation

namespace M121Replay

/-- A derivation as a user writes it. -/
def source (D : Derivation) : String :=
  let src : Src → String | .row i => s!".row {i}" | .line i => s!".line {i}" | .unknown i => s!".unknown {i}"
  let line (l : Line) : String :=
    let how := match l.how with
      | .sum ps => s!".sum [{", ".intercalate (ps.map fun (p : Int × Src) => s!"({p.1}, {src p.2})")}]"
      | .div d s => s!".div {d} ({src s})"
    s!"⟨{how}, ({l.says.1}, {l.says.2})⟩"
  s!"(⟨[{", ".intercalate (D.lines.map line)}], {src D.last}⟩ : Derivation)"

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

def three (x : MetaM Unit) : MetaM Nat := do
  let mut ts := #[]
  for _ in [0:3] do
    let t ← IO.monoNanosNow
    x
    ts := ts.push (((← IO.monoNanosNow) - t) / 1000)
  return median ts

/-- The kernel's answer, on a statement of its own each time. -/
@[noinline] def kernel (env : Kernel.Environment) (type value : Expr) : MetaM Bool :=
  return (env.addDeclCore 0 0 (.thmDecl { name := `m121, levelParams := [], type, value }) none).isOk

/-- Functions of their own and never inlined, so that each run does the work. -/
@[noinline] def term (D : Derivation) : MetaM Expr := return toExpr D
@[noinline] def compiled (n : Nat) (gs : List Con) (D : Derivation) : MetaM Bool := return (Cleap.Bridge.M23Round.check n gs D).isNone

def raised (D : Derivation) : Derivation :=
  { D with lines := D.lines.dropLast ++ (D.lines.getLast?.map fun l => { l with says := (l.says.1, l.says.2 + 1) }).toList }

def statement (r : Request) (D : Expr) : MetaM Expr := do
  mkEq (mkApp3 (mkConst ``Cleap.Bridge.M23Round.check) (toExpr r.unknowns) (toExpr r.guards) D) (← mkAppOptM ``Option.none #[mkConst ``Refused])

def one (s : String) : MetaM Unit := do
  let [name, n, rows, proof] := s.splitOn "\t" | throwError "no line: {s}"
  let r ← ofExcept (readRequest s!"{name}\tany\t{n}\t{rows}")
  let D ← ofExcept (readDerivation proof)
  let env := (← getEnv).toKernelEnv
  let value ← mkEqRefl (← mkAppOptM ``Option.none #[mkConst ``Refused])
  if ← kernel env (← statement r (toExpr (raised D))) value then throwError "{name}: a wrong derivation was accepted"
  let text := source D
  let read ← three do
    let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term text)
    let e ← Term.TermElabM.run' (Term.elabTermAndSynthesize stx none)
    if e.hasSorry then throwError "{name}: not read"
  let made ← IO.mkRef (mkNatLit 0)
  let make ← three do made.set (← term D)
  let type ← statement r (← made.get)
  let checked ← three do unless ← kernel env type value do throwError "{name}: refused"
  let ran ← three do unless ← compiled r.unknowns r.guards D do throwError "{name}: refused"
  IO.println ("\t".intercalate ([name, toString D.lines.length, toString text.length] ++ [read, make, checked, ran].map toString))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let some file ← IO.getEnv "M121_CORPUS" | throwError "M121_CORPUS isn't set"
  for s in ← IO.FS.lines file do one s

end M121Replay
