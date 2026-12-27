import Lean
import Measure
import Cleap.Bridge.M150Sparse

/-!
# Step M150: the bakery, the exams and dense controls, checked with sums that leave the zeros out

`run.sh` runs this in step M121's package, whose `Measure` reads requests and derivations. `PROTOCOL.md` says what is measured. Most of the program is step M141's.
`M150_FILE` has one derivation a line. `M150_MODE` is `long` (reading, the conversion, every check, and two wrong lines), `short` (the checks alone), or a way: then it does one check of the request `M150_NAME`, so that the memory of the process can be measured.
**Where the kernel doesn't give the expected answer, the run ends.**
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round M121Measure
open Cleap.Bridge.M150Sparse

deriving instance ToExpr for Con
deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation
deriving instance ToExpr for ThinLine
deriving instance ToExpr for ThinDerivation
deriving instance ToExpr for M23Round.Why
deriving instance ToExpr for Refused

namespace M150Runs

/-! ## Evidence as a user writes it -/

def src : Src → String | .row i => s!".row {i}" | .line i => s!".line {i}" | .unknown i => s!".unknown {i}"
def howText : Rule → String
  | .sum ps => s!".sum [{", ".intercalate (ps.map fun (p : Int × Src) => s!"({p.1}, {src p.2})")}]"
  | .div d s => s!".div {d} ({src s})"
def listText (D : Derivation) : String :=
  s!"(⟨[{", ".intercalate (D.lines.map fun l => s!"⟨{howText l.how}, ({l.says.1}, {l.says.2})⟩")}], {src D.last}⟩ : Derivation)"
def thinText (E : ThinDerivation) : String :=
  s!"(⟨[{", ".intercalate (E.lines.map fun l => s!"⟨{howText l.how}, ({l.says.1}, {l.says.2})⟩")}], {src E.last}⟩ : ThinDerivation)"

/-! ## Wrong lines -/

/-- The constant of line `i` raised by one. -/
def raised (i : Nat) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with says := (l.says.1, l.says.2 + 1) } }

/-! ## The kernel -/

/-- The lines are looked at, and nothing is checked. -/
def load (D : Derivation) : Nat := D.lines.length
/-- The rows of the request that the derivation names, each time that it does. -/
def used (gs : List Con) (D : Derivation) : List (List Int) := D.lines.flatMap fun l => match l.how with
  | .sum ps => ps.filterMap fun p => match p.2 with | .row i => gs[i]?.map (·.cs) | _ => none
  | .div _ (.row i) => (gs[i]?.map (·.cs)).toList
  | .div .. => []
/-- One pass over each. -/
def passes (n : Nat) (rows : List (List Int)) : Bool := rows.all fun cs => (M150Sparse.scan n cs).isSome
noncomputable def passesRaw (n : Nat) (rows : List (List Int)) : Bool := rows.all fun cs => (scanFast n cs).isSome

@[noinline] def accepts (env : Kernel.Environment) (type value : Expr) : MetaM Bool :=
  return (env.addDeclCore 0 0 (.thmDecl { name := `m150, levelParams := [], type, value }) none).isOk

def timed (x : MetaM Unit) : MetaM Nat := do
  let t ← IO.monoNanosNow
  x
  return ((← IO.monoNanosNow) - t) / 1000

/-- The time of the kernel for `e = said`, by `rfl`. -/
def asks (e said : Expr) : MetaM Nat := do
  let type ← mkEq e said
  let value ← mkEqRefl said
  let env := (← getEnv).toKernelEnv
  timed do unless ← accepts env type value do throwError "the kernel refuses"

structure Asked where
  name : String
  n : Nat
  gs : List Con
  D : Derivation

def Asked.read (s : String) : Except String Asked := do
  let [name, n, rows, proof] := s.splitOn "\t" | throw s!"no line: {s}"
  let r ← readRequest s!"{name}\tany\t{n}\t{rows}"
  return ⟨name, r.unknowns, r.guards, ← readDerivation proof⟩

def put (h : IO.FS.Handle) (x : Asked) (what : String) (run : Nat) (us : Nat) : MetaM Unit := do
  h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{what}\t{run}\t{us}"

/-- The checks of `x`'s request on the derivation `D`, and what they have to say. -/
def checks (x : Asked) (D : Derivation) : MetaM (Array (String × Expr × Expr)) := do
  let said := M23Round.check x.n x.gs D
  unless checkPacked x.n x.gs D = said ∧ checkThin x.n x.gs (packed D) = said do throwError "{x.name}: the checks differ"
  let (n, gs, d, e) := (toExpr x.n, toExpr x.gs, toExpr D, toExpr (packed D))
  let one (what : String) (f : Name) (evidence : Expr) := (what, mkApp3 (mkConst f) n gs evidence, toExpr said)
  return #[one "list" ``M23Round.check d, one "packed" ``checkPacked d, one "thin" ``checkThin e, one "packed-raw" ``checkPackedFast d, one "thin-raw" ``checkThinFast e]

def loads (x : Asked) : String × Expr × Expr := ("load", mkApp (mkConst ``load) (toExpr x.D), toExpr x.D.lines.length)

/-- `xs` from entry `k` on, and then the ones before. -/
def turned {α : Type} (xs : Array α) (k : Nat) : Array α := let k := k % xs.size; xs.extract k xs.size ++ xs.extract 0 k

/-- Functions of their own and never inlined, so that each run does the work. -/
@[noinline] def parsed (env : Environment) (text : String) : MetaM Syntax := ofExcept (Parser.runParserCategory env `term text)

def readText (text : String) : MetaM (Nat × Nat) := do
  let stx ← IO.mkRef Syntax.missing
  let env ← getEnv
  let parse ← timed do stx.set (← parsed env text)
  let elab_ ← timed do
    let e ← Term.TermElabM.run' (Term.elabTermAndSynthesize (← stx.get) none)
    if e.hasSorry then throwError "not read"
  return (parse, elab_)

def long (h : IO.FS.Handle) (x : Asked) : MetaM Unit := do
  unless (M23Round.check x.n x.gs x.D).isNone do throwError "{x.name}: refused"
  let last := x.D.lines.length - 1
  let rows := toExpr (used x.gs x.D)
  let more := #[loads x, ("scan", mkApp2 (mkConst ``passes) (toExpr x.n) rows, mkConst ``true), ("scan-raw", mkApp2 (mkConst ``passesRaw) (toExpr x.n) rows, mkConst ``true)]
  for run in [0:3] do
    for (what, text) in turned #[("list", listText x.D), ("thin", thinText (packed x.D))] run do
      let (parse, elab_) ← readText text
      put h x s!"parse {what}" run parse
      put h x s!"elaborate {what}" run elab_
    for (what, e, said) in turned ((← checks x x.D) ++ more) (run * 3) do put h x s!"check {what}" run (← asks e said)
  for (place, i) in [("early", 0), ("late", last)] do
    let D := raised i x.D
    match M23Round.check x.n x.gs D with
    | some (.line j _) => unless i = j do throwError "{x.name}: line {j} is named instead of {i}"
    | _ => throwError "{x.name}: line {i} isn't named"
    for (what, e, said) in ← checks x D do put h x s!"{place} {what}" 0 (← asks e said)

/-- Every way three times, the first counted after one that isn't. -/
def short (h : IO.FS.Handle) (x : Asked) : MetaM Unit := do
  let all ← checks x x.D
  let some (_, e, said) := all[0]? | return
  discard <| asks e said
  for run in [0:3] do
    for (what, e, said) in turned all run do put h x s!"check {what}" run (← asks e said)

/-- One check, for the memory of this process. -/
def once (x : Asked) (way : String) : MetaM Unit := do
  let some (_, e, said) := ((← checks x x.D).push (loads x)).find? (·.1 == way) | throwError "no way {way}"
  discard <| asks e said

def env (name : String) : IO String := do
  let some value ← IO.getEnv name | throw <| .userError s!"{name} isn't set"
  return value

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let xs ← (← IO.FS.lines (← env "M150_FILE")).mapM fun s => ofExcept (Asked.read s)
  let mode ← env "M150_MODE"
  if mode == "long" || mode == "short" then
    let h ← IO.FS.Handle.mk (← env "M150_OUT") .write
    for x in xs do
      if mode == "short" then short h x else long h x
      h.flush
  else
    let name ← env "M150_NAME"
    for x in xs do if x.name == name then once x mode

end M150Runs
