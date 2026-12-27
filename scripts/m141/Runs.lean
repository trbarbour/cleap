import Lean
import Measure
import Cleap.Bridge.M141Pick

/-!
# Step M141: the bakery and the exams, read and checked by each way to look lines up

`run.sh` runs this in step M121's package, whose `Measure` reads requests and derivations. `PROTOCOL.md` says what is measured.
`M141_FILE` has one derivation a line. `M141_MODE` is `long` (reading, the store, every check, and two wrong lines) or `short` (the checks alone). The output is raw: one line for each time, in microseconds.
**Where the kernel doesn't give the expected answer, the run ends.**
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round M121Measure
open Cleap.Bridge.M112Store Cleap.Bridge.M141Pick

deriving instance ToExpr for Con
deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation
deriving instance ToExpr for Tree
deriving instance ToExpr for Given
deriving instance ToExpr for Why
deriving instance ToExpr for Refused

namespace M141Runs

/-! ## Evidence as a user writes it -/

def src : Src → String | .row i => s!".row {i}" | .line i => s!".line {i}" | .unknown i => s!".unknown {i}"
def lineText (l : Line) : String :=
  let how := match l.how with
    | .sum ps => s!".sum [{", ".intercalate (ps.map fun (p : Int × Src) => s!"({p.1}, {src p.2})")}]"
    | .div d s => s!".div {d} ({src s})"
  s!"⟨{how}, ({l.says.1}, {l.says.2})⟩"
def listText (D : Derivation) : String := s!"(⟨[{", ".intercalate (D.lines.map lineText)}], {src D.last}⟩ : Derivation)"
def treeText : Tree → String
  | .leaf => ".leaf"
  | .node k l v r => s!"(.node {k} {treeText l} {lineText v} {treeText r})"
def givenText (D : Derivation) : String := s!"(⟨{treeText (Tree.ofList D.lines)}, {src D.last}⟩ : Given)"

/-! ## Wrong lines -/

/-- The constant of line `i` raised by one. -/
def raised (i : Nat) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with says := (l.says.1, l.says.2 + 1) } }

/-! ## The kernel -/

/-- The choice that is measured, with the numbers of PROTOCOL.md. -/
def shape : Derivation → Way := byShape 16 16
def length : Derivation → Way := byLength 16 .near
def byShapes (n : Nat) (gs : List Con) (D : Derivation) : Option Refused := checkPick shape n gs D
def byLengths (n : Nat) (gs : List Con) (D : Derivation) : Option Refused := checkPick length n gs D
/-- The lines are looked at, and nothing is checked. -/
def load (D : Derivation) : Nat := D.lines.length
/-- The whole tree is made. -/
def store (D : Derivation) : Option Nat := (Tree.ofList D.lines).sized

@[noinline] def accepts (env : Kernel.Environment) (type value : Expr) : MetaM Bool :=
  return (env.addDeclCore 0 0 (.thmDecl { name := `m141, levelParams := [], type, value }) none).isOk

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
  let (n, gs, d) := (toExpr x.n, toExpr x.gs, toExpr D)
  let one (what : String) (f : Name) := (what, mkApp3 (mkConst f) n gs d, toExpr said)
  return #[one "list" ``M23Round.check, one "tree" ``checkTree, ("given", mkApp3 (mkConst ``checkGiven) n gs (toExpr (Given.of D)), toExpr (some said)), one "near" ``checkNear, one "shape" ``byShapes, one "length" ``byLengths]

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
  for run in [0:3] do
    for (what, text) in turned #[("list", listText x.D), ("given", givenText x.D)] run do
      let (parse, elab_) ← readText text
      put h x s!"parse {what}" run parse
      put h x s!"elaborate {what}" run elab_
    let d := toExpr x.D
    let more := #[("load", mkApp (mkConst ``load) d, toExpr x.D.lines.length), ("store", mkApp (mkConst ``store) d, toExpr (some x.D.lines.length))]
    for (what, e, said) in turned ((← checks x x.D) ++ more) (run * 3) do put h x s!"check {what}" run (← asks e said)
  for (place, i) in [("early", 0), ("late", last)] do
    let D := raised i x.D
    match M23Round.check x.n x.gs D with
    | some (.line j _) => unless i = j do throwError "{x.name}: line {j} is named instead of {i}"
    | _ => throwError "{x.name}: line {i} isn't named"
    for (what, e, said) in ← checks x D do put h x s!"{place} {what}" 0 (← asks e said)

/-- Every way three times, the first counted after one that isn't. -/
def short (h : IO.FS.Handle) (x : Asked) : MetaM Unit := do
  let all := (← checks x x.D).filter (·.1 != "given")
  let some (_, e, said) := all[0]? | return
  discard <| asks e said
  for run in [0:3] do
    for (what, e, said) in turned all run do put h x s!"check {what}" run (← asks e said)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let some file ← IO.getEnv "M141_FILE" | throwError "M141_FILE isn't set"
  let some out ← IO.getEnv "M141_OUT" | throwError "M141_OUT isn't set"
  let mode := (← IO.getEnv "M141_MODE").getD "long"
  let h ← IO.FS.Handle.mk out .write
  for s in ← IO.FS.lines file do
    let x ← ofExcept (Asked.read s)
    if mode == "short" then short h x else long h x
    h.flush

end M141Runs
