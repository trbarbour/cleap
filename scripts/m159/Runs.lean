import Lean
import Measure
import Cleap.Bridge.M121Client
import Cleap.Bridge.M121Long
import Cleap.Bridge.M159Confirm

/-!
# Step M159: whole confirmation commands, today's and two that pack

`run.sh` runs this in step M121's package, whose `Measure` reads requests and derivations. `PROTOCOL.md` says what is measured.
`M159_FILE` has one request with its derivation a line. For each the program declares a query whose guards are the request's rows, in the form that `#logic_graph` writes, and then gives the commands the evidence as text.
`M159_MODE` is `all` (parsing, the whole commands, the parts of each, and wrong evidence), `short` (the whole commands and the checks), `usual` (what each command says under Lean's usual limits), or `today`, `packed` or `picked`: one whole command for the request `M159_NAME`, or none for `load`, so that the memory of the process can be measured.
**Where the commands don't say the same, or don't leave the same theorem, the run ends.**
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round M121Measure
open Cleap.Bridge.M159Confirm (written Part Check runWith packedCheck pickedCheck)
open Cleap.Source (Ty Ctx)

namespace M159Runs

/-! ## Evidence as a user writes it -/

def src : Src → String | .row i => s!".row {i}" | .line i => s!".line {i}" | .unknown i => s!".unknown {i}"
def howText : Rule → String
  | .sum ps => s!".sum [{", ".intercalate (ps.map fun (p : Int × Src) => s!"({p.1}, {src p.2})")}]"
  | .div d s => s!".div {d} ({src s})"
def evidence (D : Derivation) : String :=
  s!"(.guards ⟨[{", ".intercalate (D.lines.map fun l => s!"⟨{howText l.how}, ({l.says.1}, {l.says.2})⟩")}], {src D.last}⟩)"

/-! ## A query with these guards -/

/-- As `#logic_graph` writes a number. -/
def int : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def nat : Expr := mkConst ``Ty.nat
def ctx : Nat → Expr
  | 0 => mkApp (mkConst ``List.nil [0]) (mkConst ``Ty)
  | n + 1 => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Ty) nat (ctx n)

/-- The unknown `i` of `n`. -/
def var (n : Nat) : Nat → Expr
  | 0 => mkApp2 (mkConst ``Cleap.Source.Var.here) (ctx (n - 1)) nat
  | i + 1 => mkApp4 (mkConst ``Cleap.Source.Var.there) (ctx (n - 1)) nat nat (var (n - 1) i)

/-- `Σ cs · y + k ≤ 0`, with the terms that aren't zero. -/
def atom (n : Nat) (vars : Array Expr) (r : Row) : MetaM Expr := do
  let vt := mkApp2 (mkConst ``Cleap.Source.Var) (ctx n) nat
  let pt := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Int) vt
  let ts ← mkListLit pt ((r.1.zipIdx.filter (·.1 != 0)).map fun (c, i) => mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Int) vt (int c) vars[i]!)
  return mkApp4 (mkConst ``Cleap.Source.Tm.atom) (ctx n) (mkConst ``Cleap.Source.Rel.le) ts (int r.2)

def body (n : Nat) (rows : List Row) : MetaM Expr := do
  let vars := (Array.range n).map (var n)
  let mut e := mkApp3 (mkConst ``Cleap.Source.Tm.var) (ctx n) nat vars[0]!
  for r in rows.reverse do e := mkApp4 (mkConst ``Cleap.Source.Tm.guard) (ctx n) nat (← atom n vars r) e
  for i in [0:n] do
    let Γ := ctx (n - 1 - i)
    e := mkAppN (mkConst ``Cleap.Source.Tm.let_) #[Γ, nat, nat, mkApp2 (mkConst ``Cleap.Source.Tm.free) Γ nat, e]
  return e

/-- A query without public numbers. -/
def closed (S : KicsLean.TypingCtx) (body : Cleap.Source.Tm [] .nat) : NegTable.NegQuery [] .nat := NegTable.NegQuery.ofNumSel S [] body (fun _ h => nomatch h) .nil

/-- Its only input. -/
def input : NegTable.Inp [] := Cleap.Source.Env.nil

/-- The rows that the checks of this query use. -/
def rowsOf (e : Cleap.Source.Tm [] .nat) : Nat × List Row :=
  let s := Cleap.Bridge.LeastPoint.system (Cleap.Bridge.SumFibre.numIx .nil) 0 e
  (s.1, s.2.map fun c => (c.cs, c.k))

structure Asked where
  name : String
  n : Nat
  rows : List Row
  D : Derivation

def Asked.read (s : String) : Except String Asked := do
  let [name, n, rows, D] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow, ← readDerivation D⟩

unsafe def rowsNowUnsafe (name : Name) : MetaM (Nat × List Row) := do
  let e := mkApp (mkConst ``rowsOf) (mkConst name)
  evalExpr (Nat × List Row) (← inferType e) e
@[implemented_by rowsNowUnsafe] opaque rowsNow (name : Name) : MetaM (Nat × List Row)

/-- `asked.negQuery`, and `asked.ans`, an answer about every value. The rows are read back from the query, and have to be the request's. -/
def declare (x : Asked) : CommandElabM Unit := do
  let add (name : Name) (type value : Expr) : MetaM Unit := do
    addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
    compileDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  liftTermElabM do
    let tm := mkApp2 (mkConst ``Cleap.Source.Tm) (ctx 0) nat
    add `asked.body tm (← body x.n x.rows)
    let back ← rowsNow `asked.body
    unless back == (x.n, x.rows) do throwError "{x.name}: the query has other rows"
    let q ← mkAppM ``closed #[← mkAppM ``Cleap.Bridge.NegTable.NegQuery.S #[mkConst ``M121Client.bakery.negQuery], mkConst `asked.body]
    addDecl (.defnDecl { name := `asked.negQuery, levelParams := [], type := ← inferType q, value := q, hints := .abbrev, safety := .safe })
  elabCommand (← `(noncomputable def $(mkIdent `asked.ans) := NegTable.replyAny M121Client.bakery.negChecker $(mkIdent `asked.negQuery) M121Client.bakery.negTable (NegTable.Request.any input) M121Client.runBakery))
  if (← get).messages.hasErrors then throwError "{x.name}: {← (← get).messages.toList.mapM (·.data.toString)}"

/-! ## The commands -/

def timed {α : Type} (x : CommandElabM α) : CommandElabM (α × Nat) := do
  let t ← IO.monoNanosNow
  let y ← x
  return (y, ((← IO.monoNanosNow) - t) / 1000)

def parse (text : String) : CommandElabM Syntax := do ofExcept (Parser.runParserCategory (← getEnv) `command text)

/-- What the user gets: the messages without the command's name, and the theorem with its axioms. -/
structure Said where
  messages : List String
  statement : Option Expr
  axioms : List String
  deriving BEq

/-- One command on the evidence, in microseconds. The state is put back. -/
def command (cmd : String) (stx : Syntax) (opts : Options → Options := id) (thm : Name := `asked.t) : CommandElabM (Said × Nat) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let (_, us) ← timed <| withScope (fun s => { s with opts := opts (Elab.async.set s.opts false) }) do elabCommand stx
  let messages ← (← get).messages.toList.mapM fun m => return (← m.data.toString).replace cmd "#"
  let some info := (← getEnv).find? thm | set s; return (⟨messages, none, []⟩, us)
  let axioms ← liftCoreM (collectAxioms thm)
  set s
  return (⟨messages, some info.type, (axioms.toList.map toString).mergeSort⟩, us)

/-- The parts of one command: microseconds for the request, the evidence, the check and the rest. -/
def parts (check : Check) (ans by_ : Term) : CommandElabM (List (String × Nat)) := do
  let s ← get
  let ends ← IO.mkRef (#[] : Array (String × Nat))
  let t ← IO.monoNanosNow
  let done (p : Part) : BaseIO Unit := do
    let now ← IO.monoNanosNow
    ends.modify (·.push ((match p with | .request => "request" | .evidence => "evidence" | .check => "check" | .rest => "rest"), now))
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) <| liftTermElabM do discard <| runWith `parts check ans (some by_) `t done
  set s
  let mut before := t
  let mut out := []
  for (p, now) in (← ends.get) do
    out := out ++ [(p, (now - before) / 1000)]
    before := now
  return out

def ways : List (String × String × Check) := [("today", "#logic_neg_confirm", M19Confirm.checked), ("packed", "#m159_confirm", packedCheck), ("picked", "#m159_picked", pickedCheck)]
/-- Another order for each run. -/
def turned {α : Type} (xs : List α) (k : Nat) : List α := let k := k % max 1 xs.length; xs.drop k ++ xs.take k
def text (cmd : String) (D : Derivation) : String := s!"{cmd} asked.ans by {evidence D} as t"

/-- The constant of line `i` raised by one. -/
def raised (i : Nat) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with says := (l.says.1, l.says.2 + 1) } }

def put (h : IO.FS.Handle) (x : Asked) (what : String) (run us : Nat) : CommandElabM Unit := h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{what}\t{run}\t{us}"

/-- The commands on the same evidence, in turns, and whether they say the same. -/
def compare (h : IO.FS.Handle) (x : Asked) (what : String) (D : Derivation) (good : Bool) (runs : Nat) (thm : Name := `asked.t) : CommandElabM Unit := do
  let stxs ← ways.mapM fun (way, cmd, _) => return (way, cmd, ← parse (text cmd D))
  let some (_, cmd, stx) := stxs.head? | return
  let (first, _) ← command cmd stx (thm := thm)
  unless first.statement.isSome == good do throwError "{x.name}, {what}: {first.messages}"
  for run in [0:runs] do
    for (way, cmd, stx) in turned stxs run do
      let (said, us) ← command cmd stx (thm := thm)
      unless said == first do throwError "{x.name}, {what}, {way}: {said.messages} in place of {first.messages}"
      put h x s!"{what} {way}" run us

/-- The evidence as the commands see it. -/
def made (x : Asked) : CommandElabM Expr := do
  let stx ← parse (text "#logic_neg_confirm" x.D)
  liftTermElabM do instantiateMVars (← Term.withSynthesize <| Term.elabTermEnsuringType stx[2][1] (mkConst ``M19Cert.Evidence))

/-- Whether Lean cut a long list into parts bound by `let`. -/
def cut (x : Asked) : CommandElabM Bool := return ((← made x).find? (·.isLet)).isSome

/-- The rule has to see every number of the evidence, whatever Lean makes of the text. -/
def seen (x : Asked) : CommandElabM Unit := do
  let w ← made x
  let cs := x.D.lines.flatMap (·.says.1)
  unless written w == (cs.length, cs.countP (· == 0)) do throwError "{x.name}: the rule sees {written w} numbers and noughts of {(cs.length, cs.countP (· == 0))}"

def measure (h : IO.FS.Handle) (x : Asked) (short : Bool) : CommandElabM Unit := do
  let s ← get
  seen x
  declare x
  compare h x "whole" x.D true 3
  for run in [0:3] do
    unless short do
      let (_, us) ← timed (parse (text "#logic_neg_confirm" x.D))
      put h x "parse" run us
    let stx ← parse (text "#logic_neg_confirm" x.D)
    for (way, _, how) in turned ways run do
      for (part, us) in ← parts how ⟨stx[1]⟩ ⟨stx[2][1]⟩ do
        if !short || part == "check" then put h x s!"{part} {way}" run us
  unless short do
    compare h x "early" (raised 0 x.D) false 1
    compare h x "late" (raised (x.D.lines.length - 1) x.D) false 1
  set s
  h.flush

/-- A query of `#logic_graph` itself, step M121's bakery with ten days and a public number. -/
def public_ (h : IO.FS.Handle) : CommandElabM Unit := do
  let s ← get
  let demand := [40, 50, 61, 37, 71, 47, 52, 66, 43, 58]
  let x : Asked := ⟨"public-bakery-10", 10, [], Cleap.Bridge.M121Long.baked 12 demand 48⟩
  elabCommand (← `(noncomputable def $(mkIdent `asked.ans) := M121Client.bakery.replyAny (NegTable.Request.any (M121Client.bakery.input 48)) M121Client.runBakery))
  let thm := `Cleap.Bridge.M121Client.bakery ++ `t
  compare h x "whole" x.D true 3 thm
  compare h x "early" (raised 0 x.D) false 1 thm
  compare h x "late" (raised 10 x.D) false 1 thm
  set s

/-- **Under Lean's usual limits**: the first words of each command's message. -/
def usual (h : IO.FS.Handle) (x : Asked) : CommandElabM Unit := do
  let s ← get
  declare x
  for (way, cmd, _) in ways do
    let (said, _) ← command cmd (← parse (text cmd x.D)) fun o => maxRecDepth.set (maxHeartbeats.set o maxHeartbeats.defValue) maxRecDepth.defValue
    let word := if said.statement.isSome then "accepted" else ((" ".intercalate said.messages).take 160).toString.replace "\n" " "
    h.putStrLn s!"{x.name}\t{way}\t{word}"
  set s
  h.flush

def env (name : String) : IO String := do
  let some value ← IO.getEnv name | throw <| .userError s!"{name} isn't set"
  return value

/-- Reads the environment, and measures. -/
elab "measured" : command => do
  let xs ← (← IO.FS.lines (← env "M159_FILE")).mapM fun s => ofExcept (Asked.read s)
  let mode ← env "M159_MODE"
  if mode == "all" || mode == "short" then
    let h ← IO.FS.Handle.mk (← env "M159_OUT") .write
    if mode == "all" then public_ h
    for x in xs do measure h x (mode == "short")
  else if mode == "seen" then
    for x in xs do seen x
    let cuts ← xs.filterM cut
    logInfo m!"the rule sees every number of {xs.size} derivations; Lean cut {cuts.size} of them into parts"
  else if mode == "early" then
    let h ← IO.FS.Handle.mk (← env "M159_OUT") .write
    for x in xs do
      let s ← get
      declare x
      compare h x "early" (raised 0 x.D) false 5
      set s
  else if mode == "usual" then
    let h ← IO.FS.Handle.mk (← env "M159_OUT") .write
    for x in xs do usual h x
  else
    let name ← env "M159_NAME"
    for x in xs do if x.name == name then
      declare x
      let cmd := ((ways.find? (·.1 == mode)).map (·.2.1)).getD "#logic_neg_confirm"
      let stx ← parse (text cmd x.D)
      unless mode == "load" do
        unless (← command cmd stx).1.statement.isSome do throwError "{x.name}: refused"

end M159Runs

set_option maxHeartbeats 0
set_option maxRecDepth 100000
measured
