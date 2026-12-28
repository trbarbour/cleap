import Lean
import Measure
import Cleap.Bridge.M121Client
import Cleap.Bridge.M121Long
import Cleap.Bridge.M166Guards

/-!
# Step M166: rows made from the guards without their zeros, in the kernel's check and in the whole command

`run.sh` runs this in step M121's package, whose `Measure` reads requests and derivations. `PROTOCOL.md` says what is measured. The queries and the evidence are made as in step M159's `Runs.lean`, from which the first half is copied.
`M166_FILE` has one request with its derivation a line, and `M166_OUT` gets the records. `M166_MODE` is `all`, `short` (without the parts), `refs` (one guard named by many lines), `always` (without the rule, against today's), `public` (step M166A: the public command before and after), `depth` (the smallest recursion depth), or a way: then one whole command for the request `M166_NAME`, or none for `load`, so that the memory of the process can be measured.
**Where the commands don't say the same, or don't leave the same theorem, the run ends.** Lean's ordinary limits hold for all that is measured.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round M121Measure
open Cleap.Bridge.M159Confirm (Part Check runWith packedCheck pickedCheck plainCheck)
open Cleap.Bridge.M166Guards (rowsCheck pickedRows)
open Cleap.Bridge.M166Rows (thinRows thinCon)
open Cleap.Source (Ty Ctx)

namespace M166Runs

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

/-- Another order for each run. -/
def turned {α : Type} (xs : List α) (k : Nat) : List α := let k := k % max 1 xs.length; xs.drop k ++ xs.take k

/-- The constant of line `i` raised by one. -/
def raised (i : Nat) (D : Derivation) : Derivation := { D with lines := D.lines.modify i fun l => { l with says := (l.says.1, l.says.2 + 1) } }

def put (h : IO.FS.Handle) (x : Asked) (what : String) (run us : Nat) : CommandElabM Unit := h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{what}\t{run}\t{us}"



/-! ## The commands -/

def ways : List (String × String × Check) := [("today", "#m159_before", plainCheck), ("picked", "#m159_picked", pickedCheck), ("rows", "#m166_confirm", pickedRows)]
def rowWays : List (String × String × Check) := [("today", "#m159_before", plainCheck), ("always", "#m166_always", rowsCheck)]
/-- The public command before and after step M166A. -/
def publicWays : List (String × String × Check) := [("before", "#m159_before", plainCheck), ("now", "#logic_neg_confirm", M19Confirm.checked)]
def text (cmd ev : String) : String := s!"{cmd} asked.ans by {ev} as t"

abbrev Out := String → String → Nat → Nat → CommandElabM Unit
def out (h : IO.FS.Handle) (x : Asked) : Out := fun what way run us => h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{what}\t{way}\t{run}\t{us}"

/-- The commands in turns, after one that isn't counted, and whether they say the same. -/
def turns (put : Out) (x : Asked) (what : String) (D : Derivation) (good : Bool) (runs : Nat) (ways := ways) : CommandElabM Unit := do
  let stxs ← ways.mapM fun (way, cmd, _) => return (way, cmd, ← parse (text cmd (evidence D)))
  let some (_, cmd, stx) := stxs.head? | return
  let (first, _) ← command cmd stx
  unless first.statement.isSome == good do throwError "{x.name}, {what}: {first.messages}"
  for run in [0:runs] do
    for (way, cmd, stx) in turned stxs run do
      let (said, us) ← command cmd stx
      unless said == first do throwError "{x.name}, {what}, {way}: {said.messages} in place of {first.messages}"
      put what way run us

/-- The kernel's check of the evidence alone, in microseconds, and the heartbeats of the whole command until it ends. -/
def checkTime (check : Check) (stx : Syntax) : CommandElabM (Nat × Nat) := do
  let s ← get
  let ends ← IO.mkRef (0, 0)
  let beats ← IO.mkRef 0
  let start ← IO.getNumHeartbeats
  let done (p : Part) : BaseIO Unit := do
    let now ← IO.monoNanosNow
    match p with | .evidence => ends.set (now, 0) | .check => do ends.modify fun e => (e.1, now); beats.set ((← IO.getNumHeartbeats) - start) | _ => pure ()
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) <| liftTermElabM do discard <| runWith `parts check ⟨stx[1]⟩ (some ⟨stx[2][1]⟩) `t done
  set s
  let (a, b) ← ends.get
  return ((b - a) / 1000, ← beats.get)

/-! ## The rows alone

The kernel makes every row of the request, and counts the numbers in them and adds their constants. -/

def sizeOf (rs : List M150Sparse.Thin) : Int := rs.foldr (fun r n => r.1.foldr (fun p m => p.2 + m) (r.2 + n)) 0
noncomputable def rowsToday (e : Cleap.Source.Tm [] .nat) : Int := sizeOf ((system (numIx .nil) 0 e).2.map thinCon)
noncomputable def rowsNew (e : Cleap.Source.Tm [] .nat) : Int := sizeOf (thinRows (numIx .nil) 0 e).2

def construct (put : Out) (x : Asked) (runs : Nat) : CommandElabM Unit := do
  let said := sizeOf (x.rows.map M150Sparse.packRow)
  for run in [0:runs] do
    for (way, f) in turned [("today", ``rowsToday), ("rows", ``rowsNew)] run do
      let us ← liftTermElabM do
        let type ← mkEq (mkApp (mkConst f) (mkConst `asked.body)) (toExpr said)
        let value ← mkEqRefl (toExpr said)
        let env := (← getEnv).toKernelEnv
        let t ← IO.monoNanosNow
        let r ← M132Fresh.checkHere (.ofKernelEnv env) 0 0 (.thmDecl { name := `asked.rows, levelParams := [], type, value }) none
        unless r matches .ok _ do throwError "{x.name}: the kernel has other rows"
        return ((← IO.monoNanosNow) - t) / 1000
      put "construct" way run us

/-! ## One guard, named again and again -/

/-- `D`, and then `k` more lines that each repeat a row of the request: row 0 always, or one row after the other. -/
def again (x : Asked) (one : Bool) (k : Nat) : Derivation :=
  let more := (List.range k).filterMap fun j =>
    let i := if one then 0 else j % x.rows.length
    x.rows[i]?.map fun c => ⟨.sum [(1, .row i)], c⟩
  { x.D with lines := x.D.lines ++ more }

def refs (put : Out) (x : Asked) (runs : Nat) : CommandElabM Unit := do
  for (which, one) in [("one row", true), ("many rows", false)] do
    for k in [0, 32, 128] do
      let stx ← parse (text "#m159_before" (evidence (again x one k)))
      for run in [0:runs] do
        for (way, how) in turned [("today", plainCheck), ("packed", packedCheck), ("made", rowsCheck)] run do put s!"{which}, {k} more" way run (← checkTime how stx).1

/-! ## Running -/

def env (name : String) : IO String := do
  let some value ← IO.getEnv name | throw <| .userError s!"{name} isn't set"
  return value

/-- The smallest `maxRecDepth` with which `cmd` accepts, if that is at most Lean's ordinary 512. -/
def depth (cmd : String) (stx : Syntax) : CommandElabM Nat := do
  let mut lo := 0
  let mut hi := 512
  while hi > lo + 1 do
    let mid := (lo + hi) / 2
    let (said, _) ← withScope (fun s => { s with opts := maxRecDepth.set s.opts mid }) do command cmd stx
    if said.statement.isSome then hi := mid else lo := mid
  return hi

def unlimited (o : Options) : Options := maxRecDepth.set (maxHeartbeats.set o 0) 100000

elab "measured" : command => do
  let xs ← (← IO.FS.lines (← env "M166_FILE")).mapM fun s => ofExcept (Asked.read s)
  let mode ← env "M166_MODE"
  if mode == "all" || mode == "short" || mode == "refs" || mode == "always" || mode == "public" || mode == "depth" then
    let runs := (← env "M166_RUNS").toNat!
    let h ← IO.FS.Handle.mk (← env "M166_OUT") .write
    for x in xs do
      let s ← get
      withScope (fun s => { s with opts := unlimited s.opts }) do declare x
      let put := out h x
      if mode == "refs" then
        refs put x runs
        set s
        h.flush
        continue
      if mode == "depth" then
        for (way, cmd, _) in ways ++ rowWays.drop 1 do put "depth" way 0 (← depth cmd (← parse (text cmd (evidence x.D))))
        set s
        h.flush
        continue
      if mode == "always" || mode == "public" then
        let ways := if mode == "public" then publicWays else rowWays
        turns put x "whole" x.D true runs ways
        let stx ← parse (text "#m159_before" (evidence x.D))
        for run in [0:runs] do
          for (way, _, how) in turned ways run do
            let (us, beats) ← checkTime how stx
            put "check" way run us
            put "heartbeats" way run beats
        turns put x "line 0 wrong" (raised 0 x.D) false 1 ways
        turns put x "last line wrong" (raised (x.D.lines.length - 1) x.D) false 1 ways
        set s
        h.flush
        continue
      turns put x "whole" x.D true runs
      if mode == "all" then
        let stx ← parse (text "#m159_before" (evidence x.D))
        for run in [0:runs] do
          for (way, _, how) in turned (ways ++ [("packed", "", packedCheck), ("made", "", rowsCheck)]) run do put "check" way run (← checkTime how stx).1
        withScope (fun s => { s with opts := unlimited s.opts }) do construct put x runs
      turns put x "line 0 wrong" (raised 0 x.D) false 1
      turns put x "last line wrong" (raised (x.D.lines.length - 1) x.D) false 1
      set s
      h.flush
  else
    let name ← env "M166_NAME"
    for x in xs do if x.name == name then
      withScope (fun s => { s with opts := unlimited s.opts }) do declare x
      let cmd := ((ways.find? (·.1 == mode)).map (·.2.1)).getD "#m159_before"
      let stx ← parse (text cmd (evidence x.D))
      unless mode == "load" do
        unless (← command cmd stx).1.statement.isSome do throwError "{x.name}: refused"

end M166Runs

measured
