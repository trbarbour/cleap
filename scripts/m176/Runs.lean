import Lean
import Measure
import Cleap.Bridge.M121Client
import Cleap.Bridge.M121Long
import Cleap.Bridge.M159Confirm
import Cleap.Bridge.M176Read

/-!
# Step M176: evidence elaborated by Lean, read from its syntax, and written without its zeros

`run.sh` runs this in step M121's package, whose `Measure` reads requests and derivations. `PROTOCOL.md` says what is measured. The queries are made as in step M166's `Runs.lean`, from which the first half is copied.
`M176_FILE` has one request with its derivation a line, and `M176_OUT` gets the records. `M176_MODE` is `all`, `whole` (without the parts), `let` (only the evidence with a part bound by `let`), `look` (a reading that fails at the last word), `public` (step M176A: the command before and now), `called` (of that, only the evidence that is left to Lean), `paired` (that and the right evidence), `limits` (what each way answers under Lean's ordinary limits, and its heartbeats), or a way: then one whole command for the request `M176_NAME`, or none for `load`, so that the memory of the process can be measured. The ways `before` and `now` of step M176A get the evidence that is left to Lean, so that its instructions can be counted.
**Where the ways don't say the same, or don't leave the same theorem, the run ends**, but not in `limits`, which is about that.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.M23Round M121Measure
open Cleap.Bridge.M159Confirm (Part runWith)
open Cleap.Source (Ty Ctx)

namespace M176Runs

/-! ## Evidence as a user writes it -/

def src : Src → String | .row i => s!".row {i}" | .line i => s!".line {i}" | .unknown i => s!".unknown {i}"
def howText : Rule → String
  | .sum ps => s!".sum [{", ".intercalate (ps.map fun (p : Int × Src) => s!"({p.1}, {src p.2})")}]"
  | .div d s => s!".div {d} ({src s})"
/-- With `row` for the numbers of a line. -/
def derivation (row : List Int → String) (D : Derivation) : String :=
  s!"⟨[{", ".intercalate (D.lines.map fun l => s!"⟨{howText l.how}, ({row l.says.1}, {l.says.2})⟩")}], {src D.last}⟩"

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

/-! ## The ways -/

def withZeros (D : Derivation) : String := s!"(.guards {derivation toString D})"
/-- The last row is bound by a `let` around the evidence, so `written%` leaves the evidence to Lean at once. -/
def bound (n : Nat) (D : Derivation) : String :=
  let end_ (l : Line) := s!"⟨{howText l.how}, (none, {l.says.2})⟩"
  let ls := D.lines.dropLast.map (fun l => s!"⟨{howText l.how}, ({l.says.1}, {l.says.2})⟩") ++ D.lines.getLast?.toList.map end_
  s!"(let none : List Int := {(D.lines.getLast?.map (·.says.1)).getD (List.replicate n 0)}; .guards ⟨[{", ".intercalate ls}], {src D.last}⟩)"

/-- All is written out but the very last word, so `written%` reads the whole before it leaves the evidence to Lean. -/
def nearly (D : Derivation) : String := s!"(.guards ⟨[{", ".intercalate (D.lines.map fun l => s!"⟨{howText l.how}, ({l.says.1}, {l.says.2})⟩")}], (last)⟩)"

/-- The evidence as text. -/
def ways : List (String × (Nat → Derivation → String)) :=
  [("today", fun _ => withZeros), ("written", fun _ D => s!"(written% {withZeros D})"),
   ("sparse", fun n D => s!"(.guards (sparse% {n} {derivation (fun cs => toString (M150Sparse.pack 0 cs)) D}))")]
def boundWays : List (String × (Nat → Derivation → String)) := [("today", bound), ("written", fun n D => s!"(written% {bound n D})")]

/-- For step M176A, the public command: today's text for the command as it was until then, and for the command now. -/
def publicWays : List (String × (Nat → Derivation → String)) := [("before", fun _ => withZeros), ("now", fun _ => withZeros)]
/-- All is written out but the last word, which is a call. So the command reads everything, and then leaves the evidence to Lean. -/
def called (_ : Nat) (D : Derivation) : String := s!"(.guards ⟨[{", ".intercalate (D.lines.map fun l => s!"⟨{howText l.how}, ({l.says.1}, {l.says.2})⟩")}], id ({src D.last})⟩)"
def calledWays : List (String × (Nat → Derivation → String)) := [("before", called), ("now", called)]

/-- The command of a way. Step M176 gives other evidence to the command as it was. -/
def cmdOf (way : String) : String := if way == "now" then "#logic_neg_confirm" else "#m176_before"
def text (ev : String) (way := "today") : String := s!"{cmdOf way} asked.ans by {ev} as t"

abbrev Out := String → String → Nat → Nat → CommandElabM Unit
def out (h : IO.FS.Handle) (x : Asked) : Out := fun what way run us => h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{what}\t{way}\t{run}\t{us}"

/-- The whole command in turns, from its text to its message, after one round that isn't counted. All have to say the same.
**One exception, which is recorded in `M176_OUT.other`**: evidence that both refuse where one of the messages quotes a limit, since a command that has used less so far meets another limit first. -/
def turns (other : String → String → String → CommandElabM Unit) (put : Out) (x : Asked) (what : String) (D : Derivation) (good : Bool) (runs : Nat) (ways : List (String × (Nat → Derivation → String))) : CommandElabM Unit := do
  let texts := ways.map fun (way, ev) => (way, text (ev x.n D) way)
  let mut first? : Option Said := none
  for run in [0:runs + 1] do
    for (way, text) in turned texts run do
      let (stx, read) ← timed (parse text)
      let (said, us) ← command (cmdOf way) stx
      let first := first?.getD said
      first? := some first
      unless first.statement.isSome == good do throwError "{x.name}, {what}: {first.messages}"
      unless said == first do
        unless said.statement.isNone && first.statement.isNone && (said.messages ++ first.messages).any fun m => (m.splitOn "maximum").length > 1 do
          throwError "{x.name}, {what}, {way}: {said.messages} in place of {first.messages}"
        other what way s!"{said.messages} in place of {first.messages}"
      if run > 0 then
        put what way (run - 1) (read + us)
        if what == "whole" then put "parse" way (run - 1) read

/-- The parts of the command in microseconds, and its heartbeats until the evidence is read and until the check ends. -/
def parts (put : Out) (x : Asked) (runs : Nat) : CommandElabM Unit := do
  let stxs ← ways.mapM fun (way, ev) => return (way, ← parse (text (ev x.n x.D)))
  for run in [0:runs + 1] do
    for (way, stx) in turned stxs run do
      let s ← get
      let at_ ← IO.mkRef (#[] : Array (Nat × Nat))
      let start := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
      withScope (fun s => { s with opts := Elab.async.set s.opts false }) <| liftTermElabM do
        discard <| runWith `parts M19Confirm.checked ⟨stx[1]⟩ (some ⟨stx[2][1]⟩) `t fun _ => do at_.modify (·.push (← IO.monoNanosNow, ← IO.getNumHeartbeats))
      set s
      let #[request, evidence, checked, rest] ← at_.get | throwError "{x.name}: other parts"
      if run > 0 then
        for (what, from_, to) in [("request", start, request), ("evidence", request, evidence), ("check", evidence, checked), ("rest", checked, rest)] do put what way (run - 1) ((to.1 - from_.1) / 1000)
        put "heartbeats, evidence" way (run - 1) (evidence.2 - start.2)
        put "heartbeats, check" way (run - 1) (checked.2 - start.2)

/-- What `written%` costs in the worst case where it doesn't help: microseconds and heartbeats of a reading that fails at the last word. -/
def looks (h : IO.FS.Handle) (x : Asked) (runs : Nat) : CommandElabM Unit := do
  let ev : Term := ⟨(← parse (text (nearly x.D)))[2][1]⟩
  for run in [0:runs] do
    let start := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
    let read := (M176Written.evidence? ev).isSome
    if read then throwError "{x.name}: this isn't written out"
    let (us, beats) := (((← IO.monoNanosNow) - start.1) / 1000, (← IO.getNumHeartbeats) - start.2)
    h.putStrLn s!"{x.name}\t{run}\t{us}\t{beats}"

/-! ## Running -/

def env (name : String) : IO String := do
  let some value ← IO.getEnv name | throw <| .userError s!"{name} isn't set"
  return value

def unlimited (o : Options) : Options := maxRecDepth.set (maxHeartbeats.set o 0) 100000

elab "measured" : command => do
  let xs ← (← IO.FS.lines (← env "M176_FILE")).mapM fun s => ofExcept (Asked.read s)
  let mode ← env "M176_MODE"
  if mode == "all" || mode == "whole" || mode == "let" || mode == "look" || mode == "public" || mode == "called" || mode == "paired" || mode == "limits" then
    let runs := (← env "M176_RUNS").toNat!
    let h ← IO.FS.Handle.mk (← env "M176_OUT") .write
    let others ← IO.FS.Handle.mk s!"{← env "M176_OUT"}.other" .write
    for x in xs do
      let s ← get
      withScope (fun s => { s with opts := unlimited s.opts }) do declare x
      if mode == "limits" then
        for (way, ev) in if (← IO.getEnv "M176_PUBLIC").isSome then publicWays else ways do
          let (said, us) ← command (cmdOf way) (← parse (text (ev x.n x.D) way))
          let answer := if said.statement.isSome then "accepted" else (("".intercalate said.messages).splitOn "\n").head!
          h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{way}\t{us}\t{answer}"
      else if mode == "look" then looks h x runs
      else
        let put := out h x
        let turns := fun (what : String) (D : Derivation) (good : Bool) (runs : Nat) (ways : List (String × (Nat → Derivation → String))) => turns (ways := ways) (put := put) (x := x) (what := what) (D := D) (good := good) (runs := runs) fun what way said => others.putStrLn s!"{x.name}\t{what}\t{way}\t{said.replace "\n" " "}"
        if mode == "called" || mode == "paired" then
          if mode == "paired" then turns "whole" x.D true runs publicWays
          turns "left to Lean" x.D true runs calledWays
          set s
          h.flush
          continue
        if mode == "public" then
          turns "whole" x.D true runs publicWays
          if x.D.lines.length > 15 || x.name.startsWith "fill" then turns "left to Lean" x.D true runs calledWays
          turns "line 0 wrong" (raised 0 x.D) false 1 publicWays
          turns "last line wrong" (raised (x.D.lines.length - 1) x.D) false 1 publicWays
          set s
          h.flush
          continue
        if mode != "let" then turns "whole" x.D true runs ways
        if mode == "all" then parts put x runs
        if mode == "all" || mode == "let" then turns "bound by let" x.D true runs boundWays
        unless mode == "let" do
          turns "line 0 wrong" (raised 0 x.D) false (if mode == "all" then 3 else 1) ways
          turns "last line wrong" (raised (x.D.lines.length - 1) x.D) false (if mode == "all" then 3 else 1) ways
      set s
      h.flush
  else
    let name ← env "M176_NAME"
    for x in xs do if x.name == name then
      withScope (fun s => { s with opts := unlimited s.opts }) do declare x
      unless mode == "load" do
        let some (_, ev) := (ways ++ calledWays).find? (·.1 == mode) | throwError "no such way: {mode}"
        unless (← command (cmdOf mode) (← parse (text (ev x.n x.D) mode))).1.statement.isSome do throwError "{x.name}: refused"

end M176Runs

measured
