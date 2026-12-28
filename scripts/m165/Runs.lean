import Lean
import Measure
import Cleap.Bridge.M121Client
import Cleap.Bridge.M121Long
import Cleap.Bridge.M165Limits
import Cleap.Bridge.M98Client

/-!
# Step M165: confirmation commands under Lean's ordinary limits, and near the first limit that stops them

`run.sh` runs this in step M121's package, whose `Measure` reads requests and derivations. `PROTOCOL.md` says what is measured. The queries and the evidence are made as in step M159's `Runs.lean`, from which the first half is copied.
`M165_FILE` has one request with its derivation a line, and `M165_OUT` gets the records. `M165_MODE`:

* `times`: the whole commands in turns, `M165_RUNS` times, the look at the evidence alone, and wrong evidence;
* `wrong-first`, `wrong-last`: one kind of wrong evidence, `M165_RUNS` times;
* `check-first`: the kernel's check alone, where line 0 is wrong, `M165_RUNS` times;
* `forms`: the same evidence written in other ways;
* `needs`: how many heartbeats each part takes, and the smallest limits under which each command accepts; `near`: also what each says just below, at and just above those limits;
* `spent`: only the heartbeats, and what each command says under the ordinary limits;
* `counted`: how large a public number may be that the kernel counts.

Nothing ends the run when commands differ: each record says what the command said, and `summary.py` compares.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round M121Measure
open Cleap.Bridge.M159Confirm (written packs Check runWith packedCheck pickedCheck)
open Cleap.Bridge.M165Limits (Look ruledCheck counted uncounted)
open Cleap.Source (Ty Ctx)

namespace M165Runs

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


/-! ## The three commands, and a fourth where the look isn't counted -/

def ways : List (String × String) := [("today", "#logic_neg_confirm"), ("selected", "#m165_selected"), ("picked", "#m159_picked")]
def allWays : List (String × String) := ways ++ [("uncounted", "#m165_uncounted")]
def text (cmd ev : String) (ans : String := "asked.ans") : String := s!"{cmd} {ans} by {ev} as t"

/-- What was said, in one word where the evidence is accepted, and else the first line. A hash of all that the user gets comes with it, so that two records can be compared. -/
def verdict (x : Said) : String :=
  let word := if x.statement.isSome then "accepted" else (("\n".intercalate x.messages).splitOn "\n").head!
  s!"{word}\t{hash (x.messages, x.statement, x.axioms)}"

abbrev Out := String → String → Nat → String → CommandElabM Unit
/-- One record: the request, its lines, what, which run, and the rest. -/
def out (h : IO.FS.Handle) (x : Asked) : Out := fun what way run rest => h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{what}\t{way}\t{run}\t{rest}"

/-- The commands in turns. The first command of all is run once more before, so that no way pays for what is loaded only once. -/
def turns (put : Out) (what ev : String) (runs : Nat) (opts : Options → Options := id) (ways := ways) (ans : String := "asked.ans") (thm : Name := `asked.t) : CommandElabM Unit := do
  let stxs ← ways.mapM fun (way, cmd) => return (way, cmd, ← parse (text cmd ev ans))
  if let (_, cmd, stx) :: _ := stxs then if runs > 1 then discard <| command cmd stx opts thm
  for run in [0:runs] do
    for (way, cmd, stx) in turned stxs run do
      let (said, us) ← command cmd stx opts thm
      put what way run s!"{us}\t{verdict said}"

/-- The evidence as the commands see it. -/
def made (ev : String) : CommandElabM Expr := do
  let stx ← parse (text "#logic_neg_confirm" ev)
  liftTermElabM do instantiateMVars (← Term.withSynthesize <| Term.elabTermEnsuringType stx[2][1] (mkConst ``M19Cert.Evidence))

/-- The look alone, 20 times: microseconds for one, objects for one, and what it says. -/
def look (put : Out) (what ev : String) : CommandElabM Unit := do
  let w ← made ev
  for (way, rule) in [("counted", counted), ("uncounted", uncounted)] do
    let before ← IO.getNumHeartbeats
    let (b, us) ← timed do
      let mut b := false
      for _ in [0:20] do b ← rule w
      return b
    put what way 0 s!"{us / 20}\t{((← IO.getNumHeartbeats) - before) / 20}\t{b}\t{(written w).1}\t{(written w).2}"

/-! ## Evidence written in other ways -/

/-- As `evidence`, where `row` writes the numbers of a line. -/
def evidenceBy (row : Nat → List Int → String) (D : Derivation) : String :=
  s!".guards ⟨[{", ".intercalate (D.lines.zipIdx.map fun (l, i) => s!"⟨{howText l.how}, ({row i l.says.1}, {l.says.2})⟩")}], {src D.last}⟩"

def forms (D : Derivation) : List (String × String) :=
  [("written", evidence D),
   ("rows by let", s!"({String.join (D.lines.zipIdx.map fun (l, i) => s!"let r{i} : List Int := {l.says.1}; ")}{evidenceBy (fun i _ => s!"r{i}") D})"),
   ("zero by let", s!"(let z : Int := 0; {evidenceBy (fun _ cs => s!"[{", ".intercalate (cs.map fun c => if c == 0 then "z" else toString c)}]") D})"),
   ("ones by let", s!"(let o : Int := 1; {evidenceBy (fun _ cs => s!"[{", ".intercalate (cs.map fun c => if c == 0 then "0" else s!"{c} * o")}]") D})"),
   ("defined", "(.guards asked.D)"), ("irreducible", "(.guards asked.shut)"), ("opaque", "(.guards asked.dark)")]

def declareForms (x : Asked) : CommandElabM Unit := do
  let D := s!"((match ({evidence x.D} : M19Cert.Evidence) with | .guards D => D | _ => ⟨[], .row 0⟩) : M23Round.Derivation)"
  for t in [s!"noncomputable def asked.D : M23Round.Derivation := {D}", s!"@[irreducible] noncomputable def asked.shut : M23Round.Derivation := {D}", "opaque asked.dark : M23Round.Derivation := ⟨[], .row 0⟩"] do elabCommand (← parse t)
  if (← get).messages.hasErrors then throwError "{x.name}: {← (← get).messages.toList.mapM (·.data.toString)}"

/-! ## Limits -/

def beats (n : Nat) (o : Options) : Options := maxHeartbeats.set o n
def deep (n : Nat) (o : Options) : Options := maxRecDepth.set o n

/-- Heartbeats of one command when its check begins, and when the check has ended. The kernel's own are the difference: its limit counts only those, and the limit of the rest of the command counts all of them. -/
def spent (check : Check) (ev : String) : CommandElabM (Nat × Nat) := do
  let s ← get
  let at_ ← IO.mkRef (0, 0)
  let stx ← parse (text "#logic_neg_confirm" ev)
  let probe : Check := fun r w => do
    let start := (← readThe Core.Context).initHeartbeats
    let before := (← IO.getNumHeartbeats) - start
    let v ← check r w
    at_.set (before, (← IO.getNumHeartbeats) - start)
    return v
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) <| liftTermElabM do discard <| runWith `probe probe ⟨stx[1]⟩ (some ⟨stx[2][1]⟩) `t
  set s
  at_.get

/-- The kernel's check alone, in microseconds, whether the evidence is accepted or refused. -/
def checkTime (check : Check) (ev : String) : CommandElabM Nat := do
  let s ← get
  let took ← IO.mkRef 0
  let stx ← parse (text "#logic_neg_confirm" ev)
  let probe : Check := fun r w => do
    let start ← IO.monoNanosNow
    let v ← check r w
    took.set (((← IO.monoNanosNow) - start) / 1000)
    return v
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) <| liftTermElabM do
    try discard <| runWith `probe probe ⟨stx[1]⟩ (some ⟨stx[2][1]⟩) `t catch _ => pure ()
  set s
  took.get

/-- The smallest `n` in `(lo, hi]` with `ok n`, if `ok` holds at `hi` and from the first such `n` on. -/
partial def least (ok : Nat → CommandElabM Bool) (lo hi : Nat) : CommandElabM Nat := do
  if hi ≤ lo + 1 then return hi
  let mid := (lo + hi) / 2
  if ← ok mid then least ok lo mid else least ok mid hi

/-- `least`, beginning at a guess. 0: not even at `top`. -/
partial def leastNear (ok : Nat → CommandElabM Bool) (guess top : Nat) : CommandElabM Nat := do
  let rec up (n step : Nat) : CommandElabM Nat := do
    if n ≥ top then
      if ← ok top then return ← least ok (n - step) top else return 0
    if ← ok n then least ok (n - step) n else up (n + step) (2 * step)
  let rec down (n step : Nat) : CommandElabM Nat := do
    if n ≤ step then least ok 0 n
    else if ← ok (n - step) then down (n - step) (2 * step) else least ok (n - step) n
  if ← ok guess then down guess 1 else up (guess + 1) 1

def accepts (cmd ev : String) (opts : Options → Options) : CommandElabM Bool := do
  return (← command cmd (← parse (text cmd ev)) opts).1.statement.isSome

def needs (put : Out) (x : Asked) (near : Bool) : CommandElabM Unit := do
  let ev := evidence x.D
  let mut limits := []
  for (way, how) in [("today", M19Confirm.checked), ("selected", ruledCheck counted false), ("picked", pickedCheck), ("uncounted", ruledCheck uncounted true)] do
    let (before, after) ← spent how ev
    put "spent" way 0 s!"{before}\t{after}"
    let cmd := ((allWays.find? (·.1 == way)).map (·.2)).getD ""
    let n ← leastNear (fun n => accepts cmd ev (beats n)) (after / 1000 + 1) 2000000
    put "heartbeats" way 0 s!"{n}"
    limits := n :: limits
    if way == "today" || way == "picked" then
      let d ← least (fun n => accepts cmd ev (deep n)) 0 (← if ← accepts cmd ev id then pure 512 else pure 100000)
      put "depth" way 0 s!"{d}"
  unless near do return
  -- What each command says of right and wrong evidence just below, at and just above the limits.
  let last := x.D.lines.length - 1
  let some low := limits.min? | return
  let some high := limits.max? | return
  for n in ([low * 9 / 10, low - 1, low, high, high + 1, high * 11 / 10].eraseDups) do
    for (what, D) in [("right", x.D), ("line 0 wrong", raised 0 x.D), ("last line wrong", raised last x.D)] do
      turns put s!"{what}, {n}" (evidence D) 1 (beats n) allWays

/-! ## A public number that is counted -/

/-- Right evidence for `boxes` with the public number `p`. -/
def boxed (p : Nat) (wrong : Int) : String :=
  let c : Int := (p + 1999) / 2000
  s!"(.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], {c + wrong})⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], {2000 * c - 1999})⟩], .line 1⟩)"

/-! ## Running -/

def env (name : String) : IO String := do
  let some value ← IO.getEnv name | throw <| .userError s!"{name} isn't set"
  return value

elab "measured" : command => do
  let mode ← env "M165_MODE"
  let h ← IO.FS.Handle.mk (← env "M165_OUT") .write
  if mode == "counted" then
    let ans (p : Nat) := s!"(M98Client.boxes.replyAny (NegTable.Request.any (M98Client.boxes.input 5 {p})) M98Client.runBoxes)"
    let thm := `Cleap.Bridge.M98Client.boxes.t
    for (way, cmd) in allWays do
      let ok (p : Nat) : CommandElabM Bool := return !(← command cmd (← parse (text cmd (boxed p 0) (ans p))) id thm).1.statement.isSome
      let p ← least ok 1 1000000
      h.putStrLn s!"boxes\t2\tfirst number that isn't accepted\t{way}\t0\t{p}"
      for q in [p - 1, p, p + 1, 5 * p] do
        for (what, wrong) in [("right", 0), ("line 0 wrong", 1)] do
          let (said, us) ← command cmd (← parse (text cmd (boxed q wrong) (ans q))) id thm
          h.putStrLn s!"boxes\t2\t{what}, {q}\t{way}\t0\t{us}\t{verdict said}"
    return
  for line in ← IO.FS.lines (← env "M165_FILE") do
    let x ← ofExcept (Asked.read line)
    let put := out h x
    let s ← get
    -- The query isn't measured, so its declaration has no limits.
    withScope (fun s => { s with opts := deep 100000 (beats 0 s.opts) }) do declare x
    if mode == "times" then
      let runs := (← env "M165_RUNS").toNat!
      look put "look" (evidence x.D)
      turns put "right" (evidence x.D) runs
      turns put "line 0 wrong" (evidence (raised 0 x.D)) 1
      if x.D.lines.length > 1 then turns put "last line wrong" (evidence (raised (x.D.lines.length - 1) x.D)) 1
    else if mode == "wrong-first" then turns put "line 0 wrong" (evidence (raised 0 x.D)) (← env "M165_RUNS").toNat!
    else if mode == "wrong-last" then turns put "last line wrong" (evidence (raised (x.D.lines.length - 1) x.D)) (← env "M165_RUNS").toNat!
    else if mode == "check-first" then
      for run in [0:(← env "M165_RUNS").toNat!] do
        for (way, how) in turned [("today", M19Confirm.checked), ("picked", pickedCheck)] run do put "check, line 0 wrong" way run s!"{← checkTime how (evidence (raised 0 x.D))}"
    else if mode == "spent" then
      for (way, how) in [("today", M19Confirm.checked), ("picked", pickedCheck)] do
        try
          let (before, after) ← withScope (fun s => { s with opts := deep 100000 (beats 0 s.opts) }) do spent how (evidence x.D)
          put "spent" way 0 s!"{before}\t{after}"
        catch e => put "spent" way 0 s!"{(← e.toMessageData.toString).take 200}"
      turns put "right" (evidence x.D) 1
    else if mode == "forms" then
      declareForms x
      for (form, ev) in forms x.D do
        look put s!"look, {form}" ev
        turns put form ev 3
    else needs put x (mode == "near")
    set s
    h.flush

end M165Runs

measured
