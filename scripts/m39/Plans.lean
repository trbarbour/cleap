import Prove
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.M39When

/-!
# The plans of step M39 as commands, with the time of each stage

Private to this directory. `PROTOCOL.md` says what a plan is and what is simulated. Every theorem is one of step M33 (`scripts/m33/Prove.lean`).

* `m39_one SOURCE KEY PLAN`: one request by one plan.
* `m39_client REPEAT`: every checked-in request by each plan, one after another.
* `m39_time KEY COMMAND`: the time of a command.

A line has the key, the plan, the answer, the theorem, and microseconds for these stages: eligible, M30's rows, M30's search, the command's search in the interpreter, the command's reply,
the conversion of evidence, and the kernel. **What a command reads from a request it reads by reduction in `Meta`**: whether it is eligible, the rows, and today's reply. The command's
search in the interpreter is timed beside the plan and isn't a part of it.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable (Inp)
open Cleap.Bridge.NegTableGen (readPair readNat readInt readList readDepth)
open Cleap.Bridge.M33First
open Cleap.Bridge.M39When
open M33

namespace M39

inductive Plan where
  | none | today | after | first
  deriving DecidableEq, Repr

def Plan.name : Plan → String
  | .none => "none" | .today => "today" | .after => "after" | .first => "first"

def Plan.ofName (s : String) : Option Plan := [Plan.none, .today, .after, .first].find? (·.name == s)

/-- Microseconds of each stage. -/
structure Stages where
  eligible : Nat := 0
  rows : Nat := 0
  search : Nat := 0
  table : Nat := 0
  read : Nat := 0
  convert : Nat := 0
  kernel : Nat := 0

def Stages.text (s : Stages) : String := "\t".intercalate ([s.eligible, s.rows, s.search, s.table, s.read, s.convert, s.kernel].map toString)

/-- The argument is a function, so that nothing of it runs before the clock does. -/
@[noinline] def clocked {α : Type} (act : Unit → MetaM α) : MetaM (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let x ← act ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0) / 1000)

/-- What was shown so far: the answer and the theorem. -/
structure Done where
  answer : Option Bool
  thm : Name

def Done.text : Done → String
  | ⟨a, t⟩ => s!"{match a with | some true => "yes" | some false => "no" | none => "open"}\t{t.getString!}"

/-- The theorem, added and dropped again. -/
def confirm (key : String) (c : Expr) (thm : Name) (args : Unit → Array Expr) (s : Stages) : MetaM Stages := do
  let ((value, type), t) ← clocked fun _ => proof c thm (args ())
  let env ← getEnv
  let k ← add `answer type value
  noOtherAxiom key `answer
  setEnv env
  return { s with convert := t, kernel := k }

/-- The recursion depth of `#logic_neg_show`, `showDepth`. -/
def depth : Nat := 16384

/-- A term read as `#logic_neg_show` reads: by reduction, with that depth. -/
def reading {α : Type} (act : MetaM α) : MetaM α := withOptions (maxRecDepth.set · depth) <| withTransparency .all act

def readBool (e : Expr) : MetaM Bool := do
  let b ← whnf e
  if b.isConstOf ``true then return true
  if b.isConstOf ``false then return false
  throwError "not read: {b}"

/-- **The command's reply.** -/
def readToday (c : Expr) : MetaM (Option Bool) := reading do
  let x ← whnf (← mkAppM ``Reply.answer #[mkApp2 (mkConst ``Way.run) (toExpr Way.table) c])
  if x.isAppOfArity ``Option.none 1 then return none
  unless x.isAppOfArity ``Option.some 2 do throwError "not read: {x}"
  some <$> readBool x.appArg!

def isEligible (c : Case) : Bool := eligible true c.input c.body c.ask

/-- The number of unknowns and the rows that M30's finder gets for a request. -/
def rows (c : Case) : Nat × List LeastPoint.Con := match c.ask with
  | .any => LeastPoint.system (SumFibre.numIx (Inp.env c.input)) 0 c.body
  | .value v _ => LeastPoint.valueSystem (Inp.env c.input) c.body v

def readCon (e : Expr) : MetaM (Option LeastPoint.Con) := do
  let e ← whnf e
  unless e.isAppOfArity ``LeastPoint.Con.mk 3 do return none
  let #[g, cs, k] := e.getAppArgs | return none
  let (some g, some cs, some k) := (← readNat g, ← readList readInt readDepth cs, ← readInt k) | return none
  return some ⟨g, cs, k⟩

def readRows (c : Expr) : MetaM (Nat × List LeastPoint.Con) := reading do
  let some (n, gs) ← readPair (mkApp (mkConst ``rows) c) | throwError "not read"
  let (some n, some gs) := (← readNat n, ← readList readCon readDepth gs) | throwError "not read"
  return (n, gs)

/-- **The finder as a command would run it**: on numbers read from the request. What it finds is checked on the request itself. -/
def found (n : Nat) (gs : List LeastPoint.Con) : Option (Bool × Name × Expr) :=
  match (M30Bound.find limitsB n gs).1 with
  | .excluded D _ => some (false, ``byDerivation, toExpr D)
  | .point y .. => some (true, ``byPoint, toExpr y.reverse)
  | .stopped _ => none

/-- The finder, where the request is eligible, and the kernel's check of its evidence. -/
def finder (key : String) (stated : Expr) (s : Stages) : MetaM (Option Done × Stages) := do
  let (ok, t) ← clocked fun _ => reading (readBool (mkApp (mkConst ``isEligible) stated))
  let s := { s with eligible := t }
  unless ok do return (none, s)
  let ((n, gs), t) ← clocked fun _ => readRows stated
  let s := { s with rows := t }
  let (r, t) ← clocked fun _ => match found n gs with | none => return none | some r => return some r
  let s := { s with search := t }
  let some (b, thm, w) := r | return (none, s)
  let s ← confirm key stated thm (fun _ => #[w]) s
  return (some ⟨some b, thm⟩, s)

/-- Today's replay, after the reply was read. -/
def replay (c : Case) (stated : Expr) (a : Option Bool) (s : Stages) : MetaM (Done × Stages) := do
  let thm := match a with | some true => ``replayedYes | some false => ``replayedNo | none => ``replayedOpen
  let s ← confirm c.key stated thm (fun _ => #[toExpr Way.table]) s
  return (⟨a, thm⟩, s)

def runPlan (p : Plan) (c : Case) (stated : Expr) : MetaM (Done × Stages) := withOptions (maxRecDepth.set · depth) do
  Meta.resetCache -- what another plan has reduced isn't used again
  let read (s : Stages) : MetaM (Option Bool × Stages) := do
    let (a, t) ← clocked fun _ => readToday stated
    return (a, { s with read := t })
  let today (s : Stages) := do let (a, s) ← read s; replay c stated a s
  match p with
  | .none => return (⟨none, `none⟩, {})
  | .today =>
    let (d, s) ← today {}
    let (a, t) ← clocked fun _ => match (Way.table.run c).answer with | none => return none | some b => return some b
    unless a == d.answer do throwError "{c.key}: read otherwise"
    return (d, { s with table := t })
  | .after =>
    let (a, s) ← read {}
    if a.isSome then return ← replay c stated a s
    match ← finder c.key stated s with
    | (some d, s) => return (d, s)
    | (none, s) => replay c stated a s
  | .first =>
    match ← finder c.key stated {} with
    | (some d, s) => return (d, s)
    | (none, s) => today s

def line (key : String) (p : Plan) (r : Done × Stages) : String := s!"{key}\t{p.name}\t{r.1.text}\t{r.2.text}"

elab "m39_one " source:str key:str plan:str : command => liftTermElabM do
  let some p := Plan.ofName plan.getString | throwError "no such plan"
  let some (c, stated) := (← requests source.getString).find? (·.1.key == key.getString) | throwError "no such request"
  addDecl (.defnDecl { name := `request, levelParams := [], type := mkConst ``Case, value := stated, hints := .abbrev, safety := .safe })
  IO.println (line c.key p (← runPlan p c (mkConst `request)))

elab "m39_client " i:num : command => liftTermElabM do
  let i := i.getNat
  let plans := [Plan.today, .after, .first]
  for ((c, stated), k) in (← requests "client").zipIdx do
    let turned := plans.drop ((i + k) % 3) ++ plans.take ((i + k) % 3)
    for p in turned do IO.println s!"{i}\t{line c.key p (← runPlan p c stated)}"

elab "m39_time " key:str c:command : command => do
  let t0 ← IO.monoNanosNow
  elabCommand c
  let t1 ← IO.monoNanosNow
  IO.println s!"TIME\t{key.getString}\t{(t1 - t0) / 1000}"

end M39
