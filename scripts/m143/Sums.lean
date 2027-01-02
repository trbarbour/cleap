import Cleap.Bridge.M143Sums

/-!
# Step M143: the variant for sums as a command, its answers as data, and the clock

`measure.py` writes the files that use these commands. The way that evidence is written as JSON, the changes of evidence and the clock are those of step M138 (`scripts/m138/Again.lean`), which isn't in the base of this step.

- `#m143_find e`: `#logic_neg_find` with step M143's rows for sums, and nothing else changed.
- `m143_typed KEY e`: what the table, `#logic_neg_find` and the variant say of the request `e`, as data with the evidence.
- `m143_judge KEY [e, …]`: the evidence of each request put to each of them, and changed evidence, with the kernel's verdict. `measure.py` works out by itself what the verdict should be.
- `m143_time KEY c`: the command `c`, its microseconds, its heartbeats and its messages.
-/

namespace M143

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation Src Rule Line)
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.NegFind

elab "#m143_find " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do logInfo (← liftTermElabM do return (← M143Sums.reply (← NegShow.ask e))
    |>.text)

/-! ## Data as JSON -/

def src : Src → Json
  | .row i => toJson ("row", i)
  | .line i => toJson ("line", i)
  | .unknown j => toJson ("unknown", j)

def rule : Rule → Json
  | .sum ps => .arr #["sum", .arr (ps.map fun (m, s) => .arr #[toJson m, src s]).toArray]
  | .div d s => .arr #["div", toJson d, src s]

def derivation (D : Derivation) : Json :=
  .mkObj [("lines", .arr (D.lines.map fun l => .arr #[rule l.how, toJson l.says.1, toJson l.says.2]).toArray), ("last", src D.last)]

def row (g : Con) : Json := .arr #[toJson g.guard, toJson g.cs, toJson g.k]

def direct (d : Direct) : Json := match d with
  | .yes names us r => .mkObj [("answer", "yes"), ("names", toJson names), ("us", toJson us), ("result", toJson r)]
  | .no names gs m D => .mkObj [("answer", "no"), ("names", toJson names), ("rows", .arr (gs.map row).toArray), ("value", toJson m), ("derivation", derivation D)]

/-- `yes`, `no` or `open`, and the constructor of the table's status. -/
def recorded : NegShow.Record → String × String
  | .value r => match r.status with
    | .hasResult .. => ("yes", "hasResult")
    | .certified .. => ("no", "certified")
    | .excluded => ("no", "excluded")
    | .excludedUnknown _ => ("no", "excludedUnknown")
    | .noRule => ("open", "noRule")
    | .noCertificate _ => ("open", "noCertificate")
    | .unattainable => ("open", "unattainable")
    | .notTotal => ("open", "notTotal")
  | .any r => match r.status with
    | .absent _ => ("no", "absent")
    | .hasResult .. => ("yes", "hasResult")
    | .noRule => ("open", "noRule")
    | .noCertificate _ => ("open", "noCertificate")
    | .unattainable => ("open", "unattainable")
    | .notTotal => ("open", "notTotal")

/-! ## What is said of a request -/

/-- The table's record, as `#logic_neg_show` reads it. -/
def table (a : Asked) : MetaM NegShow.Record := do a.record (← tryCatchRuntimeEx a.settle? fun _ => return none)

/-- One of Lean's limits is an outcome, and any other error is thrown on. -/
def orLimit {α : Type} (x : MetaM α) : MetaM (Except String α) :=
  tryCatchRuntimeEx (.ok <$> x) fun e => do
    if e.isMaxHeartbeat then return .error "heartbeats"
    if e.isMaxRecDepth then return .error "depth"
    -- The kernel's own limits arrive as the text of `#logic_neg_show`.
    let text ← e.toMessageData.toString
    for w in ["deterministic) timeout", "deep recursion"] do if (text.splitOn w).length > 1 then return .error "kernel"
    throw e

def line (tag : String) (fields : List (String × Json)) : IO Unit := IO.println s!"{tag}\t{(Json.mkObj fields).compress}"

/-- With the options of the two commands. -/
def asCommand (x : TermElabM Unit) : CommandElabM Unit := Command.withScope (fun s => { s with opts := NegShow.options s.opts }) (liftTermElabM x)

/-- `x` with so many heartbeats of its own. -/
def fresh {α : Type} (part : Nat) (x : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := now }) (withShare part x)

/-- The rows of a requested sum with the number of unknowns, and the requested number. -/
def system (t : Target) (k : Known) : MetaM (Nat × List Con × Option Nat) := do
  let body ← mkAppM ``M143Flat.flat #[t.body]
  let some (n, gs) ← read? (Nat × List Con) (← mkAppM ``M143Sums.sumRows #[k.nums, body, k.value]) | throwError "the rows aren't read"
  let some m ← read? (Option Nat) k.value | throwError "the value isn't read"
  return (n, gs, m)

/-- A reply of `#logic_neg_find` or of the variant, with its text. -/
def replied (x : MetaM Reply) : MetaM Json := do
  match ← orLimit (fresh 1 x) with
  | .ok (.direct d) => return .mkObj [("direct", direct d), ("text", toJson d.text)]
  | .ok (.choice c) | .ok (.cases _ c) => return .mkObj [("why", "choice"), ("text", toJson c.text)]
  | .ok r@(.table w _ t) => return .mkObj [("why", reprStr w), ("table", toJson (recorded t)), ("text", toJson r.text)]
  | .error w => return .mkObj [("why", "table"), ("table", toJson ("limit", w)), ("text", "")]

elab "m143_typed " key:str e:term : command => asCommand do
  let a ← NegShow.ask e
  let slow ← match ← orLimit (fresh 1 (table a)) with
    | .ok r => pure (toJson (recorded r))
    | .error w => pure (toJson ("limit", w))
  line "TYPED" [("key", key.getString), ("show", slow), ("find", ← replied (reply a)), ("sums", ← replied (M143Sums.reply a))]

/-! ## Evidence put to other requests -/

structure Subject where
  target : Target
  known : Known
  unknowns : Nat
  rows : List Con
  value : Option Nat
  found : Direct

/-- The verdict on `d` as an answer to `s`, and the result of the plain sum of `s` at the numbers of `d`. -/
def verdict (s : Subject) (d : Direct) : MetaM (String × Option Nat) := do
  let v ← match ← confirms? (← M143Sums.claim s.target s.known d) with
    | none => pure "accepted"
    | some .refused => pure "refused"
    | some w => pure (reprStr w)
  let r ← match d with
    | .yes _ us _ => pure ((← read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, s.known.nums, ← mkAppM ``M143Flat.flat #[s.target.body]])).getD none)
    | .no .. => pure none
  return (v, r)

/-- **Changes of the evidence.** Not each of them is wrong: whether it is, `measure.py` works out. -/
def changed : Direct → List (String × Direct)
  | .yes names us r => [("another result", .yes names us (r + 1)), ("numbers + 1", .yes names (us.map (· + 1)) r), ("the first number + 1", .yes names (us.modifyHead (· + 1)) r),
      ("turned round", .yes names us.reverse r), ("one number left out", .yes names us.tail r), ("all zero", .yes names (us.map fun _ => 0) r)]
  | .no names gs m D =>
    let lines (f : Line → Line) : Derivation := { D with lines := D.lines.map f }
    let more : Rule → Rule | .sum ((c, s) :: ps) => .sum ((c + 1, s) :: ps) | .sum [] => .sum [] | .div d s => .div (d + 1) s
    let less : Rule → Rule | .sum ((c, s) :: ps) => .sum ((-c, s) :: ps) | r => r
    [("no last line", .no names gs m { D with lines := D.lines.dropLast }), ("another multiplier", .no names gs m (lines fun l => { l with how := more l.how })),
      ("a negative multiplier", .no names gs m (lines fun l => { l with how := less l.how })), ("a line says more", .no names gs m (lines fun l => { l with says := (l.says.1, l.says.2 + 1) })),
      ("another row", .no names (gs.modifyHead fun g => { g with k := g.k - 1 }) m D), ("rows turned round", .no names gs.reverse m D),
      ("another value", .no names gs (some (m.elim 0 (· + 1))) D), ("a name left out", .no names.tail gs m D), ("it ends at a row", .no names gs m { D with last := .row 0 })]

elab "m143_judge " key:str "[" es:term,* "]" : command => asCommand do
  let mut subjects : Array Subject := #[]
  for e in es.getElems do
    let a ← NegShow.ask e
    let target ← Target.of a
    let known ← target.known
    let (unknowns, rows, value) ← system target known
    let .ok found ← fresh 1 (M143Sums.sum a (.outside .value)) | throwError "no answer: {e}"
    subjects := subjects.push { target, known, unknowns, rows, value, found }
  for s in subjects, i in [0:subjects.size] do
    line "SUBJECT" [("key", key.getString), ("i", toJson i), ("unknowns", toJson s.unknowns), ("rows", .arr (s.rows.map row).toArray), ("value", toJson s.value)]
    let own := ("as found", s.found) :: changed s.found
    let others := subjects.toList.zipIdx.filterMap fun (o, j) => if i = j then none else some (s!"from {j}", o.found)
    for (what, d) in own ++ others do
      let (v, r) ← fresh 1 (verdict s d)
      line "JUDGED" [("key", key.getString), ("i", toJson i), ("what", what), ("evidence", direct d), ("result there", toJson r), ("verdict", v)]

/-! ## The clock -/

elab "m143_time " key:str c:command : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  elabCommand c
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  modify fun s => { s with messages := before }
  line "TIME" [("key", key.getString), ("us", toJson ((t1 - t0) / 1000)), ("beats", toJson ((h1 - h0) / 1000)), ("said", .arr texts.toArray)]

end M143
