import Cleap.Bridge.NegFind

/-!
# Step LU2's experiment again, with typed outcomes (step M138)

`measure.py` writes the files that use these commands. Each writes one line of JSON.

- `m138_typed KEY e`: what the request `e` is, what the table and the fast search say of it as data, and the evidence.
- `m138_judge KEY [e, …]`: the evidence of each request put to each of them, and changed evidence, with the kernel's verdict. `measure.py` works out by itself what the verdict should be.
- `m138_time KEY c`: the command `c`, its microseconds, its heartbeats and its messages.
- `#logic_neg_capped e`: step LU2's order `capped`, put together from the library's parts.
-/

namespace M138

open Lean Meta Elab Command
open Cleap.Source (Ty Env)
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation Src Rule Line)
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.NegFind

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

/-! ## What a request is -/

/-- A value as text. Where the user wrote a number, it is taken as it stands, since a large one can't be counted. -/
def value (ty v : Expr) : MetaM String := do
  if let some w ← whnfUntil v ``Cleap.Source.Val.ofNat then
    if let some n ← read? Nat w.appArg! then return toString n
  let some ty ← read? Ty ty | throwError "a type that isn't read: {ty}"
  let some v := NegShow.valFrom? ty (← withTransparency .all (NegShow.normal NegTableGen.readDepth v)) | throwError "a value that isn't read"
  return NegTable.valText v

/-- The inputs as text, the innermost first. -/
def inputs : Nat → Expr → MetaM (List String)
  | 0, _ => throwError "too many inputs"
  | fuel + 1, ρ => do
    let ρ ← withTransparency .all (whnf ρ)
    if ρ.isAppOf ``Env.nil then return []
    let #[_, a, v, rest] := ρ.getAppArgs | throwError "an input that isn't read: {ρ}"
    return (← value a v) :: (← inputs fuel rest)

/-- **The request**: its query, its inputs, the requested value, and what step M33's key leaves out, namely an answer that it brings and the wish for every rule. -/
def identity (a : Asked) (t : Target) : MetaM (List (String × Json)) := do
  let some supplied ← read? Bool t.supplied | throwError "`supplied` isn't read"
  let some listing ← read? Bool t.listing | throwError "`listAll` isn't read"
  let asked ← match t.ask.getAppFn.constName?, t.ask.getAppArgs with
    | some ``M33First.Ask.value, #[ty, v, _] => some <$> value ty v
    | _, _ => pure none
  return [("query", toString (a.query.getAppFn.constName?.getD .anonymous).eraseMacroScopes), ("inputs", toJson (← inputs 1000 (← a.env)).reverse), ("value", toJson asked),
    ("supplied", toJson supplied), ("listing", toJson listing)]

/-- The rows of a request that the search is for, with the number of unknowns, and the requested number. -/
def system? (t : Target) (k : Known) : MetaM (Option (Nat × List Con × Option Nat)) := do
  let total ← if k.written then pure (mkConst ``true) else mkDecide (← mkAppM ``NegTable.Inp.Total #[t.input])
  let some none ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, total, k.nums, t.body, t.ask, k.value]) | return none
  let some (n, gs) ← read? (Nat × List Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | return none
  let some m ← read? (Option Nat) k.value | return none
  return some (n, gs, m)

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

def outcome (a : Asked) : MetaM (List (String × Json)) := do
  let slow ← match ← orLimit (fresh 1 (table a)) with
    | .ok r => pure (toJson (recorded r))
    | .error w => pure (toJson ("limit", w))
  let quick ← match ← orLimit (fresh 1 (reply a)) with
    | .ok (.direct d) => pure (.mkObj [("direct", direct d), ("text", toJson d.text)])
    | .ok (.table w _ r) => pure (.mkObj [("why", reprStr w), ("table", toJson (recorded r))])
    | .error w => pure (.mkObj [("why", "table"), ("table", toJson ("limit", w))])
  return [("show", slow), ("find", quick)]

/-- What `m138_typed` writes of a request. -/
def reading (a : Asked) : TermElabM (List (String × Json)) := do
  let t ← Target.of a
  let rows ← match ← system? t (← t.known) with
    | some (n, gs, m) => pure (Json.mkObj [("unknowns", toJson n), ("rows", .arr (gs.map row).toArray), ("value", toJson m)])
    | none => pure .null
  return (← identity a t) ++ [("system", rows)] ++ (← outcome a)

elab "m138_typed " key:str e:term : command => do
  let out (fields : List (String × Json)) : IO Unit := line "TYPED" (("key", key.getString) :: fields)
  asCommand do
    let a ← try NegShow.ask e catch x =>
      if x.isRuntime then throw x
      out [("left out", ← x.toMessageData.toString)]
      return
    -- A request that this file can't read is written down as such.
    tryCatchRuntimeEx (do out (← reading a)) fun x => do if x.isInterrupt then throw x else out [("not read", ← x.toMessageData.toString)]

/-! ## Evidence put to other requests -/

structure Subject where
  target : Target
  known : Known
  unknowns : Nat
  rows : List Con
  value : Option Nat
  found : Direct

def names : Direct → List String | .yes names .. | .no names .. => names

/-- The same answer to a query that brings no names, as for step LU2's corrected message. -/
def rename (names : List String) : Direct → Direct
  | .yes _ us r => .yes names us r
  | .no _ gs m D => .no names gs m D

/-- The verdict on `d` as an answer to `s`, and the result of the term of `s` at the numbers of `d`. -/
def verdict (s : Subject) (d : Direct) : MetaM (String × Option Nat) := do
  let v ← match ← confirms? (← d.claim s.target s.known) with
    | none => pure "accepted"
    | some .refused => pure "refused"
    | some w => pure (reprStr w)
  let r ← match d with
    | .yes _ us _ => pure ((← read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, s.known.nums, s.target.body])).getD none)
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

elab "m138_judge " key:str "[" es:term,* "]" : command => asCommand do
  let mut subjects : Array Subject := #[]
  for e in es.getElems do
    let a ← NegShow.ask e
    let target ← Target.of a
    let known ← target.known
    let some (unknowns, rows, value) ← system? target known | throwError "not for the search: {e}"
    let .ok found ← NegFind.direct a | throwError "no answer: {e}"
    subjects := subjects.push { target, known, unknowns, rows, value, found }
  for s in subjects, i in [0:subjects.size] do
    let numbered := privateNames s.unknowns []
    line "SUBJECT" [("key", key.getString), ("i", toJson i), ("unknowns", toJson s.unknowns), ("rows", .arr (s.rows.map row).toArray), ("value", toJson s.value),
      ("names", toJson (names s.found)), ("text", s.found.text), ("numbered", toJson numbered), ("plain", (rename numbered s.found).text)]
    let own := ("as found", s.found) :: changed s.found
    let others := subjects.toList.zipIdx.filterMap fun (o, j) => if i = j then none else some (s!"from {j}", o.found)
    for (what, d) in own ++ others do
      let (v, r) ← fresh 1 (verdict s d)
      line "JUDGED" [("key", key.getString), ("i", toJson i), ("what", what), ("evidence", direct d), ("result there", toJson r), ("verdict", v)]

/-! ## The order `capped`, and the clock -/

/-- **Step LU2's order `capped`**: where the search is for the request, the table has a quarter of the limit first, then comes the search with a quarter of its own, then the table with all. -/
def capped (a : Asked) : MetaM String := do
  let full : MetaM String := do a.text (← tryCatchRuntimeEx a.settle? fun _ => return none)
  let t ← Target.of a
  if (← system? t (← t.known)).isNone then return ← fresh 1 full
  if let .ok r ← orLimit (fresh 4 (table a)) then
    if (recorded r).1 != "open" then return r.text (← NegTableGen.operandNames a.type.getAppArgs)
  match ← limited (fresh 4 (NegFind.direct a)) with
  | .ok d => return d.text
  | .error _ => fresh 1 full

elab "#logic_neg_capped " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do logInfo (← liftTermElabM do capped (← NegShow.ask e))

elab "m138_time " key:str c:command : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  elabCommand c
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  modify fun s => { s with messages := before }
  line "TIME" [("key", key.getString), ("us", toJson ((t1 - t0) / 1000)), ("beats", toJson ((h1 - h0) / 1000)), ("said", .arr texts.toArray)]

end M138
