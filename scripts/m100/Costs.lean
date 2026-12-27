import Shown
import Compare
import Cleap.Bridge.M100Paths

/-!
# What each part of confirming a reply costs (step M100, private to this directory)

`m100_paths REPEAT KEY ANSWER` elaborates an answer once. Then each arm reads and confirms that same term, with `Meta`'s caches empty at its start, in an order that turns with the repeat:

* `whole`: read the whole record, and one equation (step M65's `exact`).
* `evidence`: read the record without the rule left out, search for evidence, check both (step M81's `shown`).
* `run`: the same with the evidence `run`, which isn't searched for. Where the kernel refuses it, the whole record follows.
* `skip`: as `evidence`, but no fractions are searched for where they can't matter (`M100Paths.idle`).
* `small`: as `run` where fractions can't matter or there are fewer than two guards, else as `evidence`.

`m100_kernel REPEAT KEY ANSWER` gives the kernel the propositions one by one, for one fixed record and one fixed evidence.

Each cost is in microseconds and in heartbeats (`IO.getNumHeartbeats`: what was allocated, also by the kernel). The heartbeats of a part don't depend on the machine's speed.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M81Shown (Evidence)

namespace M100

structure Cost where
  micros : Nat := 0
  beats : Nat := 0

instance : Add Cost := ⟨fun a b => ⟨a.micros + b.micros, a.beats + b.beats⟩⟩

def Cost.text (c : Cost) : String := s!"{c.micros}:{c.beats}"

/-- The argument is a function, so that nothing of it runs before the clock does. -/
@[noinline] def costed {α : Type} (act : Unit → MetaM α) : MetaM (α × Cost) := do
  let b0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let x ← act ()
  let t1 ← IO.monoNanosNow
  let b1 ← IO.getNumHeartbeats
  return (x, ⟨(t1 - t0) / 1000, b1 - b0⟩)

/-- With `Meta`'s caches as at the start of a command. -/
def fresh {α : Type} (act : MetaM α) : MetaM α := do
  let s ← getThe Meta.State
  modifyThe Meta.State fun s => { s with cache := {} }
  try act finally set s

/-- An elaborated answer. -/
structure Asked where
  answer : Expr
  type : Expr
  isValue : Bool
  ops : List String

def Asked.shown (a : Asked) : MetaM Expr := mkAppM (if a.isValue then ``valueReply else ``anyReply) #[a.answer]

/-- A term of data with what it stands for. -/
def decode (a : Asked) (lit : Expr) : MetaM M65.AnyRecord := do
  let bad {α : Type} : MetaM α := throwError "the record isn't of the form that is read: {lit}"
  if a.isValue then
    let some r := (M65.from? lit : Option ValueReply) | bad
    return .value r
  let ty ← withTransparency .all (M65.normal (← whnf a.type).getAppArgs[1]!)
  let some b := (M65.from? ty : Option Cleap.Source.Ty) | bad
  let some r := (M65.from? lit : Option (AnyReply b)) | bad
  return .any b r

def readAt (a : Asked) (term : Expr) : MetaM (Expr × M65.AnyRecord) := do
  let lit ← withTransparency .all (M65.normal term)
  return (lit, ← decode a lit)

def names (r : M65.AnyRecord) : Bool := match r with
  | .value r => r.leftOut.isSome
  | .any _ r => r.leftOut.isSome

/-- What the search for evidence found. -/
inductive Found where
  /-- The status is an answer: nothing is looked for. -/
  | idle
  | evidence (w : Evidence)
  /-- A rule left out would answer. -/
  | named

/-- Step M81's search. Its two parts: the look for a parity, and the fractions. -/
def seek (a : Asked) (r : M65.AnyRecord) : MetaM (Found × Cost × Cost) := do
  if !M81.looks r then return (.idle, {}, {})
  let (tbl, q, req) := M81.asked a.type
  let ρ ← mkAppM ``Inp.env #[← mkAppM (if a.isValue then ``Request.input else ``AnyRequest.input) #[req]]
  let body ← mkAppM ``NegQuery.body #[q]
  let (parity, c1) ← costed fun _ => return (← withTransparency .all (whnf (← mkAppM ``M81.parityLeft #[← mkAppM ``Table.names #[tbl], ρ, body]))).isConstOf ``true
  if parity then return (.named, c1, {})
  let ((w, named), c2) ← costed fun _ => M81.fractions ρ body
  return (if named then .named else .evidence w, c1, c2)

structure Costs where
  read : Cost := {}
  parity : Cost := {}
  fractions : Cost := {}
  statement : Cost := {}
  kernel : Cost := {}
  /-- Reading and confirming the whole record, where the evidence isn't there or not accepted. -/
  again : Cost := {}
  render : Cost := {}

def Costs.text (t : Costs) : String := " ".intercalate ([t.read, t.parity, t.fractions, t.statement, t.kernel, t.again, t.render].map Cost.text)

def render (a : Asked) (r : M65.AnyRecord) : MetaM (String × Cost) := costed fun _ => do
  let s := r.text a.ops
  if s.isEmpty then throwError "no message"
  return s

def confirmed (type value : Expr) : MetaM Bool := return (← M65.kernelAccepts type value) matches .ok _

/-- The way of one equation. -/
def whole (a : Asked) : MetaM (String × String × Costs) := do
  let shown ← a.shown
  let ((lit, r), c1) ← costed fun _ => readAt a shown
  let ((p, h), c2) ← costed fun _ => M65.confirmation .exact a.answer lit a.isValue
  let (ok, c3) ← costed fun _ => confirmed p h
  unless ok do throwError "the kernel refuses the whole record"
  let (s, c4) ← render a r
  return (s, if names r then "whole, names a rule" else "whole", { read := c1, statement := c2, kernel := c3, render := c4 })

/-- Whether `small` searches. An ordinary program. -/
def worth {Γ : Cleap.Source.Ctx} {c : Cleap.Source.Ty} (names : List ValRule.libXV.Root) (ρ : Cleap.Source.Env Γ) (e : Cleap.Source.Tm Γ c) : Bool :=
  !M100Paths.idle names ρ e && Nat.ble 2 (LeastPoint.system (SumFibre.numIx ρ) 0 e).2.length

/-- What a test of the table's names and the request says, by reduction. -/
def test (a : Asked) (f : Name) : MetaM Bool := do
  let (tbl, q, req) := M81.asked a.type
  let ρ ← mkAppM ``Inp.env #[← mkAppM (if a.isValue then ``Request.input else ``AnyRequest.input) #[req]]
  return (← withTransparency .all (whnf (← mkAppM f #[← mkAppM ``Table.names #[tbl], ρ, ← mkAppM ``NegQuery.body #[q]]))).isConstOf ``true

/-- How evidence is found: always by a search, never, or by a rule. -/
inductive Search where
  | always | never | skip | small
  deriving DecidableEq

/-- The search of an arm. The cost of a rule counts with the look for a parity. -/
def Search.seek (a : Asked) (r : M65.AnyRecord) (s : Search) : MetaM (Found × Cost × Cost) := do
  if !M81.looks r then return (.idle, {}, {})
  match s with
  | .always => M100.seek a r
  | .never => return (.evidence .run, {}, {})
  | .skip =>
    let ((parity, idle), c) ← costed fun _ => do
      let parity ← test a ``M81.parityLeft
      return (parity, ← if parity then pure false else test a ``M100Paths.idle)
    if parity then return (.named, c, {})
    if idle then return (.evidence (.fractions []), c, {})
    let (found, _, c2) ← M100.seek a r
    return (found, c, c2)
  | .small =>
    let (w, c) ← costed fun _ => test a ``worth
    if !w then return (.evidence .run, c, {})
    let (found, c1, c2) ← M100.seek a r
    return (found, c + c1, c2)

/-- The way of two parts. -/
def parts (a : Asked) (search : Search) : MetaM (String × String × Costs) := do
  let shown ← a.shown
  let ((lit, r), c1) ← costed fun _ => do readAt a (← M81.coreOf shown)
  let (found, c2, c3) ← search.seek a r
  let cs : Costs := { read := c1, parity := c2, fractions := c3 }
  let again (cs : Costs) (why : String) := do
    let ((s, _, _), c) ← costed fun _ => whole a
    return (s, why, { cs with again := c })
  let w ← match found with
    | .named => return ← again cs "foreseen"
    | .idle => pure (.fractions [])
    | .evidence w => pure w
  let ((p, h), c4) ← costed fun _ => M81.confirmation a.answer a.type lit a.isValue w
  let (ok, c5) ← costed fun _ => confirmed p h
  let cs := { cs with statement := c4, kernel := c5 }
  unless ok do return ← again cs "refused"
  let (s, c6) ← render a r
  return (s, if found matches .idle then "answer" else if w matches .run then "run" else "fractions", { cs with render := c6 })

/-- The size of the system that `leftOut?` looks at: its private numbers and its constraints, and whether the table has the two rules. -/
def size (a : Asked) : MetaM String := do
  let (tbl, q, req) := M81.asked a.type
  let ρ ← mkAppM ``Inp.env #[← mkAppM (if a.isValue then ``Request.input else ``AnyRequest.input) #[req]]
  let body ← mkAppM ``NegQuery.body #[q]
  let s ← mkAppM ``LeastPoint.system #[← mkAppM ``SumFibre.numIx #[ρ], mkNatLit 0, body]
  let ns ← mkAppM ``Table.names #[tbl]
  let num (e : Expr) : MetaM Nat := do
    let some n := (M65.from? (← withTransparency .all (M65.normal e)) : Option Nat) | throwError "no number: {e}"
    return n
  let bool (e : Expr) : MetaM Bool := return (← withTransparency .all (whnf e)).isConstOf ``true
  return s!"{← num (← mkAppM ``Prod.fst #[s])} {← num (← mkAppM ``List.length #[← mkAppM ``Prod.snd #[s]])} idle={← bool (← mkAppM ``M100Paths.idle #[ns, ρ, body])}"

def asked (e : Term) : TermElabM (Asked × Cost) := do
  let ((a, ty, isValue), t) ← M65.clocked fun _ => M65.answer e
  return ({ answer := a, type := ty, isValue, ops := ← NegTableGen.operandNames ty.getAppArgs }, { micros := t })

abbrev Arm : Type := String × (Asked → MetaM (String × String × Costs))

def arms : List Arm := [("whole", whole), ("evidence", (parts · .always)), ("run", (parts · .never)), ("skip", (parts · .skip)), ("small", (parts · .small))]

def turned {α : Type} (k : Nat) (xs : List α) : List α := let k := k % xs.length; xs.drop k ++ xs.take k

def paths (i : Nat) (key : String) (e : Term) : TermElabM Unit := M65.reading do
  let (a, made) ← asked e
  let dims ← fresh (size a)
  let mut texts : Array String := #[]
  for (name, arm) in turned i arms do
    let ((s, how, cs), all) ← fresh (costed fun _ => arm a)
    IO.println s!"PATH\t{i}\t{key}\t{name}\t{how}\t{all.text}\t{cs.text}\t{made.micros}\t{dims}\t{hash s}"
    texts := texts.push s
  unless texts.all (· == texts[0]!) do throwError "{key}: the arms show different messages:\n{"\n---\n".intercalate texts.toList}"

/-- **The kernel alone**: the equation without the rule left out, each evidence by itself, both together, and the equation with the whole reply, for the same record. -/
def kernel (i : Nat) (key : String) (e : Term) : TermElabM Unit := M65.reading do
  let (a, _) ← asked e
  let shown ← a.shown
  let (whole, r) ← readAt a shown
  if !M81.looks r || names r then return
  let core ← M81.coreOf shown
  let (found, _, _) ← fresh (seek a r)
  let .evidence w := found | throwError "{key}: no evidence"
  let yes := mkConst ``true
  let (tbl, q, req) := M81.asked a.type
  let fields := whole.getAppArgs
  let (status, detail) := (fields[fields.size - 3]!, fields[fields.size - 2]!)
  let rest (w : Evidence) := if a.isValue then mkAppM ``M81Shown.valueRest #[tbl, q, req, status, toExpr w] else mkAppM ``M81Shown.anyRest #[tbl, q, req, status, detail, toExpr w]
  let claims : List (String × Expr × Expr) := [
    ("core", ← mkEq core whole, ← mkEqRefl whole),
    ("rest, evidence", ← mkEq (← rest w) yes, ← mkEqRefl yes),
    ("rest, run", ← mkEq (← rest .run) yes, ← mkEqRefl yes),
    ("both, evidence", ← M81.confirmation a.answer a.type whole a.isValue w),
    ("both, run", ← M81.confirmation a.answer a.type whole a.isValue .run),
    ("whole", ← mkEq shown whole, ← mkEqRefl whole)]
  for (name, p, h) in turned i claims do
    let (ok, c) ← costed fun _ => confirmed p h
    unless ok do throwError "{key}: the kernel refuses {name}"
    IO.println s!"KERNEL\t{i}\t{key}\t{name}\t{if w matches .run then "run" else "fractions"}\t{c.text}"

syntax "m100_paths " num str term : command
syntax "m100_kernel " num str term : command
syntax "m100_system " num str str : command
elab_rules : command
  | `(m100_paths $i:num $key:str $e:term) => liftTermElabM (paths i.getNat key.getString e)
  | `(m100_kernel $i:num $key:str $e:term) => liftTermElabM (kernel i.getNat key.getString e)
  | `(m100_system $i:num $file:str $key:str) => do
    let some w := (← M33.readLines file.getString).find? (fun w => w.case.key == key.getString) | throwError "no such request"
    let e ← liftTermElabM (M65.systemAnswer w)
    liftTermElabM (paths i.getNat key.getString e)
    liftTermElabM (kernel i.getNat key.getString e)

end M100
