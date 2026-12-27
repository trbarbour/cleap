import Cleap.Bridge.NegTableGen
import Cleap.Bridge.M39When
import Cleap.Bridge.M108Support
import Cleap.Bridge.M113Look
import Order

/-!
# `#logic_neg_show` with step M30's finder beside its search (step LU2, an experiment)

`PROTOCOL.md` says what is compared. **Only a file that imports this module gets the second elaborator.** The live command is called as it is.

The finder runs as a program, on rows that are read from the request by reduction. Nothing it says is trusted: the kernel checks its evidence on the request's own term
(`Checked`), and an answer without that check isn't shown.
-/

open Lean Meta Elab Command
open Cleap.Source (Ctx Ty Tm Val Total)
open Cleap.Bridge
open Cleap.Bridge.NegTable (Inp)
open Cleap.Bridge.NegShow (Asked FromExpr from? fieldsOf normal)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M33First (Ask Yes Against reaches)

namespace LU2

/-! ## The request -/

/-- The rows of a request, and the number of its private unknowns. -/
def rows {Γ : Ctx} {a : Ty} (input : Inp Γ) (e : Tm Γ a) : Ask a → Nat × List Con
  | .any => LeastPoint.system (SumFibre.numIx (Inp.env input)) 0 e
  | .value v _ => LeastPoint.valueSystem (Inp.env input) e v

/-- The value at the private numbers. -/
def valueAt {Γ : Ctx} {a : Ty} (input : Inp Γ) (e : Tm Γ a) (us : List Nat) : Option (Val a) := AnyWitness.valueAt? us (Inp.env input) e

instance : FromExpr Con := ⟨fun k e => do
  let fs ← fieldsOf e ``Con.mk 0 3
  return ⟨← from? k fs[0]!, ← from? k fs[1]!, ← from? k fs[2]!⟩⟩

/-- The parts of a request that the finder and the kernel's check are about. -/
structure Target where
  input : Expr
  body : Expr
  ask : Expr
  /-- One answer is asked for, and none is supplied. -/
  alone : Expr

def Target.of (a : Asked) : MetaM Target := do
  let field (f : Name) : MetaM Expr := mkAppM f #[a.request]
  let body ← a.body
  let ty := (← whnf (← inferType body)).appArg!
  if a.isValue then
    let ask ← mkAppOptM ``Ask.value #[some ty, ← field ``NegTable.Request.v, ← field ``NegTable.Request.obs]
    let alone ← mkAppM ``and #[← mkAppM ``not #[← field ``NegTable.Request.listAll], ← mkAppM ``Option.isNone #[← field ``NegTable.Request.direct]]
    return { input := ← field ``NegTable.Request.input, body, ask, alone }
  return { input := ← field ``NegTable.AnyRequest.input, body, ask := ← mkAppOptM ``Ask.any #[some ty],
           alone := ← mkAppM ``Option.isNone #[← field ``NegTable.AnyRequest.witness] }

def reduced (e : Expr) : MetaM Expr := withTransparency .all (normal NegTableGen.readDepth e)

/-- A closed term of data, read by reduction. -/
def read (α : Type) [FromExpr α] (e : Expr) : MetaM α := do
  let some x := from? NegTableGen.readDepth (← reduced e) | throwError "not read: {e}"
  return x

/-! ## The finder -/

/-- What the finder found, before any check. The point has the innermost unknown first. -/
inductive Found where
  | no (D : Derivation)
  | yes (y : List Nat)
  | stopped

def limits : M92Joint.Limits := { caps := { table := 1024 } }

def found (n : Nat) (gs : List Con) : Found := match (M113Look.run n gs limits).found with
  | .sums (.told (.whole (.replied (.excluded D _)))) => .no (M108Support.trim D)
  | .sums (.told (.whole (.replied (.point y ..)))) => .yes y
  | _ => .stopped

/-! ## The check -/

deriving instance ToExpr for M23Round.Src
deriving instance ToExpr for M23Round.Rule
deriving instance ToExpr for M23Round.Line
deriving instance ToExpr for M23Round.Derivation

/-- An answer that the kernel accepted. The constructor is private, so `check?` is the only way to one. -/
structure Checked where
  private mk ::
  found : Found

/-- **The only premise is computed by the kernel**, on the request's own input and term. -/
def Found.claim? (t : Target) (f : Found) : MetaM (Option NegShow.Claim) := do
  let env ← mkAppM ``Inp.env #[t.input]
  let (thm, evidence, test) ← match f with
    | .no D =>
      let w := toExpr D
      let w := mkApp (mkConst ``Against.derivation) w
      pure (``Against.no, w, ← mkAppM ``Against.ok #[env, t.body, t.ask, w])
    | .yes y =>
      let us := toExpr y.reverse
      pure (``M33First.reaches_yes, us, ← mkAppM ``reaches #[env, t.body, us, t.ask])
    | .stopped => return none
  let premise ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← mkEq test (mkConst ``true))
  let proof ← mkAppOptM thm #[none, none, some env, some t.body, some t.ask, some evidence, some premise]
  let yes ← mkAppM ``Yes #[env, t.body, t.ask]
  return some { statement := if f matches .no _ then mkNot yes else yes, proof }

def Found.check? (t : Target) (f : Found) : MetaM (Option Checked) := do
  let some c ← f.claim? t | return none
  match ← NegShow.confirms c with
  | .ok _ => return some ⟨f⟩
  | .error _ => return none

/-! ## The message -/

/-- **A name for each of the `n` private unknowns**, innermost first. A query that wasn't generated brings no names, and its unknowns are then numbered from the outermost one. So no
term of a row is left out for want of a name. -/
def privateNames (n : Nat) (ops : List String) : List String := (List.range n).map fun j => ops[j]?.getD s!"unknown {n - j}"

theorem privateNames_length {n : Nat} {ops : List String} : (privateNames n ops).length = n := by simp [privateNames]

/-- `2·x + y + 3`, or `0`. -/
def sideText (names : List String) (cs : List Nat) (k : Nat) : String :=
  let terms := (cs.zip names).filterMap fun (c, x) => if c = 0 then none else if c = 1 then some x else some s!"{c}·{x}"
  let parts := if k = 0 && !terms.isEmpty then terms else terms ++ [toString k]
  " + ".intercalate parts

/-- A row `c · x + k ≤ 0`, with no minus sign and the outermost unknown first. -/
def rowText (names : List String) (g : Con) : String :=
  let side (c : Int → Nat) : String := sideText names.reverse (g.cs.map c).reverse (c g.k)
  s!"{side Int.toNat} ≤ {side fun c => (-c).toNat}"

/-- The numbers of the rows that a derivation names, each once, in their order. -/
def named (D : Derivation) (count : Nat) : List Nat := (List.range count).filter fun i => (M88Plan.named D).contains i

def noText (names : List String) (gs : List Con) (D : Derivation) (subject : String) : String :=
  let row (i : Nat) : Option String := gs[i]?.map fun g =>
    s!"  {if g.guard = 0 then "the value's equation" else s!"guard {g.guard}"}: {rowText names g}"
  s!"certified: {subject}, since these can't hold together (found by a search over whole numbers; checked on the query at the input):\n{"\n".intercalate ((named D gs.length).filterMap row)}"

def yesText (names : List String) (us : List Nat) (value : String) : String :=
  s!"{value}{NegTable.unknownsText names us} (found by a search over whole numbers; checked: a total value derived at the input)"

/-- The text of the value at private numbers, outermost first. -/
def valueText (t : Target) (us : List Nat) : MetaM String := do
  let v ← mkAppM ``valueAt #[t.input, t.body, toExpr us]
  let v ← reduced v
  unless v.isAppOfArity ``Option.some 2 do throwError "no value"
  let ty ← read Ty (← whnf (← whnf (← inferType v)).appArg!).appArg!
  let some v := NegShow.valFrom? ty v.appArg! | throwError "a value that isn't read"
  return NegTable.valText v

/-! ## The orders -/

/-- Microseconds. -/
structure Stages where
  eligible : Nat := 0
  rows : Nat := 0
  search : Nat := 0
  kernel : Nat := 0

@[noinline] def clocked {α : Type} (act : Unit → MetaM α) : MetaM (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let x ← act ()
  return (x, ((← IO.monoNanosNow) - t0) / 1000)

def eligible? (t : Target) : MetaM Bool := do
  let e ← withTransparency .all (whnf (← mkAppM ``M39When.eligible #[t.alone, t.input, t.body, t.ask]))
  return e.isConstOf ``true

/-- The finder's answer to an eligible request, as a text. Whatever fails here leaves no answer. -/
def finder (a : Asked) (t : Target) : MetaM (Option String × Stages) := do
  let ((n, gs), r) ← clocked fun _ => do read (Nat × List Con) (← mkAppM ``rows #[t.input, t.body, t.ask])
  let (f, s) ← clocked fun _ => match found n gs with | .stopped => return .stopped | f => return f
  let (c, k) ← clocked fun _ => f.check? t
  let stages := { rows := r, search := s, kernel := k }
  let some c := c | return (none, stages)
  let ops := privateNames n (← NegTableGen.operandNames a.type.getAppArgs)
  match c.found with
  | .stopped => return (none, stages)
  | .no D => return (some (noText ops gs D (if a.isValue then "this value is excluded" else "no result at this input")), stages)
  | .yes y => return (some (yesText ops.reverse y.reverse s!"has a result: {← valueText t y.reverse}"), stages)

def quiet {α : Type} (act : MetaM (Option α)) : MetaM (Option α) := tryCatchRuntimeEx act fun _ => return none

/-- `act` with so many heartbeats of its own, for its reductions and for the kernel. -/
def within {α : Type} (beats : Nat) (act : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withOptions (maxHeartbeats.set · beats) <| withTheReader Core.Context (fun c => { c with maxHeartbeats := beats * 1000, initHeartbeats := now }) act

/-- Whether a text of the live command says "yes" or "no". Its record isn't returned, so this reads the status's first word (`Status.render`). -/
def answers (text : String) : Bool := !(text.startsWith "unanswered" || text.startsWith "unattainable")

/-- The live command, on an answer that is elaborated already: `NegShow.answerText` after its first step. -/
def live (a : Asked) : MetaM String := do a.text (← tryCatchRuntimeEx a.settle? fun _ => return none)

def ordered (order : String) (a : Asked) : MetaM (String × String × Stages) := do
  if order == "today" then return (← live a, "today", {})
  unless order == "first" || order == "capped" do throwError "no such order: {order}"
  let t0 ← IO.monoNanosNow
  let target ← quiet do
    let t ← Target.of a
    return if ← eligible? t then some t else none
  let e := ((← IO.monoNanosNow) - t0) / 1000
  let some t := target | return (← live a, "today", { eligible := e })
  if order == "capped" then
    if let some text ← quiet (some <$> within (maxHeartbeats.get (← getOptions) / 4) (live a)) then
      if answers text then return (text, "today", { eligible := e })
  let (text, s) := (← quiet (some <$> finder a t)).getD (none, {})
  let s := { s with eligible := e }
  match text with
  | some text => return (text, "finder", s)
  | none => return (← live a, "today", s)

@[command_elab Cleap.Bridge.NegTableGen.logicNegShow] def elabOrdered : CommandElab := fun stx => do
  let order := lu2.order.get (← getOptions)
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    let (text, who, s) ← liftTermElabM do ordered order (← NegShow.ask ⟨stx[1]⟩)
    logInfo text
    if lu2.stages.get (← getOptions) then IO.println s!"STAGES\t{who}\t{s.eligible}\t{s.rows}\t{s.search}\t{s.kernel}"

/-- `lu2_time KEY ORDER COMMAND`: the command by this order, as one line with its microseconds and its messages. -/
elab "lu2_time " key:str order:str c:command : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let t0 ← IO.monoNanosNow
  Command.withScope (fun s => { s with opts := lu2.stages.set (lu2.order.set s.opts order.getString) true }) <| elabCommand c
  let t1 ← IO.monoNanosNow
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  modify fun s => { s with messages := before }
  IO.println s!"TIME\t{(Json.mkObj [("key", key.getString), ("order", order.getString), ("us", toJson ((t1 - t0) / 1000)), ("said", Json.arr texts.toArray)]).compress}"

/-- `lu2_controls e`: evidence that says something else must be refused by `check?`, where the finder's own is accepted. -/
elab "lu2_controls " e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) <| liftTermElabM do
  let a ← NegShow.ask e
  let t ← Target.of a
  let (n, gs) ← read (Nat × List Con) (← mkAppM ``rows #[t.input, t.body, t.ask])
  let f := found n gs
  let bad : List Found := match f with
    | .no D => [.no { D with lines := D.lines.dropLast }, .yes (List.replicate n 0)]
    | .yes y => [.yes (y.map (· + 1000)), .yes (y.drop 1), .no ⟨[], .row 0⟩]
    | .stopped => []
  unless (← f.check? t).isSome do throwError "the finder's evidence was refused"
  for b in bad do if (← b.check? t).isSome then throwError "wrong evidence was accepted"
  logInfo m!"accepted, and {bad.length} others refused"

end LU2
