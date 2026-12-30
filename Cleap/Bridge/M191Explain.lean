import Cleap.Bridge.M178Find
import Cleap.Bridge.M184Explain
import Cleap.Bridge.M191Parts

/-!
# Cleap.Bridge.M191Explain: how much a table's evidence excludes for a query with a choice, in words (steps M191 and M191A)

doc/TASK-LEAN-AFTER-1440.md M191; doc/reports/REPORT-M191.md, doc/reports/REPORT-M191A.md. `#logic_neg_show (explaining)` says this where the table's evidence has a part for each alternative, and step M184's explanation elsewhere. The evidence for each alternative is taken out of the table's answer and made into a tree (`M191Parts.adaptPart`). Lean's kernel computes `explainParts` or `explainNone` **on the query itself**, so also the list of alternatives. Then it is said
what the query excludes, and what each alternative does. Nothing is searched for, and if one alternative's evidence can't be read, nothing is said of the query.

**Guards have the numbers of their own alternative**, as in the table's reply above, and beside them their places in the query where these are others.
-/

open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M191Explain

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M168Split (Joint)
open Cleap.Bridge.M177Tree
open Cleap.Bridge.M177Convert
open Cleap.Bridge.M184Explain (nameOf assumedText caseScope scopeText guardText shownCases reasonText)
open Cleap.Bridge.M191Parts
open Cleap.Bridge.NegShow (Asked FromExpr)
open Cleap.Bridge.ValRule (LineCert ValCert libXV)

deriving instance ToExpr for Refused
deriving instance ToExpr for Part
deriving instance ToExpr for Miss

instance : FromExpr Part := ⟨fun k e => match NegShow.fieldsOf e ``Part.value 0 1, NegShow.fieldsOf e ``Part.nothing 0 1 with
  | some fs, _ => (NegShow.from? k fs[0]!).map .value
  | _, some fs => (NegShow.from? k fs[0]!).map .nothing
  | _, _ => none⟩
instance : FromExpr Miss := ⟨fun k e => match NegShow.fieldsOf e ``Miss.refused 0 2 with
  | some fs => do return .refused (← NegShow.from? k fs[0]!) (← NegShow.from? k fs[1]!)
  | none => if e.isConstOf ``Miss.count then some .count else none⟩

/-- Why nothing is said. -/
inductive Unsaid where
  /-- The answer has no evidence for alternatives. -/
  | other
  /-- The evidence of these alternatives, counted from 0, isn't converted. -/
  | unread (ws : List (Nat × String × Why))
  | miss (m : Miss)
  | kernel
  /-- This isn't data that can be read. -/
  | data (what : String)

/-- What is known of one alternative, for the reader. -/
structure Said where
  form : String
  names : List String
  rows : List Con
  /-- The places in the query of its guards, from 0. -/
  places : List Nat
  part : Part

/-- **An explanation that the kernel checked.** -/
structure Explained where
  /-- The requested value. Without one every part is `nothing`. -/
  requested : Option Nat
  scope : Joint
  ways : List Said

/-- The evidence for each alternative. -/
def certsOf : libXV.Cert → Option (List LineCert)
  | .inr (.alternatives cs) => some cs
  | _ => none

/-- **From the table's answer to a checked explanation.** -/
def explained (a : Asked) (change : List LineCert → List LineCert := id) : MetaM (Except Unsaid Explained) := ExceptT.run do
  let read (α : Type) [FromExpr α] (e : MetaM Expr) (what : String) : ExceptT Unsaid MetaM α := do
    let some x ← NegFind.read? α (← e) | throwThe Unsaid (.data what)
    return x
  let status ← mkAppM ``M65Reply.Reply.status #[← a.shown]
  let cert? ← if a.isValue then do
      let .certified c _ ← read (Status libXV.Cert libXV.Root) (pure status) "the answer" | pure none
      pure (certsOf c)
    else do
      let some ty ← NegFind.read? Cleap.Source.Ty (← whnf a.type).getAppArgs[1]! | throwThe Unsaid (.data "the answer")
      let .absent c ← read (AnyStatus libXV.Cert libXV.Root (Cleap.Source.Val ty)) (pure status) "the answer" | pure none
      pure (certsOf c)
  let some certs := cert? | throwThe Unsaid .other
  let certs := change certs
  let (env, body) := (← a.env, ← a.body)
  let v? ← if a.isValue then some <$> mkAppM ``Request.v #[a.request] else pure none
  let vOpt ← match v? with
    | some v => mkAppM ``Option.some #[v]
    | none => do
      let ty := (← whnf a.type).getAppArgs[1]!
      mkAppOptM ``Option.none #[← mkAppM ``Cleap.Source.Val #[ty]]
  let rows ← read (List (Nat × List Con × List Con)) (mkAppM ``rowsOf #[env, body, vOpt]) "the list of alternatives"
  let places ← read (List (List Nat)) (mkAppM ``placesOf #[mkRawNatLit 0, body]) "the places of the guards"
  let names ← M178Find.names (rows.map (some ·.1)) a.type.getAppArgs
  let parts := (rows.zip certs).map fun ((n, gs, vs), c) => (formOf (.inr c.cert), adaptPart n gs vs c)
  let unread := parts.zipIdx.filterMap fun ((form, r), i) => match r with | .error w => some (i, form, w) | .ok _ => none
  unless unread.isEmpty do throwThe Unsaid (.unread unread)
  -- One tree for each piece of evidence, also where there are too many or too few. The check counts them.
  let trees := parts.filterMap (·.2.toOption) ++ (certs.drop rows.length).map fun _ => (false, .leaf ⟨[], []⟩)
  let checked (said lit : Expr) (thm : Name) (requested : Option Nat) (xs : List Part) : ExceptT Unsaid MetaM Explained := do
    let proof ← mkAppM thm #[← mkExpectedTypeHint (← mkEqRefl said) (← mkEq said lit)]
    if (← NegFind.confirms? { statement := ← inferType proof, proof }).isSome then throwThe Unsaid .kernel
    let ways := ((parts.zip (rows.zip names)).zip (places.zip xs)).map fun (((form, _), (_, gs, _), names), ps, x) => ({ form, names, rows := gs, places := ps, part := x } : Said)
    return { requested, scope := joined xs, ways }
  match v? with
  | some v => do
    let said ← mkAppM ``explainParts #[env, body, v, toExpr trees]
    match ← read (Except Miss (List Part)) (pure said) "the explanation" with
    | .error m => throwThe Unsaid (.miss m)
    | .ok xs =>
      let value ← read Nat (mkAppM ``AbsCases.numD #[v]) "the value"
      checked said (← mkAppOptM ``Except.ok #[mkConst ``Miss, none, toExpr xs]) ``parts_ok (some value) xs
  | none => do
    let said ← mkAppM ``explainNone #[env, body, toExpr (trees.map (·.2))]
    match ← read (Except Miss (List Nothing)) (pure said) "the explanation" with
    | .error m => throwThe Unsaid (.miss m)
    | .ok xs => checked said (← mkAppOptM ``Except.ok #[mkConst ``Miss, none, toExpr xs]) ``none_ok none (xs.map .nothing)

/-! ## The words -/

/-- What one alternative excludes. -/
def wayScope (value : Nat) : Joint → String
  | .every => "no result"
  | .upTo => s!"none is {value} or less"
  | .from => s!"none is {value} or more"
  | .only => s!"none is {value}"

/-- The guards by their numbers in the alternative, from 1, and their places in the query where these are others. -/
def guardsText (places gs : List Nat) : String :=
  let there := gs.map (places.getD · 0)
  M184Explain.placesText gs ++ if there = gs then "" else s!" ({M184Explain.placesText there} of the query)"

/-- One alternative. `i` counts from 0. -/
def Said.text (s : Said) (value i all : Nat) : String :=
  let cases : List (List Assume × List Nat × String) := match s.part with
    | .value x => x.cases.map fun c => (c.assumed, c.guards, caseScope value c.scope)
    | .nothing x => x.cases.map fun c => (c.1, c.2, caseScope value .every)
  let shown := s.part.shown
  let head := s!"alternative {i + 1} of {all}: {wayScope value s.part.scope}" ++ if shown.isEmpty then ", whatever its guards say" else s!", by {guardsText s.places shown}:"
  let lines := cases.map fun (as, gs, x) => s!"    if {assumedText s.names as}: {x}{if gs.isEmpty then "" else s!", by {M184Explain.placesText gs}"}"
  let byCases := if cases.length ≤ 1 then [] else s!"  in {cases.length} cases:" :: lines.take shownCases ++ if lines.length > shownCases then [s!"    and {lines.length - shownCases} more cases"] else []
  "\n".intercalate (head :: (shown.filterMap fun g => (guardText s.names s.rows g).map ("  " ++ ·)) ++ byCases)

/-- **The explanation**: first what the query excludes. That is what all alternatives exclude, and not more than any of them. -/
def Explained.text (x : Explained) : String :=
  let value := x.requested.getD 0
  "\n".intercalate (s!"how much is excluded: {scopeText value x.scope}" :: x.ways.mapIdx (fun i s => s.text value i x.ways.length) ++ ["checked by the kernel on the query itself"])

def Unsaid.text : Unsaid → String
  | .other => "how much is excluded isn't said here: the answer has no evidence for alternatives"
  | .unread ws => "how much is excluded isn't said, since not every alternative's evidence can be read:" ++ String.join (ws.map fun (i, form, w) => s!"\n  alternative {i + 1} ({form}): {reasonText w}")
  | .miss (.refused i r) => s!"how much is excluded isn't said: for alternative {i + 1}, {r.text}"
  | .miss .count => "how much is excluded isn't said: there isn't one piece of evidence for each alternative"
  | .kernel => "how much is excluded isn't said: the kernel didn't accept the explanation"
  | .data what => s!"how much is excluded isn't said: {what} can't be read"

/-- What is said of evidence for alternatives. -/
def choiceText (a : Asked) : MetaM String := do
  match ← explained a with
  | .ok x => return x.text
  | .error w => return w.text

/-! ## The command -/

/-- **The explanation of a table's answer**, whatever its evidence is. -/
def explanation (a : Asked) : MetaM String := M184Explain.explanation a (choiceText a)

/-- **The reply of `#logic_neg_show (explaining) e`.** The answer is elaborated once: a limit that is reached while the explanation is made can't cost the reply. -/
def replyText (e : Term) : TermElabM String := do
  let a ← NegShow.ask e
  let reply ← M184Explain.shownText a
  return s!"{reply}\n{← explanation a}"

/-- `#logic_neg_show (explaining) e`. The syntax is in `Cleap.Bridge.NegExplaining`. -/
@[command_elab NegExplaining.logicNegShowExplaining] def elabExplaining : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← Command.liftTermElabM (replyText ⟨stx[4]⟩))

end Cleap.Bridge.M191Explain
