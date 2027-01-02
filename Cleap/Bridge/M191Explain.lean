import Cleap.Bridge.M178Find
import Cleap.Bridge.M184Explain
import Cleap.Bridge.M227Three

/-!
# Cleap.Bridge.M191Explain: how much a table's evidence excludes for a query with a choice, in words (steps M191, M191A, M201A, M214A, M218A and M227A)

doc/TASK-LEAN-AFTER-1440.md M191; doc/reports/REPORT-M191.md, doc/reports/REPORT-M191A.md. `#logic_neg_show (explaining)` says this where the table's evidence has a part for each alternative, and step M184's explanation elsewhere. Where step M184 has only a reason, a query without a choice is read here too, as a query with one alternative. The evidence for each alternative is taken out of the table's answer and made into a tree (`M191Parts.adaptPart`). Lean's kernel computes `explainPieces` or `explainNone` **on the query itself**, so also the list of alternatives. Then it is said
what the query excludes, and what each alternative does. If the result of an alternative is a **sum**, such as `x + x`, the evidence about its value is read with a coefficient for each unknown (`M201Sum.sumTree`, step M201; doc/reports/REPORT-M201.md, doc/reports/REPORT-M201A.md). If that finds nothing, a guard that the evidence names is added to one side of the value, such as `k ≤ a + b` for the result `a + b` (`M218Joint.jointTree`, step M218; doc/reports/REPORT-M218A.md), and then two such guards together (`M227Three.pairTree`, step M227; doc/reports/REPORT-M227A.md). Nothing is searched for, and if one alternative's evidence can't be read, nothing is said of the query.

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
open Cleap.Bridge.M191Parts (Part Miss adaptPart rowsOf placesOf explainNone none_ok)
open Cleap.Bridge.M201Sum (Found Evidence Piece explainPieces pieces_ok joined)
open Cleap.Bridge.NegShow (Asked FromExpr)
open Cleap.Bridge.ValRule (LineCert ValCert libXV)

deriving instance ToExpr for Refused
deriving instance ToExpr for Part
deriving instance ToExpr for Miss
deriving instance ToExpr for Evidence
deriving instance ToExpr for Found
deriving instance ToExpr for Piece

instance : FromExpr Part := ⟨fun k e => match NegShow.fieldsOf e ``Part.value 0 1, NegShow.fieldsOf e ``Part.nothing 0 1 with
  | some fs, _ => (NegShow.from? k fs[0]!).map .value
  | _, some fs => (NegShow.from? k fs[0]!).map .nothing
  | _, _ => none⟩
instance : FromExpr Miss := ⟨fun k e => match NegShow.fieldsOf e ``Miss.refused 0 2 with
  | some fs => do return .refused (← NegShow.from? k fs[0]!) (← NegShow.from? k fs[1]!)
  | none => if e.isConstOf ``Miss.count then some .count else none⟩

instance : FromExpr Found := ⟨fun k e => do
  let fs ← NegShow.fieldsOf e ``Found.mk 0 3
  return ⟨← NegShow.from? k fs[0]!, ← NegShow.from? k fs[1]!, ← NegShow.from? k fs[2]!⟩⟩
instance : FromExpr Piece := ⟨fun k e => match NegShow.fieldsOf e ``Piece.plain 0 1, NegShow.fieldsOf e ``Piece.sum 0 1 with
  | some fs, _ => (NegShow.from? k fs[0]!).map .plain
  | _, some fs => (NegShow.from? k fs[0]!).map .sum
  | _, _ => none⟩

/-- Why nothing is said. -/
inductive Unsaid where
  /-- The answer has no evidence for alternatives. -/
  | other
  /-- The evidence of these alternatives, counted from 0, isn't converted. Each has its kind and the reason. -/
  | unread (ws : List (Nat × String × String))
  | miss (m : Miss)
  | kernel
  /-- This isn't data that can be read. -/
  | data (what : String)

/-- What is known of one alternative, for the reader. -/
structure Said where
  names : List String
  rows : List Con
  /-- The places in the query of its guards, from 0. -/
  places : List Nat
  piece : Piece

/-- **An explanation that the kernel checked.** -/
structure Explained where
  /-- The requested value. Without one every piece is `nothing`. -/
  requested : Option Nat
  scope : Joint
  ways : List Said

/-- The evidence for each alternative. -/
def certsOf : libXV.Cert → Option (List LineCert)
  | .inr (.alternatives cs) => some cs
  | _ => none

/-- Why the evidence for a sum isn't turned into a tree. -/
def sumReason : String := "the result is a sum, and raising the least numbers with this value in place comes to no contradiction"

/-- **The evidence of one alternative, as it is read.** -/
structure Read where
  form : String
  unknowns : Nat
  rows : List Con
  tree : Except String Evidence

/-- By step M191's reader, where the result is one unknown, or one more or less. `rows` are the unknowns, the guards and the value. -/
def Read.plain (rows : Nat × List Con × List Con) (c : LineCert) : Read :=
  let (n, gs, vs) := rows
  ⟨formOf (.inr c.cert), n, gs, match adaptPart n gs vs c with
    | .ok (mark, t) => .ok (.plain mark t)
    | .error w => .error (reasonText w)⟩

/-- **Where that isn't read and the result is a sum**, by its coefficients. Evidence that is about the guards alone keeps its own reason if this doesn't read it either. -/
def Read.orSum (r : Read) (rows : Nat × List Con × List Con) (c : LineCert) : Read :=
  let (n, gs, vs) := rows
  match M227Three.tree n gs vs c, c with
  | .ok t, _ => { r with unknowns := n, rows := gs, tree := .ok (.sum t) }
  | .error _, .guardsClash .. | .error _, .guardsCycle .. | .error _, .guardsTree _ => r
  | .error _, _ => { r with tree := .error sumReason }

/-- **From the table's answer to a checked explanation.** `certsOf` takes the evidence for each alternative out of the answer's. -/
def explained (a : Asked) (change : List LineCert → List LineCert := id) (certsOf : libXV.Cert → Option (List LineCert) := certsOf) : MetaM (Except Unsaid Explained) := ExceptT.run do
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
  let plain := (rows.zip certs).map fun (r, c) => Read.plain r c
  -- The sums are only read where they are needed.
  let parts ← match v?, plain.any (·.tree matches .error _) with
    | some v, true => do
      let sums ← read (List (Option (Nat × List Con × List Con))) (mkAppM ``M201Sum.rowsOf #[env, body, v]) "the list of sums"
      pure <| ((plain.zip (rows.zip certs)).zip sums).map fun ((r, (_, _, vs), c), s) => match r.tree, vs, s with
        | .error _, [], some s => r.orSum s c
        | _, _, _ => r
    | _, _ => pure plain
  let names ← M178Find.names (parts.map (some ·.unknowns)) a.type.getAppArgs
  let unread := parts.zipIdx.filterMap fun (r, i) => match r.tree with | .error w => some (i, r.form, w) | .ok _ => none
  unless unread.isEmpty do throwThe Unsaid (.unread unread)
  -- One tree for each piece of evidence, also where there are too many or too few. The check counts them.
  let trees := parts.filterMap (·.tree.toOption) ++ (certs.drop rows.length).map fun _ => .plain false (.leaf ⟨[], []⟩)
  let checked (said lit : Expr) (thm : Name) (requested : Option Nat) (xs : List Piece) : ExceptT Unsaid MetaM Explained := do
    let proof ← mkAppM thm #[← mkExpectedTypeHint (← mkEqRefl said) (← mkEq said lit)]
    if (← NegFind.confirms? { statement := ← inferType proof, proof }).isSome then throwThe Unsaid .kernel
    let ways := ((parts.zip names).zip (places.zip xs)).map fun ((r, names), ps, x) => ({ names, rows := r.rows, places := ps, piece := x } : Said)
    return { requested, scope := joined xs, ways }
  match v? with
  | some v => do
    let said ← mkAppM ``explainPieces #[env, body, v, toExpr trees]
    match ← read (Except Miss (List Piece)) (pure said) "the explanation" with
    | .error m => throwThe Unsaid (.miss m)
    | .ok xs =>
      let value ← read Nat (mkAppM ``AbsCases.numD #[v]) "the value"
      checked said (← mkAppOptM ``Except.ok #[mkConst ``Miss, none, toExpr xs]) ``pieces_ok (some value) xs
  | none => do
    let said ← mkAppM ``explainNone #[env, body, toExpr (trees.filterMap fun | .plain _ t => some t | .sum _ => none)]
    match ← read (Except Miss (List Nothing)) (pure said) "the explanation" with
    | .error m => throwThe Unsaid (.miss m)
    | .ok xs => checked said (← mkAppOptM ``Except.ok #[mkConst ``Miss, none, toExpr xs]) ``none_ok none (xs.map fun x => .plain (.nothing x))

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
  let cases : List (List Assume × List Nat × String) := match s.piece with
    | .plain (.value x) => x.cases.map fun c => (c.assumed, c.guards, caseScope value c.scope)
    | .sum x => x.cases.map fun c => (c.assumed, c.guards, caseScope value c.scope)
    | .plain (.nothing x) => x.cases.map fun c => (c.1, c.2, caseScope value .every)
  let shown := s.piece.shown
  let head := s!"alternative {i + 1} of {all}: {wayScope value s.piece.scope}" ++ if shown.isEmpty then ", whatever its guards say" else s!", by {guardsText s.places shown}:"
  let lines := cases.map fun (as, gs, x) => s!"    if {assumedText s.names as}: {x}{if gs.isEmpty then "" else s!", by {M184Explain.placesText gs}"}"
  let byCases := if cases.length ≤ 1 then [] else s!"  in {cases.length} cases:" :: lines.take shownCases ++ if lines.length > shownCases then [s!"    and {lines.length - shownCases} more cases"] else []
  "\n".intercalate (head :: (shown.filterMap fun g => (guardText s.names s.rows g).map ("  " ++ ·)) ++ byCases)

/-- **The explanation**: first what the query excludes. That is what all alternatives exclude, and not more than any of them. -/
def Explained.text (x : Explained) : String :=
  let value := x.requested.getD 0
  "\n".intercalate (s!"how much is excluded: {scopeText value x.scope}" :: x.ways.mapIdx (fun i s => s.text value i x.ways.length) ++ ["checked by the kernel on the query itself"])

def Unsaid.text : Unsaid → String
  | .other => "how much is excluded isn't said here: the answer has no evidence for alternatives"
  | .unread ws => "how much is excluded isn't said, since not every alternative's evidence can be read:" ++ String.join (ws.map fun (i, form, w) => s!"\n  alternative {i + 1} ({form}): {w}")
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

/-! ## A query without a choice

**It is a query with one alternative.** So where step M184 can only give a reason, the evidence is read again as that of the one alternative, with a coefficient for each unknown (step M214; doc/reports/REPORT-M214.md, doc/reports/REPORT-M214A.md). `pieces_ok` and `none_ok` are about the query as it was written. -/

/-- The evidence of a query without a choice, as that of its one alternative. -/
def oneOf : libXV.Cert → Option (List LineCert)
  | .inr c => c.line?.map ([·])
  | .inl _ => none

/-- What a piece says, for step M184's words. They need no tree, so that of a sum is left empty. -/
def saysOf : Piece → Says
  | .plain (.value x) => .value x
  | .plain (.nothing x) => .nothing x
  | .sum x => .value ⟨⟨x.shown, true⟩, x.scope, x.cases, .leaf ⟨[], []⟩⟩

/-- **The explanation as evidence for one alternative**, in step M184's words, or `none`. `change` is for the tests: wrong evidence. -/
def oneText (a : Asked) (change : List LineCert → List LineCert := id) : MetaM (Option String) := do
  match ← explained a change oneOf with
  | .ok { requested, ways := [x], .. } => return some (M184Explain.text x.names x.rows (requested.getD 0) (saysOf x.piece))
  | _ => return none

/-- The reasons of step M184 after which the evidence is read again. The others are about no evidence, or about a choice. -/
def again : Why → Bool
  | .value | .otherRule | .cycle => true
  | _ => false

/-- **The explanation of a table's answer**, whatever its evidence is. -/
def explanation (a : Asked) : MetaM String := M184Explain.explanation a (choiceText a) fun w => if again w then some (oneText a) else none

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
