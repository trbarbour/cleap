import Cleap.Bridge.M191Explain
import Cleap.Bridge.M227Three

/-!
# Cleap.Bridge.M227Explain: two guards that exclude a sum together, in the words of `#logic_neg_show (explaining)` (step M227, an experiment)

doc/TASK-LEAN-AFTER-1702.md M227; doc/reports/REPORT-M227.md. `#m227_show e` prints what `#logic_neg_show (explaining) e` prints, and reads one more kind of evidence: two rows of named guards that are enough with one side of the value (`M227Three.pairTree`).
It is only asked where the public command has a reason and no explanation, so nothing else gets other words. The check is the public one, `M201Sum.pieces_ok`, on the query itself.

The public command isn't changed. `scripts/m227/adopt.patch` is the change that would do this there: `M191Explain.Read.orSum` asks `M227Three.tree` in place of `M218Joint.tree`; `explained` here repeats its surroundings only because this step leaves them alone.
-/

open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M227Explain

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M191Parts (Miss)
open Cleap.Bridge.M191Explain (Unsaid Explained Said Read saysOf again oneOf)
open Cleap.Bridge.M201Sum (Evidence Piece explainPieces pieces_ok joined)
open Cleap.Bridge.NegShow (Asked FromExpr)
open Cleap.Bridge.ValRule (LineCert libXV)

/-- **Each alternative's evidence, by the public readers and then by this one.** `change` is for the tests: wrong evidence. -/
def explained (a : Asked) (certsOf : libXV.Cert → Option (List LineCert)) (change : List LineCert → List LineCert := id) : MetaM (Except Unsaid Explained) := ExceptT.run do
  let read (α : Type) [FromExpr α] (e : MetaM Expr) (what : String) : ExceptT Unsaid MetaM α := do
    let some x ← NegFind.read? α (← e) | throwThe Unsaid (.data what)
    return x
  unless a.isValue do throwThe Unsaid .other
  let .certified c _ ← read (Status libXV.Cert libXV.Root) (do mkAppM ``M65Reply.Reply.status #[← a.shown]) "the answer" | throwThe Unsaid .other
  let some certs := certsOf c | throwThe Unsaid .other
  let certs := change certs
  let (env, body, v) := (← a.env, ← a.body, ← mkAppM ``Request.v #[a.request])
  let rows ← read (List (Nat × List Con × List Con)) (do mkAppM ``M191Parts.rowsOf #[env, body, ← mkAppM ``Option.some #[v]]) "the list of alternatives"
  let sums ← read (List (Option (Nat × List Con × List Con))) (mkAppM ``M201Sum.rowsOf #[env, body, v]) "the list of sums"
  let places ← read (List (List Nat)) (mkAppM ``M191Parts.placesOf #[mkRawNatLit 0, body]) "the places of the guards"
  let parts := ((rows.zip certs).zip sums).map fun ((r, c), s) =>
    let plain := Read.plain r c
    match plain.tree, r.2.2, s with
    | .error _, [], some s =>
      let sum := plain.orSum s c
      match sum.tree, M227Three.pairTree s.1 s.2.1 s.2.2 c with
      | .error _, .ok t => { sum with unknowns := s.1, rows := s.2.1, tree := .ok (.sum t) }
      | _, _ => sum
    | _, _, _ => plain
  let names ← M178Find.names (parts.map (some ·.unknowns)) a.type.getAppArgs
  let unread := parts.zipIdx.filterMap fun (r, i) => match r.tree with | .error w => some (i, r.form, w) | .ok _ => none
  unless unread.isEmpty do throwThe Unsaid (.unread unread)
  let trees := parts.filterMap (·.tree.toOption) ++ (certs.drop rows.length).map fun _ => Evidence.plain false (.leaf ⟨[], []⟩)
  let said ← mkAppM ``explainPieces #[env, body, v, toExpr trees]
  match ← read (Except Miss (List Piece)) (pure said) "the explanation" with
  | .error m => throwThe Unsaid (.miss m)
  | .ok xs =>
    let proof ← mkAppM ``pieces_ok #[← mkExpectedTypeHint (← mkEqRefl said) (← mkEq said (← mkAppOptM ``Except.ok #[mkConst ``Miss, none, toExpr xs]))]
    if (← NegFind.confirms? { statement := ← inferType proof, proof }).isSome then throwThe Unsaid .kernel
    let ways := ((parts.zip names).zip (places.zip xs)).map fun ((r, names), ps, x) => ({ names, rows := r.rows, places := ps, piece := x } : Said)
    return { requested := some (← read Nat (mkAppM ``AbsCases.numD #[v]) "the value"), scope := joined xs, ways }

/-- For a query without a choice: step M184's words, or `none`. -/
def oneText (a : Asked) (change : List LineCert → List LineCert := id) : MetaM (Option String) := do
  if let some s ← M191Explain.oneText a change then return some s
  match ← explained a oneOf change with
  | .ok { requested, ways := [x], .. } => return some (M184Explain.text x.names x.rows (requested.getD 0) (saysOf x.piece))
  | _ => return none

/-- For a query with a choice. -/
def choiceText (a : Asked) : MetaM String := do
  match ← M191Explain.explained a with
  | .ok x => return x.text
  | .error (.unread w) => match ← explained a M191Explain.certsOf with
    | .ok x => return x.text
    | .error _ => return (Unsaid.unread w).text
  | .error w => return w.text

/-- **The explanation of a table's answer.** -/
def explanation (a : Asked) : MetaM String := M184Explain.explanation a (choiceText a) fun w => if again w then some (oneText a) else none

def replyText (e : Term) : TermElabM String := do
  let a ← NegShow.ask e
  let reply ← M184Explain.shownText a
  return s!"{reply}\n{← explanation a}"

/-- **An experiment**: `#logic_neg_show (explaining) e` with step M227's reader. -/
elab "#m227_show " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← Command.liftTermElabM (replyText e))

end Cleap.Bridge.M227Explain
