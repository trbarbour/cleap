import Cleap.Bridge.M191Explain
import Cleap.Bridge.M201Sum

/-!
# Cleap.Bridge.M201Explain: how much is excluded where an alternative's result is a sum, in words (step M201, an experiment)

doc/TASK-LEAN-AFTER-1508.md M201; doc/reports/REPORT-M201.md. `#m201_show e` is `#logic_neg_show (explaining) e` with one difference, and no other command uses it. If that can't read the evidence of some alternative of a query with a choice, this one reads the
evidence about the value of a **sum** there (`M201Sum.sumTree`). Lean's kernel computes `explainPieces` on the query itself. The words are step M191's. If an alternative still can't be read, nothing is said of the query, and the reply names each such alternative with a reason.
-/

open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M201Explain

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M168Split (Joint)
open Cleap.Bridge.M177Tree
open Cleap.Bridge.M177Convert
open Cleap.Bridge.M191Parts (Part Miss placesOf)
open Cleap.Bridge.M191Explain (Unsaid certsOf wayScope guardsText)
open Cleap.Bridge.M201Sum
open Cleap.Bridge.NegShow (Asked FromExpr)
open Cleap.Bridge.ValRule (LineCert libXV)

deriving instance ToExpr for Evidence
deriving instance ToExpr for Found
deriving instance ToExpr for Piece

instance : FromExpr Found := ⟨fun k e => do
  let fs ← NegShow.fieldsOf e ``Found.mk 0 3
  return ⟨← NegShow.from? k fs[0]!, ← NegShow.from? k fs[1]!, ← NegShow.from? k fs[2]!⟩⟩
instance : FromExpr Piece := ⟨fun k e => match NegShow.fieldsOf e ``Piece.plain 0 1, NegShow.fieldsOf e ``Piece.sum 0 1 with
  | some fs, _ => (NegShow.from? k fs[0]!).map .plain
  | _, some fs => (NegShow.from? k fs[0]!).map .sum
  | _, _ => none⟩

/-- Why the evidence for a sum isn't turned into a tree. -/
def sumReason : String := "the result is a sum, and raising the least numbers with this value in place comes to no contradiction"

/-- What is known of one alternative, for the reader. -/
structure Said where
  names : List String
  rows : List Con
  /-- The places in the query of its guards, from 0. -/
  places : List Nat
  piece : Piece

/-- **An explanation that the kernel checked.** -/
structure Explained where
  requested : Nat
  scope : Joint
  ways : List Said

/-- Why nothing is said, or the explanation. Evidence that step M191 reads is read as there. `change` is for the tests: wrong evidence. -/
def explained (a : Asked) (change : List Evidence → List Evidence := id) : MetaM (Except String Explained) := ExceptT.run do
  let read (α : Type) [FromExpr α] (e : MetaM Expr) (what : String) : ExceptT String MetaM α := do
    let some x ← NegFind.read? α (← e) | throwThe String s!"{what} can't be read"
    return x
  let status ← mkAppM ``M65Reply.Reply.status #[← a.shown]
  let .certified c _ ← read (Status libXV.Cert libXV.Root) (pure status) "the answer" | throwThe String "there is no evidence about a value"
  let some certs := certsOf c | throwThe String "the answer has no evidence for alternatives"
  let (env, body, v) := (← a.env, ← a.body, ← mkAppM ``Request.v #[a.request])
  let old ← read (List (Nat × List Con × List Con)) (mkAppM ``M191Parts.rowsOf #[env, body, ← mkAppM ``Option.some #[v]]) "the list of alternatives"
  let sums ← read (List (Option (Nat × List Con × List Con))) (mkAppM ``M201Sum.rowsOf #[env, body, v]) "the list of sums"
  let places ← read (List (List Nat)) (mkAppM ``placesOf #[mkRawNatLit 0, body]) "the places of the guards"
  let parts := ((old.zip sums).zip certs).map fun (((n, gs, vs), s), c) => match M191Parts.adaptPart n gs vs c, s with
    | .ok (mark, t), _ => (n, gs, formOf (.inr c.cert), Except.ok (Evidence.plain mark t))
    | .error w, some (n', gs', vs') => if vs.isEmpty then (n', gs', formOf (.inr c.cert), (sumTree n' gs' vs' c).toOption.elim (.error sumReason) (.ok <| .sum ·)) else (n, gs, formOf (.inr c.cert), .error (M184Explain.reasonText w))
    | .error w, none => (n, gs, formOf (.inr c.cert), .error (M184Explain.reasonText w))
  let unread := parts.zipIdx.filterMap fun ((_, _, form, r), i) => match r with | .error w => some s!"\n  alternative {i + 1} ({form}): {w}" | .ok _ => none
  unless unread.isEmpty do throwThe String s!"since not every alternative's evidence can be read:{String.join unread}"
  let names ← M178Find.names (parts.map (some ·.1)) a.type.getAppArgs
  let trees := change (parts.filterMap (·.2.2.2.toOption) ++ (certs.drop old.length).map fun _ => .plain false (.leaf ⟨[], []⟩))
  let said ← mkAppM ``explainPieces #[env, body, v, toExpr trees]
  match ← read (Except Miss (List Piece)) (pure said) "the explanation" with
  | .error (.refused i r) => throwThe String s!"for alternative {i + 1}, {r.text}"
  | .error .count => throwThe String "there isn't one piece of evidence for each alternative"
  | .ok xs =>
    let proof ← mkAppM ``pieces_ok #[← mkExpectedTypeHint (← mkEqRefl said) (← mkEq said (← mkAppOptM ``Except.ok #[mkConst ``Miss, none, toExpr xs]))]
    if (← NegFind.confirms? { statement := ← inferType proof, proof }).isSome then throwThe String "the kernel didn't accept the explanation"
    let ways := ((parts.zip names).zip (places.zip xs)).map fun (((_, gs, _, _), names), ps, x) => ({ names, rows := gs, places := ps, piece := x } : Said)
    return { requested := ← read Nat (mkAppM ``AbsCases.numD #[v]) "the value", scope := joined xs, ways }

/-! ## The words -/

/-- One alternative. `i` counts from 0. The words are those of step M191. -/
def Said.text (s : Said) (value i all : Nat) : String := match s.piece with
  | .plain x => ({ form := "", names := s.names, rows := s.rows, places := s.places, part := x } : M191Explain.Said).text value i all
  | .sum x =>
    -- A finding with the same words. What it doesn't say is left empty.
    let shown : M108Support.Support := ⟨x.shown, true⟩
    ({ form := "", names := s.names, rows := s.rows, places := s.places, part := .value ⟨shown, x.scope, x.cases, .leaf ⟨[], []⟩⟩ } : M191Explain.Said).text value i all

def Explained.text (x : Explained) : String :=
  "\n".intercalate (s!"how much is excluded: {M184Explain.scopeText x.requested x.scope}" :: x.ways.mapIdx (fun i s => s.text x.requested i x.ways.length) ++ ["checked by the kernel on the query itself"])

/-- What is said of evidence for alternatives: step M191's words wherever it can read the evidence. -/
def choiceText (a : Asked) : MetaM String := do
  match ← M191Explain.explained a with
  | .ok x => return x.text
  | .error w =>
    unless w matches .unread _ && a.isValue do return w.text
    match ← explained a with
    | .ok x => return x.text
    | .error w => return s!"how much is excluded isn't said, {w}"

/-- `#m201_show e`: `#logic_neg_show (explaining) e`, which also reads the evidence about the value of a sum. Experimental (step M201). -/
syntax (name := m201Show) "#m201_show " term : command

@[command_elab m201Show] def elabM201Show : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← Command.liftTermElabM do
      let a ← NegShow.ask ⟨stx[1]⟩
      let reply ← M184Explain.shownText a
      return s!"{reply}\n{← M184Explain.explanation a (choiceText a)}")

end Cleap.Bridge.M201Explain
