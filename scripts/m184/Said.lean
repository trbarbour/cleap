import Cleap.Bridge.M6Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M8Client
import Cleap.Bridge.M9Client
import Cleap.Bridge.M10Client
import Cleap.Bridge.M11Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M15Client
import Cleap.Bridge.M38Client
import Cleap.Bridge.M177Client
import Cleap.Bridge.M191Explain

/-!
# The explanations and both trees, for the count (step M184; PROTOCOL.md)

`m184_ask KEY e` prints one JSON line for the table's answer `e`: whether the reply is the command's, the explanation as it is printed, and for converted evidence what the kernel says of the full and of the short tree.
`m184_time KEY ROUNDS e` prints the times of the reply and of the explanation.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.M177Tree Cleap.Bridge.M177Convert Cleap.Bridge.M184Explain Cleap.Bridge.M191Explain

namespace M184

/-- One tree. `accepted` is the kernel's answer. -/
structure Side where
  accepted : Bool
  scope : String
  shown : List Nat
  leaves : Nat
  depth : Nat
  deriving ToJson

structure Reply where
  /-- The reply that the explanation is added to is that of `#logic_neg_show`, and the whole begins with it. -/
  same : Bool
  begins : Bool
  form : String
  /-- What stands below the reply. -/
  said : String
  full : Option Side := none
  short : Option Side := none
  deriving ToJson

def scopeName : M168Split.Joint → String
  | .every => "every"
  | .upTo => "upTo"
  | .from => "from"
  | .only => "only"

/-- Whether the kernel computes `true`. -/
def holds (b : Expr) : MetaM Bool := do
  let yes := mkConst ``true
  return (← NegFind.confirms? { statement := ← mkEq b yes, proof := ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq b yes) }).isNone

/-- The full tree on the original term, and the short one on the term with the shown guards alone. -/
def sides (a : NegShow.Asked) (c : Converted) : MetaM (Side × Side) := do
  let (env, body) := (← a.env, ← a.body)
  let some (n, gs) ← NegFind.read? (Nat × List LeastPoint.Con) (← mkAppM ``LeastPoint.system #[← mkAppM ``SumFibre.numIx #[env], mkRawNatLit 0, body]) | throwError "no guards"
  -- Any value will do where the evidence is about the guards alone.
  let v ← if a.isValue then mkAppM ``NegTable.Request.v #[a.request] else mkAppM ``Cleap.Source.Val.ofNat #[mkRawNatLit 0]
  let some vs ← NegFind.read? (List LeastPoint.Con) (← mkAppM ``LeastPoint.valueCons #[env, body, v]) | throwError "no value"
  let cert ← if a.isValue then do
      let some (.certified x _) ← NegFind.read? (NegTable.Status ValRule.libXV.Cert ValRule.libXV.Root) (← mkAppM ``M65Reply.Reply.status #[← a.shown]) | throwError "no evidence"
      pure x
    else do
      let some ty ← NegFind.read? Cleap.Source.Ty (← whnf a.type).getAppArgs[1]! | throwError "no type"
      let some (.absent x) ← NegFind.read? (NegTable.AnyStatus ValRule.libXV.Cert ValRule.libXV.Root (Cleap.Source.Val ty)) (← mkAppM ``M65Reply.Reply.status #[← a.shown]) | throwError "no evidence"
      pure x
  let .ok (withValue, full) := fullTree n gs (if a.isValue then vs else []) cert | throwError "no full tree"
  let whole ← if withValue then do
      let some (.ok x) ← NegFind.read? (Except Refused Finding) (← mkAppM ``explain #[env, body, v, toExpr full]) | throwError "the full tree is refused"
      pure (x.scope, x.shown.guards)
    else do
      let some (some x) ← NegFind.read? (Option Nothing) (← mkAppM ``explainAll #[env, body, toExpr full]) | throwError "the full tree is refused"
      pure (.every, x.shown)
  let fullOk ← holds (← if withValue then mkAppM ``valueOk #[env, body, v, toExpr full] else mkAppM ``guardsOk #[env, body, toExpr full])
  let (scope, shown, value) := match c.says with
    | .value x => (x.scope, x.shown.guards, x.shown.value)
    | .nothing x => (.every, x.shown, false)
  let rest ← mkAppM ``Tree.rest #[env, body, v, toExpr c.tree]
  let term ← mkAppM ``M122Source.drop #[← mkAppM ``M108Support.Support.holds #[toExpr (⟨shown, value⟩ : M108Support.Support)], body]
  let shortOk ← holds (← mkAppM ``accepts #[env, term, v, toExpr value, rest])
  return (⟨fullOk, scopeName whole.1, whole.2, size full, depth full⟩, ⟨shortOk, scopeName scope, shown, size c.tree, depth c.tree⟩)

elab "m184_ask " key:str e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let plain ← NegShow.answerText e
      let asked ← replyText e
      let a ← NegShow.ask e
      let (form, c) ← convertAnswer a
      let mut r : Reply := { same := (← shownText a) == plain, begins := asked.startsWith (plain ++ "\n"), form, said := (asked.drop (plain.length + 1)).toString }
      if let .ok c := c then
        let (full, short) ← sides a c
        r := { r with full, short }
      IO.println s!"M184\t{(Json.mkObj [("key", key.getString), ("reply", toJson r)]).compress}"

def timed {α : Type} (x : TermElabM α) : TermElabM (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← x
  return (r, ((← IO.monoNanosNow) - t0) / 1000)

elab "m184_time " key:str rounds:num e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let mut plain := []
      let mut more := []
      for _ in List.range rounds.getNat do
        let (_, t) ← timed (NegShow.answerText e)
        let (_, u) ← timed do explanation (← NegShow.ask e)
        plain := t :: plain
        more := u :: more
      IO.println s!"M184\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("plainUs", toJson plain), ("moreUs", toJson more)])]).compress}"

end M184
