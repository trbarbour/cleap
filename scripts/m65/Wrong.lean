import Read

/-!
# Records with one part changed (step M65, private to this directory)

The controls: a wrong part, a part that isn't mentioned, and another explanation that is true as well.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply

namespace M65

open Cleap.Source (Ty Val Rel)

/-! ## Data as a term -/

deriving instance ToExpr for Ty
deriving instance ToExpr for LeastPoint.Step
deriving instance ToExpr for SumFibre.End
deriving instance ToExpr for SumFibre.Piece
deriving instance ToExpr for AbsCases.CertX
deriving instance ToExpr for ValRule.LineCert
deriving instance ToExpr for ValRule.ValCert
deriving instance ToExpr for AbsCases.RootX
deriving instance ToExpr for ValRule.ValRoot
deriving instance ToExpr for Listing
instance {α β : Type} [ToExpr α] [ToExpr β] : ToExpr (α ⊕ β) :=
  ⟨fun | .inl a => mkApp3 (mkConst ``Sum.inl [0, 0]) (toTypeExpr α) (toTypeExpr β) (toExpr a) | .inr b => mkApp3 (mkConst ``Sum.inr [0, 0]) (toTypeExpr α) (toTypeExpr β) (toExpr b),
    mkApp2 (mkConst ``Sum [0, 0]) (toTypeExpr α) (toTypeExpr β)⟩
instance : ToExpr ValRule.libXV.Root := inferInstanceAs (ToExpr (AbsCases.RootX ⊕ ValRule.ValRoot))
instance : ToExpr ValRule.libXV.Cert := inferInstanceAs (ToExpr (AbsCases.CertX ⊕ ValRule.ValCert))
deriving instance ToExpr for Gaps
deriving instance ToExpr for Status
deriving instance ToExpr for SelectionLaw
deriving instance ToExpr for Provenance
deriving instance ToExpr for AnyStatus

def valExpr : {a : Ty} → Val a → Expr
  | a, .bot => mkApp (mkConst ``Val.bot) (toExpr a)
  | _, .zero => mkConst ``Val.zero
  | _, .one => mkConst ``Val.one
  | _, .pair (a := a) (b := b) v w => mkApp4 (mkConst ``Val.pair) (toExpr a) (toExpr b) (valExpr v) (valExpr w)
  | _, .nzero => mkConst ``Val.nzero
  | _, .succ v => mkApp (mkConst ``Val.succ) (valExpr v)

instance {a : Ty} : ToExpr (Val a) := ⟨valExpr, mkApp (mkConst ``Val) (toExpr a)⟩

deriving instance ToExpr for Rel
deriving instance ToExpr for ValRule.OutWhy
deriving instance ToExpr for ValRule.AtomAt
deriving instance ToExpr for ValRule.PieceAt
deriving instance ToExpr for ValRule.Reason
deriving instance ToExpr for Diff.Origin
deriving instance ToExpr for Diff.Edge
deriving instance ToExpr for LeastPoint.Row
deriving instance ToExpr for LeastPoint.Open
deriving instance ToExpr for ValueAnswer.Unread
deriving instance ToExpr for AnyWitness.Why
deriving instance ToExpr for KicsLean.Graph.CutCause
deriving instance ToExpr for KicsLean.Graph.CutEvent
deriving instance ToExpr for ValueDetail
deriving instance ToExpr for AnyDetail
deriving instance ToExpr for Reply

/-! ## One part changed -/


/-- A part of a proposal that a control makes wrong. -/
inductive Spoil where
  | no | value | source | status | cut | detail | leftOut
  /-- The explanation, or the rule left out, isn't mentioned. -/
  | noDetail | noLeftOut
  deriving DecidableEq, Repr

def Spoil.all : List Spoil := [.value, .source, .status, .cut, .detail, .leftOut, .noDetail, .noLeftOut]
def Spoil.name (s : Spoil) : String := ((reprStr s).splitOn ".").getLast!

def more : List Nat → List Nat
  | [] => [1]
  | n :: ns => (n + 1) :: ns

def otherCuts (j : Nat) (cs : List KicsLean.Graph.CutEvent) : List KicsLean.Graph.CutEvent := if cs.isEmpty then [⟨.fuel, j, none⟩] else []

def otherRule : Option AbsCases.RootX → Option AbsCases.RootX
  | some .parity => some .freeN
  | _ => some .parity

/-- A wrong reply. Where a reply has no such part, it stays as it is. -/
def Spoil.ofValue (s : Spoil) (r : ValueReply) : ValueReply := match s with
  | .no => r
  | .value => { r with status := match r.status with
      | .hasResult v us => .hasResult (v + 1) us
      | .certified (.inr (.guardsClash g us)) l => .certified (.inr (.guardsClash (g + 1) us)) l
      | st => st }
  | .source => { r with status := match r.status with
      | .hasResult v us => .hasResult v (more us)
      | .certified (.inr _) l => .certified (.inl .fail) l
      | .certified (.inl _) l => .certified (.inr .valueGuard) l
      | st => st }
  | .status => { r with status := match r.status with | .noRule => .excluded | _ => .noRule }
  | .cut => { r with cuts := otherCuts r.round r.cuts }
  | .detail => { r with detail := match r.detail with
      | .unread .value => .unread .result
      | _ => .unread .value }
  | .leftOut => { r with leftOut := otherRule r.leftOut }
  | .noDetail => { r with detail := .nothing }
  | .noLeftOut => { r with leftOut := none }

def Spoil.ofAny {a : Ty} (s : Spoil) (r : AnyReply a) : AnyReply a := match s with
  | .no => r
  | .value => { r with status := match r.status with
      | .hasResult _ p => .hasResult .bot p
      | .absent (.inr (.guardsClash g us)) => .absent (.inr (.guardsClash (g + 1) us))
      | st => st }
  | .source => { r with status := match r.status with
      | .hasResult v .supplied => .hasResult v (.generated .oneUnknown)
      | .hasResult v _ => .hasResult v .supplied
      | .absent (.inr _) => .absent (.inl .fail)
      | .absent (.inl _) => .absent (.inr .valueGuard)
      | st => st }
  | .status => { r with status := match r.status with | .noRule => .unattainable | _ => .noRule }
  | .cut => { r with cuts := otherCuts r.round r.cuts }
  | .detail => { r with detail := match r.detail with
      | .why .climbing => .why .result
      | _ => .why .climbing }
  | .leftOut => { r with leftOut := otherRule r.leftOut }
  | .noDetail => { r with detail := .nothing }
  | .noLeftOut => { r with leftOut := none }

def AnyRecord.spoiled (s : Spoil) : AnyRecord → Expr × Bool
  | .value r => (toExpr (s.ofValue r), decide (s.ofValue r ≠ r))
  | .any _ r => (toExpr (s.ofAny r), decide (s.ofAny r ≠ r))

/-- **The same record with each other explanation that is true of the answer.** They are read off the answer, as the record is. -/
def others (a : Expr) : AnyRecord → MetaM (List (String × Expr))
  | .value r => do
    let e ← withTransparency .all (normal (← mkAppM ``trueValueDetails #[← mkAppM ``AnswerG.outcome #[a]]))
    let some ds := (from? e : Option (List ValueDetail)) | throwError "explanations not read: {e}"
    return (ds.filter (· ≠ r.detail)).map fun d => (valueKind d, toExpr { r with detail := d })
  | .any _ r => do
    let e ← withTransparency .all (normal (← mkAppM ``trueAnyDetails #[← mkAppM ``AnswerG.outcome #[a]]))
    let some ds := (from? e : Option (List AnyDetail)) | throwError "explanations not read: {e}"
    return (ds.filter (· ≠ r.detail)).map fun d => (anyKind d, toExpr { r with detail := d })
where
  valueKind : ValueDetail → String
    | .nothing => "nothing"
    | .path .. => "path"
    | .reason _ => "reason"
    | .lines ls => if ls.isEmpty then "no lines" else "lines"
    | .cycle es => if es.isEmpty then "no cycle" else "cycle"
    | .tree rs => if rs.isEmpty then "no tree" else "tree"
    | .valueTree rs => if rs.isEmpty then "no value tree" else "value tree"
    | .undecided .. => "undecided"
    | .unread _ => "unread"
  anyKind : AnyDetail → String
    | .nothing => "nothing"
    | .cycles ls => if ls.isEmpty then "no lines" else "lines"
    | .cycle es => if es.isEmpty then "no cycle" else "cycle"
    | .tree rs => if rs.isEmpty then "no tree" else "tree"
    | .lineWhy .. => "line"
    | .why _ => "why"

/-- The verdict on a record, as a word. -/
def verdict (way : Way) (a lit : Expr) (isValue : Bool) : MetaM String := do
  let (p, h) ← confirmation way a lit isValue
  return match ← kernelAccepts p h with
    | .ok _ => "accepted"
    | .error _ => "refused"

/-- `m65_wrong PART ANSWER`: the command with one part made wrong, for the tests. -/
syntax "m65_wrong " ident term : command
@[command_elab commandM65_wrong__] def elabWrong : CommandElab := fun stx => do
  let some s := Spoil.all.find? (·.name == stx[1].getId.toString) | throwError "no such part"
  let e : Term := ⟨stx[2]⟩
  let r : Result ← liftTermElabM <| reading do
    let (a, _, isValue) ← answer e
    let (_, _, r, _) ← readRecord a isValue
    let (lit, _) := r.spoiled s
    let (p, h) ← confirmation .exact a lit isValue
    match ← kernelAccepts p h with
    | .ok _ => return .shown "accepted"
    | .error why => return .refused (← wrongParts a lit isValue) why
  report e r

end M65
