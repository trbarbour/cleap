import Cleap.Bridge.NegFindParts
import Cleap.Bridge.M177Adapt

/-!
# Cleap.Bridge.M177Convert: from a table's answer to an explanation that the kernel checked (steps M177 and M184A)

doc/reports/REPORT-M177.md, doc/reports/REPORT-M184A.md. `convertAnswer` takes the evidence out of a table's answer, converts it (`M177Adapt.adapt`), and lets Lean's kernel check the tree **on the answer's own query, input and value**. `Cleap.Bridge.M184Explain` says what comes out, on request in
`#logic_neg_show`.
-/

open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M177Convert

open Lean Meta
open Cleap.Bridge.M177Tree
open Cleap.Bridge.NegShow (FromExpr from? fieldsOf)
open Cleap.Bridge.M168Split (Joint)
open Cleap.Bridge.M108Support (Support)
open Cleap.Bridge.LeastPoint (Con)

deriving instance ToExpr for Assume
deriving instance ToExpr for Leaf
deriving instance ToExpr for Tree
deriving instance ToExpr for M158Value.Scope
deriving instance ToExpr for Joint
deriving instance ToExpr for Support
deriving instance ToExpr for Case
deriving instance ToExpr for Finding
deriving instance ToExpr for Nothing

/-! ### Reading a finding -/

/-- One of these constants. -/
@[instance_reducible] def constant {α : Type} (names : List (Name × α)) : FromExpr α := ⟨fun _ e => names.lookup (e.constName?.getD .anonymous)⟩

instance : FromExpr M158Value.Scope := constant [(``M158Value.Scope.every, .every), (``M158Value.Scope.upTo, .upTo), (``M158Value.Scope.from, .from)]
instance : FromExpr Joint := constant [(``Joint.every, .every), (``Joint.upTo, .upTo), (``Joint.from, .from), (``Joint.only, .only)]
instance : FromExpr Refused := constant [(``Refused.unread, .unread), (``Refused.wrong, .wrong), (``Refused.bothRows, .bothRows)]
instance : FromExpr Support := ⟨fun k e => do
  let fs ← fieldsOf e ``Support.mk 0 2
  return ⟨← from? k fs[0]!, ← from? k fs[1]!⟩⟩
instance : FromExpr Assume := ⟨fun k e => do
  let fs ← fieldsOf e ``Assume.mk 0 3
  return ⟨← from? k fs[0]!, ← from? k fs[1]!, ← from? k fs[2]!⟩⟩
instance : FromExpr Case := ⟨fun k e => do
  let fs ← fieldsOf e ``Case.mk 0 3
  return ⟨← from? k fs[0]!, ← from? k fs[1]!, ← from? k fs[2]!⟩⟩
def treeFrom? : Nat → Expr → Option Tree
  | 0, _ => none
  | k + 1, e => match fieldsOf e ``Tree.leaf 0 1 with
    | some fs => do
      let xs ← fieldsOf fs[0]! ``Leaf.mk 0 2
      return .leaf ⟨← from? (k + 1) xs[0]!, ← from? (k + 1) xs[1]!⟩
    | none => do
      let fs ← fieldsOf e ``Tree.split 0 4
      return .split (← from? k fs[0]!) (← from? k fs[1]!) (← treeFrom? k fs[2]!) (← treeFrom? k fs[3]!)
instance : FromExpr Tree := ⟨treeFrom?⟩
instance : FromExpr Finding := ⟨fun k e => do
  let fs ← fieldsOf e ``Finding.mk 0 4
  return ⟨← from? k fs[0]!, ← from? k fs[1]!, ← from? k fs[2]!, ← from? k fs[3]!⟩⟩
instance : FromExpr Nothing := ⟨fun k e => do
  let fs ← fieldsOf e ``Nothing.mk 0 2
  return ⟨← from? k fs[0]!, ← from? k fs[1]!⟩⟩
instance {ε α : Type} [FromExpr ε] [FromExpr α] : FromExpr (Except ε α) := ⟨fun k e => match fieldsOf e ``Except.ok 2 1, fieldsOf e ``Except.error 2 1 with
  | some fs, _ => (from? k fs[0]!).map .ok
  | _, some fs => (from? k fs[0]!).map .error
  | _, _ => none⟩

/-- What the kernel accepted: about a value, or that there is no result. -/
inductive Says where
  | value (x : Finding)
  | nothing (x : Nothing)

/-- A converted answer: how many nodes the evidence has, the tree, and what it says. -/
structure Converted where
  nodes : Nat
  tree : Tree
  says : Says

/-- Why there is no explanation: the evidence isn't converted, or the tree is refused, by the program or by the kernel. -/
inductive Unsaid where
  | why (w : Why)
  | refused (r : Refused)
  | kernel

/-- Why a tree is refused, in words. -/
def _root_.Cleap.Bridge.M177Tree.Refused.text : Refused → String
  | .unread => "the result isn't an unknown, or one more or less, so the value has no rows"
  | .wrong => "a leaf doesn't contradict itself"
  | .bothRows => "a leaf takes both rows of the value"

def size : Tree → Nat
  | .leaf _ => 1
  | .split _ _ b a => size b + size a

def depth : Tree → Nat
  | .leaf _ => 0
  | .split _ _ b a => 1 + Nat.max (depth b) (depth a)

open Cleap.Bridge.ValRule (ValCert libXV) in
def formOf : libXV.Cert → String
  | .inl _ => "absence"
  | .inr c => match c with
    | .valueGuard => "valueGuard" | .outsideImage => "outsideImage" | .fibreCover _ => "fibreCover" | .valueClash .. => "valueClash" | .guardsClash .. => "guardsClash" | .guardsCycle .. => "guardsCycle"
    | .guardsTree ss => if ss.any (· matches .cycle ..) then "guardsTree with a cycle" else "guardsTree"
    | .valueTree ss => if ss.any (· matches .cycle ..) then "valueTree with a cycle" else "valueTree"
    | .alternatives _ => "alternatives"

/-- **From the answer to a checked explanation.** The evidence, the guards and the value's rows are read by reduction. The kernel computes `explain` or `explainAll` on the query itself. -/
def convertAnswer (a : NegShow.Asked) : MetaM (String × Except Unsaid Converted) := do
  let read (α : Type) [FromExpr α] (e : MetaM Expr) (what : String) : MetaM α := do
    let some x ← NegFind.read? α (← e) | throwError "{NegTableGen.showCmd}: {what} isn't read"
    return x
  let shown ← a.shown
  let evidence (c : ValRule.libXV.Cert) : MetaM (String × Except Unsaid Converted) := do
    let (env, body) := (← a.env, ← a.body)
    let guards ← mkAppM ``LeastPoint.system #[← mkAppM ``SumFibre.numIx #[env], mkRawNatLit 0, body]
    let gs ← read (List Con) (mkAppM ``Prod.snd #[guards]) "the list of guards"
    let n ← read Nat (mkAppM ``Prod.fst #[guards]) "the number of unknowns"
    let v? ← if a.isValue then some <$> mkAppM ``Request.v #[a.request] else pure none
    let vs ← match v? with
      | some v => read (List Con) (mkAppM ``LeastPoint.valueCons #[env, body, v]) "the value"
      | none => pure []
    let nodes := match c with
      | .inr (.valueTree ss) | .inr (.guardsTree ss) => ss.length
      | _ => 1
    let accepted (said lit : Expr) (thm : Name) (says : Says) (t : Tree) : MetaM (Except Unsaid Converted) := do
      let proof ← mkAppM thm #[← mkExpectedTypeHint (← mkEqRefl said) (← mkEq said lit)]
      return if (← NegFind.confirms? { statement := ← inferType proof, proof }).isSome then .error .kernel else .ok ⟨nodes, t, says⟩
    let answer : Except Unsaid Converted ← match adapt n gs vs c with
      | .error w => pure (.error (.why w))
      | .ok (false, t) => do
        let said ← mkAppM ``explainAll #[env, body, toExpr t]
        match ← read (Option Nothing) (pure said) "the explanation" with
        | none => pure (.error (.refused .wrong))
        | some x => accepted said (toExpr (some x)) ``explainAll_ok (.nothing x) t
      | .ok (true, t) => do
        let some v := v? | throwError "{NegTableGen.showCmd}: evidence about a value for a request without one"
        let said ← mkAppM ``explain #[env, body, v, toExpr t]
        match ← read (Except Refused Finding) (pure said) "the explanation" with
        | .error r => pure (.error (.refused r))
        | .ok x => accepted said (← mkAppOptM ``Except.ok #[mkConst ``Refused, none, toExpr x]) ``explain_ok (.value x) t
    return (formOf c, answer)
  if a.isValue then
    let .certified c _ ← read (Status ValRule.libXV.Cert ValRule.libXV.Root) (mkAppM ``M65Reply.Reply.status #[shown]) "the answer" | return ("no evidence", .error (.why .noEvidence))
    evidence c
  else
    let status ← mkAppM ``M65Reply.Reply.status #[shown]
    let some ty ← NegFind.read? Cleap.Source.Ty (← whnf a.type).getAppArgs[1]! | throwError "{NegTableGen.showCmd}: the answer isn't read"
    let .absent c ← read (AnyStatus ValRule.libXV.Cert ValRule.libXV.Root (Cleap.Source.Val ty)) (pure status) "the answer" | return ("no evidence", .error (.why .noEvidence))
    evidence c

end Cleap.Bridge.M177Convert
