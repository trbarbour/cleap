import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegFindParts
import Cleap.Bridge.M177Adapt

/-!
# Cleap.Bridge.M177Client: queries whose tables answer by cases, and a command that converts the evidence (step M177, an experiment)

doc/TASK-LEAN-AFTER-1314.md M177; doc/reports/REPORT-M177.md. `#logic_m177 ans` takes the evidence out of the table's answer `ans` about one value, converts it, and lets Lean's kernel check the tree **on the answer's own query, input and value**. It
prints what the tree excludes. Where nothing is converted it says why. It is for the tests and isn't offered to users.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M177Client

/-! ## Queries -/

/-- A multiple of 5, or one more: `5x ≤ a ≤ 5x + 1`. The numbers 2, 3 and 4 are in a gap, between results. -/
@[logic] def gap : N :=
  let a : N := free; let x : N := free
  atom!(5 * x ≤ a) &> atom!(a ≤ 5 * x + 1) &> a
#logic_graph gap
#logic_neg_table gap rules [guardAtom, letFree, valueClash, guardsClash]

/-- A guard to share out: `3 ≤ x + y`, and the result is at least both. So it is at least 2. -/
@[logic] def least : N :=
  let a : N := free; let x : N := free; let y : N := free
  atom!(3 ≤ x + y) &> atom!(x ≤ a) &> atom!(y ≤ a) &> a
#logic_graph least
#logic_neg_table least rules [guardAtom, letFree, valueClash, guardsClash]

/-- **The sides of a gap by cases**: `1 ≤ x + y`. With an `x` the result is at most `2k`, and with a `y` it is at least `2k + 5`. So 1 to 4 above `2k` are no results. `x` and `y` are at most 1. -/
@[logic] def twoWays : N :=
  let k : N := free
  let a : N := free; let x : N := free; let y : N := free
  atom!(1 ≤ x + y) &> atom!(a + 9 * x ≤ 2 * k + 9) &> atom!(2 * k + 5 * y ≤ a) &> atom!(x ≤ 1) &> atom!(y ≤ 1) &> a
#logic_graph twoWays public k
#logic_neg_table twoWays rules [guardAtom, letFree, valueClash, guardsClash]

/-- As `least`, with two guards that play no part and one guard twice. -/
@[logic] def repeated : N :=
  let a : N := free; let x : N := free; let y : N := free
  atom!(x ≤ 9) &> atom!(3 ≤ x + y) &> atom!(x ≤ a) &> atom!(x ≤ a) &> atom!(3 ≤ x + y) &> atom!(y ≤ a) &> a
#logic_graph repeated
#logic_neg_table repeated rules [guardAtom, letFree, valueClash, guardsClash]

/-- Two guards to share out, one in the cases of the other: `k ≤ x + y` and `k ≤ u + v`, with `x + u ≤ a` and `y + v ≤ a`. So the result is at least `k`. -/
@[logic] def deep : N :=
  let k : N := free
  let a : N := free; let x : N := free; let y : N := free; let u : N := free; let v : N := free
  atom!(k ≤ x + y) &> atom!(k ≤ u + v) &> atom!(x + u ≤ a) &> atom!(y + v ≤ a) &> a
#logic_graph deep public k
#logic_neg_table deep rules [guardAtom, letFree, valueClash, guardsClash]

def runG : RunReport gap.ctx gap.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runL : RunReport least.ctx least.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport twoWays.ctx twoWays.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runR : RunReport repeated.ctx repeated.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runD : RunReport deep.ctx deep.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## The command -/

open Lean Meta Elab
open Cleap.Bridge.M177Tree
open Cleap.Bridge.AbsCases (numD)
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
    let some x ← NegFind.read? α (← e) | throwError "#logic_m177: {what} isn't read"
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
        let some v := v? | throwError "#logic_m177: evidence about a value for a request without one"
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
    let some ty ← NegFind.read? Cleap.Source.Ty (← whnf a.type).getAppArgs[1]! | throwError "#logic_m177: the answer isn't read"
    let .absent c ← read (AnyStatus ValRule.libXV.Cert ValRule.libXV.Root (Cleap.Source.Val ty)) (pure status) "the answer" | return ("no evidence", .error (.why .noEvidence))
    evidence c

/-! ## The words -/

def _root_.Cleap.Bridge.M177Tree.Why.text : Why → String
  | .noEvidence => "the table has no evidence against this value"
  | .absence => "an absence rule has no rows with multipliers"
  | .otherRule => "this rule goes over the numbers that give the value, so there is no climb to follow"
  | .value => "the result isn't an unknown, or one more or less, so the value has no rows"
  | .choice => "the evidence is for the alternatives of a choice, and each has its own guards"
  | .cycle => "a cycle among the guards may use rounded bounds, and no sum of rows does"
  | .malformed => "the nodes don't fit the guards"

def _root_.Cleap.Bridge.M177Tree.Refused.text : Refused → String
  | .unread => "the result isn't an unknown, or one more or less, so the value has no rows"
  | .wrong => "a leaf doesn't contradict itself"
  | .bothRows => "a leaf takes both rows of the value"

def sideText (value : Nat) : Joint → String
  | .every => "every result"
  | .upTo => s!"every result up to {value}"
  | .from => s!"every result from {value} on"
  | .only => s!"only {value}"

def assumedText (a : Assume) : String := if a.above then s!"unknown {a.unknown} ≥ {a.k + 1}" else s!"unknown {a.unknown} ≤ {a.k}"

def list (xs : List String) : String := if xs.isEmpty then "none" else ", ".intercalate xs

def Converted.text (form : String) (value : Nat) (c : Converted) : String :=
  let numbers (gs : List Nat) := list (gs.map (toString <| · + 1))
  let case (assumed : List Assume) (gs : List Nat) (rest : String) := s!"\n- if {list (assumed.map assumedText)}: guards {numbers gs}{rest}"
  let (scope, shown, cases) : String × List Nat × List String := match c.says with
    | .value x => (sideText value x.scope, x.shown.guards, x.cases.map fun (k : Case) => case k.assumed k.guards s!", excludes {sideText value (ofScope k.scope)}")
    | .nothing x => ("every result", x.shown, x.cases.map fun (k : List Assume × List Nat) => case k.1 k.2 "")
  s!"{form}, {c.nodes} nodes: {size c.tree} leaves, at most {depth c.tree} assumptions\nexcluded: {scope}, by guards {numbers shown}, whatever the others are{"".intercalate cases}"

open Lean Elab in
/-- `#logic_m177 ans`: the evidence of the table's answer `ans` as a tree of splits, and what it excludes. -/
elab "#logic_m177 " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask e `logic_m177
      let (form, r) ← convertAnswer a
      let value ← if a.isValue then do pure ((← NegFind.read? Nat (← mkAppM ``numD #[← mkAppM ``Request.v #[a.request]])).getD 0) else pure 0
      match r with
      | .ok c => logInfo (c.text form value)
      | .error (.why w) => logInfo s!"{form}: not converted: {w.text}"
      | .error (.refused r) => logInfo s!"{form}: converted, but {r.text}"
      | .error .kernel => throwError "#logic_m177: the kernel refuses the explanation"

end Cleap.Bridge.M177Client
