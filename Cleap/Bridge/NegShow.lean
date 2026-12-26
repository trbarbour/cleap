import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.M65Reply

/-!
# Cleap.Bridge.NegShow: what `#logic_neg_show` shows, read and confirmed as one record (step M65A)

doc/reports/REPORT-M65.md, section 6; doc/trace/M65A.md. `M65Reply.valueReply` and `anyReply` say what is displayed for an answer, as one record. The
command has three steps, and runs nothing of the search as a program:

1. **Reduce.** `normal` reduces that record in `Meta` until only constructors are left.
2. **Decode.** A pure function reads this literal (`FromExpr`), and the message is a function of the data.
3. **Confirm.** Lean's kernel checks one equation: the reply to the answer *is* this literal.

Nothing is shown without the third step, so no reader here is trusted for what the reply says. The step from the record to the words is, as it was before.

The equation leaves open whether another rule would have answered, where the message names none (`ValueValid.of_core`): the message doesn't speak of it.
-/

namespace Cleap.Bridge.NegTableGen

open Lean Meta Elab

/-! ## Parts that the readers of `NegTableGen` use too -/

/-- The command's name in its messages. -/
def showCmd : Name := .mkSimple "#logic_neg_show"

/-- The depth bound of the readers: far above any table (eleven roots) or certificate a
search returns in practice; exceeding it is reported as such, never as "does not reduce". -/
def readDepth : Nat := 100000

/-- The error of a reader that reached its depth bound. -/
def depthExceeded {α : Type} : MetaM α :=
  throwError m!"{showCmd}: the status is deeper than the reader's depth bound ({readDepth}); it was not read"

/-- A natural number read off a term, by reduction. -/
def readNat (e : Expr) : MetaM (Option Nat) := do
  let e ← withTransparency .all (whnf e)
  if let some k := e.rawNatLit? then return some k
  (evalNat e).run

/-- **The names of a body's operands, by position** (step M5.5, X8), innermost first: the private
unknowns, then the public inputs, as the source binds them; from the query's records, `[]` where the
answer's type names no generated query. -/
def operandNames (args : Array Expr) : MetaM (List String) := do
  for x in args do
    let some n := x.getAppFn.constName? | continue
    let .str q "negQuery" := n | continue
    unless (← getEnv).contains (q ++ `pubs) do return []
    let rs := (← Cleap.Bridge.GraphGen.readPubs q).map (·.pos)
    let names := (← Cleap.Bridge.GraphGen.leadingUnknowns q).toList.map (·.eraseMacroScopes)
    let pubs := names.zipIdx.filter fun (_, j) => j ∈ rs
    let privs := names.zipIdx.filter fun (_, j) => j ∉ rs
    return (privs.reverse ++ pubs.reverse).map fun (n, _) => toString n
  return []

/-- The text of a tree (step M9): its first nodes, and how many more there are. -/
def treeRowsText (names : List String) (total : Nat) (rs : List Cleap.Bridge.LeastPoint.Row) : String :=
  let more := if rs.length < total then [s!"  … and {total - rs.length} more nodes"] else []
  "\n".intercalate (rs.map (Cleap.Bridge.AnyWitness.rowText names) ++ more)

/-- A line's private numbers by name, innermost first: those it binds itself have no name in the source. -/
def lineNames (names : List String) (inner : Nat) : List String :=
  (List.range inner).reverse.map (fun i => s!"inner unknown {i + 1}") ++ names

open Cleap.Bridge.ValRule (LineCert) in
/-- One alternative's line of text: its certificate, or the reason read from the evidence. -/
def lineText (i : Nat) (p : List Bool) (names : List String) (c : LineCert) (reason : Option String)
    (es : List Cleap.Bridge.Diff.Edge) : String :=
  let why := match c, reason with
    | .guardsClash g us, _ => s!"no result, since guard {g} fails at private numbers {", ".intercalate (us.map toString)} and above, where the other guards allow nothing smaller"
    | .guardsCycle _ _, _ => s!"no result, since the guards contradict one another: {Cleap.Bridge.Diff.cycleText names es}"
    | .guardsTree ss, _ => s!"no result, since each way to share out what a guard lacks is refuted ({Cleap.Bridge.ValRule.treeText ss})"
    | .valueTree ss, _ => s!"with the value's equation, each way to share out what a guard lacks is refuted ({Cleap.Bridge.ValRule.treeText ss})"
    | _, some txt => txt.replace "\n" "\n  "
    | c, none => c.cert.leafText
  s!"  alternative {i} ({Cleap.Bridge.LineMember.pathText p}): {why}"

/-- **The recursion depth of the command's own evaluation** (step M6.4, X6). Reading a reply by
reduction goes one level deeper for each step of a rule's search, so a search over four guards passes
Lean's default (512) though it takes no longer. It goes deeper for each case left open too: 1,801 cases need between
7,000 and 8,000 (step M12, `gap` of `M12Client`). A larger depth set by the client is kept. -/
def showDepth : Nat := 16384

end Cleap.Bridge.NegTableGen

namespace Cleap.Bridge.NegShow

open Lean Meta Elab Command
open Cleap.Source (Ctx Ty Tm Val Rel)
open Cleap.Bridge.NegTable
open Cleap.Bridge.NegTableGen
open Cleap.Bridge.M65Reply
open Cleap.Bridge.ValRule (libXV Reason)
open Cleap.Bridge.Diff (Edge)
open Cleap.Bridge.LeastPoint (Row)
open Cleap.Bridge.AnyWitness (Why)
open Cleap.Bridge.LineMember
open Cleap.Bridge.AbsCases (RootX)
open KicsLean.Graph (CutEvent)

/-! ## Reduce -/

/-- **The normal form of a term of data**: constructors, number literals and strings only. It fails at the first part that reduces to something else, and
names it. The number bounds the depth. -/
def normal : Nat → Expr → MetaM Expr
  | 0, _ => depthExceeded
  | k + 1, e => withIncRecDepth do
    let r ← whnf e
    if r.isRawNatLit || r matches .lit (.strVal _) then return r
    if r.isAppOfArity ``Nat.succ 1 || r.isConstOf ``Nat.zero then
      let some n ← readNat r | throwError "a number that isn't closed: {r}"
      return mkRawNatLit n
    let some c ← isConstructorApp? r | throwError "it doesn't reduce to data: {r}"
    let args := r.getAppArgs
    let fields ← (args.extract c.numParams args.size).mapM (normal k)
    return mkAppN r.getAppFn (args.extract 0 c.numParams ++ fields)

/-! ## Decode -/

/-- What a term in normal form stands for. No reduction. -/
class FromExpr (α : Type) where
  /-- The number bounds the depth. -/
  from? : Nat → Expr → Option α

export FromExpr (from?)

instance : FromExpr Nat := ⟨fun _ e => e.rawNatLit?⟩
instance : FromExpr String := ⟨fun | _, .lit (.strVal s) => some s | _, _ => none⟩

/-- `args` after so many parameters, if `e` is this constructor with so many fields. -/
def fieldsOf (e : Expr) (c : Name) (params fields : Nat) : Option (Array Expr) :=
  if e.isAppOfArity c (params + fields) then some (e.getAppArgs.extract params (params + fields)) else none

/-- `decoder T`: an instance `FromExpr T` for an inductive type `T`, by its constructors. A type parameter needs an instance too. -/
syntax "decoder " ident* : command
macro_rules
  | `(decoder) => `(section end)

elab_rules : command
  | `(decoder $ts:ident*) => for t in ts do
    let n ← liftCoreM (realizeGlobalConstNoOverload t)
    let info ← liftCoreM (getConstInfoInduct n)
    let ps := (Array.range info.numParams).map fun i => mkIdent (.mkSimple s!"α{i}")
    let type ← `($(mkCIdent n) $ps*)
    let x := mkIdent `e
    let k := mkIdent `k
    let go := mkIdent (`Cleap.Bridge.NegShow.Decode ++ n)
    let mut body ← `(none)
    for c in info.ctors.reverse do
      let m := (← liftCoreM (getConstInfoCtor c)).numFields
      let hole ← `(_)
      let made ← (List.range m).foldlM (init := ← `(some (@$(mkCIdent c) $(Array.replicate info.numParams hole)*)))
        fun f i => `($f <*> from? $k (fs[$(quote i)]!))
      body ← `(if let some fs := fieldsOf $x $(quote c) $(quote info.numParams) $(quote m) then $made else $body)
    let bs ← ps.mapM fun p => `(bracketedBinder| {$p : Type})
    let is ← ps.mapM fun p => `(bracketedBinder| [FromExpr $p])
    elabCommand (← `(def $(mkIdent (`_root_ ++ go.getId)) $(bs ++ is)* : Nat → Expr → Option $type
      | 0, _ => none
      | $k + 1, $x =>
        letI : FromExpr $type := ⟨fun _ e => $(mkIdent go.getId) $k e⟩
        $body))
    elabCommand (← `(instance $(bs ++ is):bracketedBinder* : FromExpr $type := ⟨$(mkIdent go.getId)⟩))

decoder Bool Int List Option Prod Sum

decoder Ty Rel LeastPoint.Step SumFibre.End SumFibre.Piece AbsCases.CertX ValRule.LineCert ValRule.ValCert AbsCases.RootX ValRule.ValRoot Listing
instance : FromExpr ValRule.libXV.Root := inferInstanceAs (FromExpr (AbsCases.RootX ⊕ ValRule.ValRoot))
instance : FromExpr ValRule.libXV.Cert := inferInstanceAs (FromExpr (AbsCases.CertX ⊕ ValRule.ValCert))

/-- A value, of a type that is known. -/
def valFrom? : (a : Ty) → Expr → Option (Val a)
  | _, .const ``Val.bot _ | _, .app (.const ``Val.bot _) _ => some .bot
  | .bit, .const ``Val.zero _ => some .zero
  | .bit, .const ``Val.one _ => some .one
  | .nat, .const ``Val.nzero _ => some .nzero
  | .nat, .app (.const ``Val.succ _) e => .succ <$> valFrom? .nat e
  | .pair a b, .app (.app (.app (.app (.const ``Val.pair _) _) _) x) y => .pair <$> valFrom? a x <*> valFrom? b y
  | _, _ => none

instance {a : Ty} : FromExpr (Val a) := ⟨fun _ => valFrom? a⟩

decoder Gaps Status SelectionLaw Provenance AnyStatus ValRule.AtomAt ValRule.PieceAt

open ValRule (OutWhy) in
/-- A bound, of a type that is known. -/
def outWhy? (k : Nat) (c : Ty) (e : Expr) : Option (OutWhy c) :=
  if let some fs := fieldsOf e ``OutWhy.only 0 2 then .only <$> from? k fs[1]! else match c with
    | .nat =>
      if let some fs := fieldsOf e ``OutWhy.below 0 1 then .below <$> from? k fs[0]!
      else if let some fs := fieldsOf e ``OutWhy.grid 0 2 then .grid <$> from? k fs[0]! <*> from? k fs[1]!
      else none
    | _ => none


instance : FromExpr Reason := ⟨fun k e =>
  if let some fs := fieldsOf e ``Reason.noPreimage 0 2 then do let c ← from? k fs[0]!; .noPreimage <$> outWhy? k c fs[1]!
  else if let some fs := fieldsOf e ``Reason.preimageFails 0 4 then do
    let b : Ty ← from? k fs[0]!
    let u : Val b ← from? k fs[1]!
    .preimageFails u <$> from? k fs[2]! <*> from? k fs[3]!
  else if let some fs := fieldsOf e ``Reason.preimagesFail 0 3 then .preimagesFail <$> from? k fs[0]! <*> from? k fs[1]! <*> from? k fs[2]!
  else if let some fs := fieldsOf e ``Reason.valueClash 0 2 then .valueClash <$> from? k fs[0]! <*> from? k fs[1]!
  else none⟩

decoder Diff.Origin Diff.Edge LeastPoint.Row
decoder LeastPoint.Open ValueAnswer.Unread AnyWitness.Why KicsLean.Graph.CutCause KicsLean.Graph.CutEvent ValueDetail AnyDetail Reply

/-! ## The message -/


/-- The private unknowns' names, outermost first, as many as a tree's numbers. -/
def treeNames (ops : List String) : List Row → List String
  | .split _ _ _ _ us :: _ => (ops.take us.length).reverse
  | _ => []

/-- As the command writes them. -/
def cutsText (cs : List CutEvent) : String :=
  if cs.isEmpty then "none" else ", ".intercalate (cs.map renderCut)

/-- The alternatives' lines, with their certificates. -/
def linesText (ops : List String) (cs : List ValRule.LineCert) (ls : List (List Bool × Nat × Option Reason × List Edge)) : String :=
  "\n".intercalate ((ls.zip cs).zipIdx.map fun (((p, k, r, es), c), i) =>
    let names := lineNames ops k
    lineText (i + 1) p names c (r.map (·.render names)) es)

/-- The text of a detail, after a line break; nothing where there is none. `ops` are the operands' names, innermost first. -/
def valueDetailText (ops : List String) (st : Status libXV.Cert libXV.Root) : ValueDetail → String
  | .nothing => ""
  | .path i n p => s!"\nthe result is alternative {i} of {n} ({pathText p})"
  | .reason r => s!"\nreason: {r.render ops}"
  | .lines ls => match st with
    | .certified (.inr (.alternatives cs)) _ => s!"\nreason: each of the {cs.length} alternatives excludes it:\n{linesText ops cs ls}"
    | _ => ""
  | .cycle es => s!"\nreason: the guards contradict one another: {Diff.cycleText ops es}"
  | .tree rows => match st with
    | .certified (.inr (.guardsTree ss)) _ => s!"\nreason: every case is refuted:\n{treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .valueTree rows => match st with
    | .certified (.inr (.valueTree ss)) _ =>
      s!"\nreason: with the value for the result, every case is refuted:\n{treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .undecided i (some u) => s!"\nreason: alternative {i} is {u.render}"
  | .undecided i none => s!"\nreason: alternative {i} is undecided"
  | .unread u => s!"\nreason: {u.render}"

/-- The names for the numbers in a missing answer. -/
def whyNames (ops : List String) : Why → List String
  | .clash _ us => (ops.take us.length).reverse
  | .shared w _ => (ops.take (AnyWitness.openReached w).length).reverse
  | .cycle _ => ops.reverse
  | _ => []

def anyDetailText {a : Ty} (ops : List String) (st : AnyStatus libXV.Cert libXV.Root (Val a)) : AnyDetail → String
  | .nothing => ""
  | .cycles ls => match st with
    | .absent (.inr (.alternatives cs)) =>
      s!"\nreason: none of the {cs.length} alternatives has a result:\n{linesText ops cs (ls.map fun (p, k, es) => (p, k, none, es))}"
    | _ => ""
  | .cycle es => s!"\nreason: the guards contradict one another: {Diff.cycleText ops es}"
  | .tree rows => match st with
    | .absent (.inr (.guardsTree ss)) => s!"\nreason: every case is refuted:\n{treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .lineWhy i w => match w with
    | .clash .. | .cycle .. | .tree _ =>
      "\nreason: no result: on every alternative the guards clash; the rule alternatives, which certifies this, is not in the table"
    | w => s!"\nreason: alternative {i} is {w.render []}"
  | .why w => s!"\nreason: {w.render (whyNames ops w)}"

def leftOutLine : Option RootX → String
  | none => ""
  | some r => s!"\nbeside the table: {AnyWitness.leftOutText r.label}"

/-- **The message of `#logic_neg_show`**, from the record. -/
def valueText (ops : List String) (r : ValueReply) : String :=
  let privs := match r.status with
    | .hasResult _ us => (ops.take us.length).reverse
    | _ => []
  s!"{r.status.render libXV r.names privs}{valueDetailText ops r.status r.detail}{leftOutLine r.leftOut}\ncuts of the round, beside the outcome: {cutsText r.cuts}"

def anyText {a : Ty} (ops : List String) (r : AnyReply a) : String :=
  let privs := match r.status with
    | .hasResult _ (.generated (.leastNumbers us)) | .hasResult _ (.generated (.sharedNumbers us)) => (ops.take us.length).reverse
    | _ => match r.detail with
      | .why w => whyNames ops w
      | _ => []
  s!"{r.status.render libXV r.names valText privs}{anyDetailText ops r.status r.detail}{leftOutLine r.leftOut}\ncuts of the round, beside the outcome: {cutsText r.cuts}"

/-! ## The command -/

/-- **The statement for the kernel**: the reply to the answer is this literal. A record that names no rule left out doesn't say that there is none. -/
def statement (shown lit : Expr) : MetaM Expr := do
  let args := lit.getAppArgs
  if args.back!.isAppOf ``Option.some then mkEq shown lit else
    let fields ← [``Reply.round, ``Reply.names, ``Reply.cuts, ``Reply.status, ``Reply.detail].mapM fun f => mkAppM f #[shown]
    mkEq (mkAppN lit.getAppFn (args.extract 0 2 ++ fields ++ [args.back!])) lit

/-- The kernel's verdict on an equation by computation, under the limits of the options, as for any declaration. The environment isn't changed. -/
def confirms (stmt lit : Expr) : MetaM (Except MessageData Unit) := do
  let opts ← getOptions
  let decl := .thmDecl { name := `_logicNegShow, levelParams := [], type := stmt, value := ← mkEqRefl lit }
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk? with
  | .error x => return .error (x.toMessageData opts)
  | .ok _ => return .ok ()

/-- **The options of a read.** Smart unfolding is off: with it, a match inside `List.append` is tried with instances only, and the test for a cut doesn't
get through. -/
def options (o : Options) : Options :=
  smartUnfolding.set (maxRecDepth.set o (max (maxRecDepth.get o) showDepth)) false

/-- **The message for an answer**, read by reduction and confirmed by the kernel. -/
def answerText (e : Term) : TermElabM String := do
  let a ← Term.withoutErrToSorry do
    let a ← Term.elabTerm e none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars a
  -- The request's kind is the head of the answer's type (two types, step R3).
  let ty := (← instantiateMVars (← inferType a)).headBeta
  let isValue := ty.isAppOf ``Answer
  unless isValue || ty.isAppOf ``AnyAnswer do
    throwError m!"{showCmd}: `{a}` is not an answer (`Cleap.Bridge.NegTable.Answer` or `Cleap.Bridge.NegTable.AnyAnswer`): {ty}"
  -- The one way in which this fails is an answer over another library than the command's.
  let shown ← try mkAppM (if isValue then ``valueReply else ``anyReply) #[a]
    catch _ => throwError m!"{showCmd}: the table's roots do not reduce"
  let read (x : Expr) : MetaM Expr := withTransparency .all (normal readDepth x)
  let lit ← try read shown catch x => throwError m!"{showCmd}: the reply does not reduce to data: {x.toMessageData}"
  let unread {α : Type} : MetaM α := throwError m!"{showCmd}: the reply isn't of the form that is read: {lit}"
  let ops ← operandNames ty.getAppArgs
  let text ← if isValue then
      let some r := (from? readDepth lit : Option ValueReply) | unread
      pure (valueText ops r)
    else
      let some b := (from? readDepth (← read (← whnf ty).getAppArgs[1]!) : Option Ty) | unread
      let some r := (from? readDepth lit : Option (AnyReply b)) | unread
      pure (anyText ops r)
  match ← confirms (← statement shown lit) lit with
  | .ok _ => return text
  | .error x => throwError m!"{showCmd}: the kernel does not confirm the reply read by reduction: {x}"

end Cleap.Bridge.NegShow
