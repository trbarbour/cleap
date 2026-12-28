import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.M128Verdict
import Cleap.Bridge.NegEvidence
import Cleap.Bridge.NegSettled

/-!
# Cleap.Bridge.NegShow: what `#logic_neg_show` shows, read and confirmed as one record (step M81A)

doc/reports/REPORT-M81.md, section 6; doc/trace/M81A.md. `M65Reply.valueReply` and `anyReply` say what is displayed for an answer, as one record. The
command has four steps, and runs nothing of the search as a program. Where the request writes every input as a number, a proof takes the place of the reply's test that they are total, in all four (`Asked.settle?`,
step M103):

1. **Reduce.** `normal` reduces that record in `Meta` until only constructors are left, all but its last part, the rule left out.
2. **Decode.** A pure function reads this literal (`FromExpr`), and the message is a function of the data.
3. **Seek.** Where a rule beside the table might have answered, `NegEvidence` finds evidence that none does. If one does, the whole record is read, with that rule.
4. **Confirm.** Lean's kernel checks that the reply to the answer *is* this literal: by an equation for the first parts and by the evidence for the last
   (`M81Shown.value_exact`), or by one equation for the whole.

Nothing is shown without the fourth step, so no reader and no finder here is trusted for what the reply says. The step from the record to the words is, as it was before.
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
open Cleap.Bridge.M81Shown (Evidence)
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
local syntax "decoder " ident* : command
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

deriving instance ToExpr for Evidence

/-- An equation or claim for the kernel, with its proof. -/
structure Claim where
  statement : Expr
  proof : Expr

/-- **The reply is this literal**, by computation. -/
def wholeClaim (shown lit : Expr) : MetaM Claim :=
  return { statement := ← mkEq shown lit, proof := ← mkEqRefl lit }

/-- The reply with no rule left out, whatever it names. -/
def coreOf (shown : Expr) : MetaM Expr := do
  let reply ← whnfR (← inferType shown)
  let fields ← [``Reply.round, ``Reply.names, ``Reply.cuts, ``Reply.status, ``Reply.detail].mapM fun f => mkAppM f #[shown]
  return mkAppN (mkConst ``Reply.mk) (reply.getAppArgs ++ fields ++ [mkApp (mkConst ``Option.none [0]) (mkConst ``RootX)])

/-- An answer, taken apart: its term, whether a value is requested, and what its type names. -/
structure Asked where
  answer : Expr
  isValue : Bool
  type : Expr
  query : Expr
  table : Expr
  request : Expr

def Asked.shown (a : Asked) : MetaM Expr := mkAppM (if a.isValue then ``valueReply else ``anyReply) #[a.answer]
def Asked.env (a : Asked) : MetaM Expr := do mkAppM ``Inp.env #[← mkAppM (if a.isValue then ``Request.input else ``AnyRequest.input) #[a.request]]
def Asked.body (a : Asked) : MetaM Expr := mkAppM ``NegQuery.body #[a.query]

/-- **The same claim from the first parts and evidence** that no rule is left out (`M81Shown.value_exact`, `any_exact`). -/
def evidenceClaim (a : Asked) (shown lit : Expr) (w : Evidence) : MetaM Claim := do
  let core ← coreOf shown
  let args := lit.getAppArgs
  let (status, detail) := (args[args.size - 3]!, args[args.size - 2]!)
  let rest ← if a.isValue then mkAppM ``M81Shown.valueRest #[a.table, a.query, a.request, status, toExpr w]
    else mkAppM ``M81Shown.anyRest #[a.table, a.query, a.request, status, detail, toExpr w]
  let yes := mkConst ``true
  let equation ← mkExpectedTypeHint (← mkEqRefl lit) (← mkEq core lit)
  let absent ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq rest yes)
  let thm ← mkConstWithFreshMVarLevels (if a.isValue then ``M81Shown.value_exact else ``M81Shown.any_exact)
  let (vars, _, concl) ← forallMetaTelescopeReducing (← inferType thm)
  let statement ← mkEq shown lit
  let n := vars.size
  let other := m!"{showCmd}: the theorem isn't about this answer"
  unless ← isDefEq concl statement do throwError other
  let evidence := vars[n - 3]!
  unless ← isDefEq evidence (toExpr w) do throwError other
  vars[n - 2]!.mvarId!.assign equation
  vars[n - 1]!.mvarId!.assign absent
  return { statement, proof := ← instantiateMVars (mkAppN thm vars) }

/-! ### Inputs written as numbers (step M103) -/

/-- The proof that all values of an environment are total, where each is written `Val.ofNat n`, whatever `n` is. Definitions are unfolded up to there, and no number is counted. -/
def writtenTotal? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, ρ => do
    let ρ ← whnfHeadPred ρ fun e => return !(e.isAppOf ``Cleap.Source.Env.cons || e.isAppOf ``Cleap.Source.Env.nil)
    if ρ.isAppOfArity ``Cleap.Source.Env.nil 0 then return some (mkConst ``NegSettled.written_nil)
    unless ρ.isAppOfArity ``Cleap.Source.Env.cons 4 do return none
    let some v ← whnfUntil ρ.appFn!.appArg! ``Cleap.Source.Val.ofNat | return none
    let some rest ← writtenTotal? fuel ρ.appArg! | return none
    return some (← mkAppM ``NegSettled.written #[v.appArg!, rest])

/-- **The answer without its test for total inputs**, and the proof that it is the same answer. `none` where an input isn't written as a number: then the test stays. -/
def Asked.settle? (a : Asked) : MetaM (Option (Expr × Expr)) := do
  let some total ← writtenTotal? readDepth (← a.env) | return none
  let some reply ← whnfUntil a.answer ``replyG | return none
  let (vars, _, concl) ← forallMetaTelescopeReducing (← inferType (mkConst ``NegSettled.settled_eq))
  let some (_, lhs, rhs) := concl.eq? | return none
  unless ← isDefEq lhs reply do return none
  vars[vars.size - 3]!.mvarId!.assign (← mkAppOptM ``Iff.mpr #[none, none, ← mkAppOptM ``Inp.total_iff #[none, reply.getArg! 3], total])
  return some (← instantiateMVars rhs, ← instantiateMVars (mkAppN (mkConst ``NegSettled.settled_eq) vars))

/-- **The same claim about the user's own answer**: `own` is what it displays, and `same` says that the answer of the claim is the same. -/
def Claim.about (c : Claim) (own same : Expr) : MetaM Claim :=
  return { statement := ← mkEq own c.statement.appArg!, proof := ← mkEqTrans (← mkCongrArg own.appFn! same) c.proof }

/-- **Why the kernel didn't confirm a claim.** Only the first of these says anything about the claim.

`μ` is `MessageData`. As in `M128Verdict.Verdict`, a parameter keeps the theorems that Lean makes for the type free of the axiom of choice, which `MessageData` needs. -/
inductive Unconfirmed (μ : Type) where
  | refused (why : μ)
  /-- The check wasn't finished, so nothing is decided. -/
  | stopped (limit : M128Verdict.Limit) (why : μ)

instance : ToMessageData (Unconfirmed MessageData) := ⟨fun | .refused m | .stopped _ m => m⟩

/-- How a kernel check ended that didn't accept. -/
inductive Ending where
  | interrupted
  | stopped (limit : M128Verdict.Limit)
  | refused

/-- **By the kernel's constructor, never by text.** Every constructor that isn't an interruption or one of the three limits is a refusal. -/
def Ending.of : Kernel.Exception → Ending
  | .interrupted => .interrupted
  | .deepRecursion => .stopped .depth
  | .deterministicTimeout => .stopped .heartbeats
  | .excessiveMemory => .stopped .memory
  | _ => .refused

/-- An interruption is thrown on. -/
def Unconfirmed.of (x : Kernel.Exception) : MetaM (Unconfirmed MessageData) := do
  let why := x.toMessageData (← getOptions)
  match Ending.of x with
  | .interrupted => throwInterruptException
  | .stopped l => return .stopped l why
  | .refused => return .refused why

/-- The option that raises a limit of the kernel. -/
def remedy? : M128Verdict.Limit → Option String
  | .heartbeats => some "`set_option maxHeartbeats <num>`"
  | .depth => some "`set_option maxRecDepth <num>`"
  | .memory => none

/-- The error where the kernel hasn't confirmed what is about to be shown. **A check that stopped is undecided**, and no refusal. -/
def Unconfirmed.text : Unconfirmed MessageData → MessageData
  | .refused why => m!"{showCmd}: the kernel does not confirm the reply read by reduction: {why}"
  | .stopped l _ =>
    let more := ((remedy? l).map fun o => s!"\nUse {o} to raise it.").getD ""
    m!"{showCmd}: undecided: the kernel's check of the reply read by reduction stopped at {l.text}{more}"

/-- The kernel's verdict on a claim, under the limits of the options, as for any declaration. The environment isn't changed. An interruption is thrown on. -/
def confirms (c : Claim) : MetaM (Except (Unconfirmed MessageData) Unit) := do
  let opts ← getOptions
  let decl := .thmDecl { name := `_logicNegShow, levelParams := [], type := c.statement, value := c.proof }
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk? with
  | .error x => return .error (← Unconfirmed.of x)
  | .ok _ => return .ok ()

/-- **The options of a read.** Smart unfolding is off: with it, a match inside `List.append` is tried with instances only, and the test for a cut doesn't
get through. -/
def options (o : Options) : Options :=
  smartUnfolding.set (maxRecDepth.set o (max (maxRecDepth.get o) showDepth)) false

/-- What `leftOut?` does with a body, as far as that is cheap to know. -/
inductive Look where
  /-- More than four private numbers or eight constraints: it looks at no rule. -/
  | beyond
  /-- The rule for parities, the first of the two that it tries, would have answered beside the table. -/
  | parity
  /-- The rule for sums decides. -/
  | sums
  deriving DecidableEq

def look {Γ : Ctx} {c : Ty} (names : List libXV.Root) (ρ : Cleap.Source.Env Γ) (e : Tm Γ c) : Look :=
  let s := LeastPoint.system (SumFibre.numIx ρ) 0 e
  if s.1 ≤ 4 ∧ s.2.length ≤ 8 then
    if !names.contains (.inl .parity) && (AbsCases.findAtXS true AbsCases.pairProposer [] .parity ρ e).isSome then .parity else .sums
  else .beyond

decoder AbsCases.Row

/-- **Evidence that no rule is left out**, or `none` where one seems to be. The rows are read by reduction, and only where `leftOut?` looks at the rules. -/
def seek (a : Asked) : MetaM (Option Evidence) := do
  let (env, body) := (← a.env, ← a.body)
  let seen ← withTransparency .all (whnf (← mkAppM ``look #[← mkAppM ``Table.names #[a.table], env, body]))
  if seen.isConstOf ``Look.beyond then return some (.fractions [])
  if seen.isConstOf ``Look.parity then return none
  let rows ← withTransparency .all (normal readDepth (← mkAppM ``M19Cert.guardRows #[env, body]))
  let some (some (n, rows)) := (from? readDepth rows : Option (Option (Nat × List AbsCases.Row))) | return some .run
  return NegEvidence.propose n rows

/-- A record that was read. -/
inductive Record where
  | value (r : ValueReply)
  | any {a : Ty} (r : AnyReply a)

/-- Whether a rule left out is looked for beside this record's status. -/
def Record.looks : Record → Bool
  | .value r => openValue r.status
  | .any r => openAny r.status r.detail

def Record.text (ops : List String) : Record → String
  | .value r => valueText ops r
  | .any r => anyText ops r

/-- Elaborate an answer and take it apart. `cmd` is the command that a refusal names. -/
def ask (e : Term) (cmd : Name := showCmd) : TermElabM Asked := do
  let a ← Term.withoutErrToSorry do
    let a ← Term.elabTerm e none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars a
  -- The request's kind is the head of the answer's type (two types, step R3).
  let ty := (← instantiateMVars (← inferType a)).headBeta
  let isValue := ty.isAppOf ``Answer
  unless isValue || ty.isAppOf ``AnyAnswer do
    throwError m!"{cmd}: `{a}` is not an answer (`Cleap.Bridge.NegTable.Answer` or `Cleap.Bridge.NegTable.AnyAnswer`): {ty}"
  let args := ty.getAppArgs
  return { answer := a, isValue, type := ty, query := args[4]!, table := args[5]!, request := args[6]! }

/-- **What the table replies**, read by reduction and confirmed by the kernel: from the answer itself, or from a settled one with the proof that it is the same. -/
def Asked.record (asked : Asked) (settled : Option (Expr × Expr)) : MetaM Record := do
  let isValue := asked.isValue
  -- The one way in which this fails is an answer over another library than the command's.
  let own ← try asked.shown catch _ => throwError m!"{showCmd}: the table's roots do not reduce"
  let shown := match settled with
    | some (reply, _) => mkApp own.appFn! reply
    | none => own
  let about (c : Claim) : MetaM Claim := match settled with
    | some (_, same) => c.about own same
    | none => return c
  let reduced (x : Expr) : MetaM Expr := withTransparency .all (normal readDepth x)
  let read (x : Expr) : MetaM (Expr × Record) := do
    let lit ← try reduced x catch x => throwError m!"{showCmd}: the reply does not reduce to data: {x.toMessageData}"
    let unread {α : Type} : MetaM α := throwError m!"{showCmd}: the reply isn't of the form that is read: {lit}"
    if isValue then
      let some r := (from? readDepth lit : Option ValueReply) | unread
      return (lit, .value r)
    let some b := (from? readDepth (← reduced (← whnf asked.type).getAppArgs[1]!) : Option Ty) | unread
    let some r := (from? readDepth lit : Option (AnyReply b)) | unread
    return (lit, .any r)
  let (lit, r) ← read (← coreOf shown)
  -- Evidence that can't be found, for whatever reason, leaves the whole record.
  if let some w ← if r.looks then tryCatchRuntimeEx (seek asked) fun _ => pure none else pure (some (.fractions [])) then
    if (← confirms (← about (← evidenceClaim asked shown lit w))) matches .ok _ then return r
  -- A rule is left out, or the evidence isn't accepted: the whole record says which.
  let (lit, r) ← read shown
  match ← confirms (← about (← wholeClaim shown lit)) with
  | .ok _ => return r
  | .error x => throwError x.text

/-- The message for an answer. **The names are read first** (step M146): the kernel's check may use up the heartbeats, and then nothing more can be read. -/
def Asked.text (asked : Asked) (settled : Option (Expr × Expr)) : MetaM String := do
  let ops ← operandNames asked.type.getAppArgs
  return (← asked.record settled).text ops

/-- What the command shows. An answer that can't be settled, for whatever reason, is read with its test. -/
def answerText (e : Term) : TermElabM String := do
  let asked ← ask e
  asked.text (← tryCatchRuntimeEx asked.settle? fun _ => return none)

end Cleap.Bridge.NegShow
