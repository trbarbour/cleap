import Text

/-!
# `#logic_neg_show` with one confirmation (step M65, private to this directory)

`m65_show e` shows for an answer `e` what `#logic_neg_show e` shows. It has three steps, and runs nothing of the search as a program:

1. **Reduce.** `normal` reduces `valueReply e` or `anyReply e` in `Meta` until only constructors are left. That is a literal of the record.
2. **Decode.** A pure function reads that literal (`FromExpr`), so that the message can be made.
3. **Confirm.** Lean's kernel checks one equation: the function's reply on `e` *is* that literal.

Where a step fails, `#logic_neg_show e` runs instead, unchanged. The environment is left as it was in each case.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply

namespace M65

open Cleap.Source (Ty Val Rel)

/-! ## Reduce -/

/-- **The normal form of a term of data**: constructors, number literals and strings only. It fails at the first part that reduces to something else, and
names it. -/
partial def normal (e : Expr) : MetaM Expr := withIncRecDepth do
  let r ← whnf e
  if r.isRawNatLit || r matches .lit (.strVal _) then return r
  if r.isAppOfArity ``Nat.succ 1 || r.isConstOf ``Nat.zero then
    let some n ← NegTableGen.readNat r | throwError "a number that isn't closed: {r}"
    return mkRawNatLit n
  let some c ← isConstructorApp? r | throwError "it doesn't reduce to data: {r}"
  let args := r.getAppArgs
  let fields ← (args.extract c.numParams args.size).mapM normal
  return mkAppN r.getAppFn (args.extract 0 c.numParams ++ fields)

/-! ## Decode -/

/-- What a term in normal form stands for. No reduction. -/
class FromExpr (α : Type) where
  from? : Expr → Option α

export FromExpr (from?)

instance : FromExpr Nat := ⟨Expr.rawNatLit?⟩
instance : FromExpr String := ⟨fun | .lit (.strVal s) => some s | _ => none⟩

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
    let go := mkIdent (`M65Decode ++ n)
    let mut body ← `(none)
    for c in info.ctors.reverse do
      let k := (← liftCoreM (getConstInfoCtor c)).numFields
      let hole ← `(_)
      let made ← (List.range k).foldlM (init := ← `(some (@$(mkCIdent c) $(Array.replicate info.numParams hole)*)))
        fun f i => `($f <*> from? (fs[$(quote i)]!))
      body ← `(if let some fs := fieldsOf $x $(quote c) $(quote info.numParams) $(quote k) then $made else $body)
    let bs ← ps.mapM fun p => `(bracketedBinder| {$p : Type})
    let is ← ps.mapM fun p => `(bracketedBinder| [FromExpr $p])
    elabCommand (← `(partial def $(mkIdent (`_root_ ++ go.getId)) $(bs ++ is)* ($x : Expr) : Option $type :=
      letI : FromExpr $type := ⟨$(mkIdent go.getId)⟩; $body))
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

instance {a : Ty} : FromExpr (Val a) := ⟨valFrom? a⟩

decoder Gaps Status SelectionLaw Provenance AnyStatus ValRule.AtomAt ValRule.PieceAt

open ValRule (OutWhy Reason) in
/-- A bound, of a type that is known. -/
def outWhy? (c : Ty) (e : Expr) : Option (OutWhy c) :=
  if let some fs := fieldsOf e ``OutWhy.only 0 2 then .only <$> from? fs[1]! else match c with
    | .nat =>
      if let some fs := fieldsOf e ``OutWhy.below 0 1 then .below <$> from? fs[0]!
      else if let some fs := fieldsOf e ``OutWhy.grid 0 2 then .grid <$> from? fs[0]! <*> from? fs[1]!
      else none
    | _ => none

open ValRule (Reason) in
instance : FromExpr Reason := ⟨fun e =>
  if let some fs := fieldsOf e ``Reason.noPreimage 0 2 then do let c ← from? fs[0]!; .noPreimage <$> outWhy? c fs[1]!
  else if let some fs := fieldsOf e ``Reason.preimageFails 0 4 then do
    let b : Ty ← from? fs[0]!
    let u : Val b ← from? fs[1]!
    .preimageFails u <$> from? fs[2]! <*> from? fs[3]!
  else if let some fs := fieldsOf e ``Reason.preimagesFail 0 3 then .preimagesFail <$> from? fs[0]! <*> from? fs[1]! <*> from? fs[2]!
  else if let some fs := fieldsOf e ``Reason.valueClash 0 2 then .valueClash <$> from? fs[0]! <*> from? fs[1]!
  else none⟩

decoder Diff.Origin Diff.Edge LeastPoint.Row
decoder LeastPoint.Open ValueAnswer.Unread AnyWitness.Why KicsLean.Graph.CutCause KicsLean.Graph.CutEvent ValueDetail AnyDetail Reply

/-! ## The command -/

/-- Microseconds of each step. -/
structure Times where
  elaborate : Nat := 0
  /-- The normal form of the record. -/
  read : Nat := 0
  /-- The record as data, and the message. -/
  decode : Nat := 0
  /-- The statement, and its proof without a check. -/
  state : Nat := 0
  kernel : Nat := 0

def Times.text (t : Times) : String := " ".intercalate ([t.elaborate, t.read, t.decode, t.state, t.kernel].map toString)

/-- The argument is a function, so that nothing of it runs before the clock does. -/
@[noinline] def clocked {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (act : Unit → m α) : m (α × Nat) := do
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  let x ← act ()
  let t1 ← (IO.monoNanosNow : BaseIO Nat)
  return (x, (t1 - t0) / 1000)

/-- What the kernel is asked.

* `exact`: the function's reply *is* this record.
* `core`: the same, but a record that names no rule left out doesn't say that there is none. Today's command doesn't confirm that either.
* `valid`: each part of the record is true. For the controls only. -/
inductive Way where
  | exact | core | valid
  deriving DecidableEq, Repr

/-- The kernel's verdict on a closed proposition with this proof, under the limits of the options, as for any declaration. The environment isn't changed. -/
def kernelAccepts (type value : Expr) : MetaM (Except MessageData Unit) := do
  let env ← getEnv
  let opts ← getOptions
  match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize (.thmDecl { name := `_m65, levelParams := [], type, value }) (← readThe Core.Context).cancelTk? with
  | .error x => return .error (x.toMessageData opts)
  | .ok made =>
    let axioms ← try setEnv made; collectAxioms `_m65 finally setEnv env
    unless axioms.all fun x => x == ``propext || x == ``Quot.sound do throwError "another axiom: {axioms}"
    return .ok ()

/-- **The statement for the kernel and its proof**, not checked yet. -/
partial def confirmation (way : Way) (a lit : Expr) (isValue : Bool) : MetaM (Expr × Expr) := do
  let named := match lit.getAppArgs.back! with | .app (.const ``Option.none _) _ => false | _ => true
  match way with
  | .core => if named then confirmation .exact a lit isValue else
    let shown ← mkAppM (if isValue then ``valueReply else ``anyReply) #[a]
    let fields ← [`round, `names, `cuts, `status, `detail].mapM fun f => mkAppM (``Reply ++ f) #[shown]
    return (← mkEq (mkAppN lit.getAppFn (lit.getAppArgs.extract 0 2 ++ fields ++ [lit.getAppArgs.back!])) lit, ← mkEqRefl lit)
  | .exact =>
    let shown ← mkAppM (if isValue then ``valueReply else ``anyReply) #[a]
    return (← mkEq shown lit, ← mkEqRefl lit)
  | .valid =>
    let p ← mkAppM (if isValue then ``ValueValid else ``AnyValid) #[a, lit]
    return (p, mkApp3 (mkConst ``of_decide_eq_true) p (← mkAppM (if isValue then ``valueDecides else ``anyDecides) #[a, lit]) (← mkEqRefl (mkConst ``true)))

/-- The parts of a refused record that aren't the displayed ones: each by an equation of its own. -/
def wrongParts (a lit : Expr) (isValue : Bool) : MetaM (List String) := do
  let shown ← mkAppM (if isValue then ``valueReply else ``anyReply) #[a]
  [`round, `names, `cuts, `status, `detail, `leftOut].filterMapM fun f => do
    let part (x : Expr) : MetaM Expr := mkAppM (``Reply ++ f) #[x]
    let (l, r) := (← part shown, ← part lit)
    return if (← kernelAccepts (← mkEq l r) (← mkEqRefl r)) matches .ok _ then none else some f.toString

/-- The record of an answer, for its type. -/
inductive AnyRecord where
  | value (r : ValueReply)
  | any (a : Ty) (r : AnyReply a)

def AnyRecord.text (ops : List String) : AnyRecord → String
  | .value r => valueText ops r
  | .any _ r => anyText ops r

/-- What came of a command. -/
inductive Result where
  | shown (text : String)
  /-- The record doesn't reduce to data, or not within the limits. -/
  | unread (why : MessageData)
  /-- The kernel refuses the record; the parts that are wrong. -/
  | refused (parts : List String) (why : MessageData)

/-- The answer, elaborated as `#logic_neg_show` does it. -/
def answer (e : Term) : TermElabM (Expr × Expr × Bool) := do
  let a ← Term.withoutErrToSorry do
    let a ← Term.elabTerm e none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars a
  let ty := (← instantiateMVars (← inferType a)).headBeta
  let isValue := ty.isAppOf ``Answer
  unless isValue || ty.isAppOf ``AnyAnswer do throwError "`{a}` is not an answer: {ty}"
  return (a, ty, isValue)

/-- **The options of a read.** The recursion depth is the one that `#logic_neg_show` gives itself. Smart unfolding is off: with it, a match inside `List.append` is
tried with instances only, and the test for a cut doesn't get through. So today's command can't read the cuts, and tries the four possible ones in the kernel. -/
def reading {m : Type → Type} {α : Type} [Monad m] [MonadWithOptions m] (act : m α) : m α :=
  withOptions (fun o => smartUnfolding.set (maxRecDepth.set o (max (maxRecDepth.get o) NegTableGen.showDepth)) false) act

/-- **The record**: its literal, and the data that this very literal stands for. -/
def readRecord (a : Expr) (isValue : Bool) : MetaM (Expr × Nat × AnyRecord × Nat) := do
  let shown ← mkAppM (if isValue then ``valueReply else ``anyReply) #[a]
  let (lit, t1) ← clocked fun _ => withTransparency .all (normal shown)
  let bad {α : Type} : MetaM α := throwError "the record isn't of the form that is read: {lit}"
  let (r, t2) ← clocked fun _ => do
    if isValue then
      let some r := (from? lit : Option ValueReply) | bad
      return .value r
    let ty ← withTransparency .all (normal (← whnf (← inferType a)).getAppArgs[1]!)
    let some b := (from? ty : Option Ty) | throwError "the result's type isn't read: {ty}"
    let some r := (from? lit : Option (AnyReply b)) | bad
    return .any b r
  return (lit, t1, r, t2)

/-- **One request**: reduce, decode, confirm. The environment is left as it was, whatever happens. -/
def execute (e : Term) (way : Way := .exact) : TermElabM (Result × Times) := reading do
  let ((a, ty, isValue), t1) ← clocked fun _ => answer e
  let ops ← NegTableGen.operandNames ty.getAppArgs
  let made : Except MessageData (Expr × Nat × AnyRecord × Nat) ← tryCatchRuntimeEx (return .ok (← readRecord a isValue)) fun x => return .error x.toMessageData
  match made with
  | .error why => return (.unread why, { elaborate := t1 })
  | .ok (lit, t2, r, t3) =>
    let (text, t3') ← clocked fun _ => return r.text ops
    let ((p, h), t4) ← clocked fun _ => confirmation way a lit isValue
    let (verdict, t5) ← clocked fun _ => kernelAccepts p h
    let times : Times := ⟨t1, t2, t3 + t3', t4, t5⟩
    match verdict with
    | .ok _ => return (.shown text, times)
    | .error why => return (.refused (← wrongParts a lit isValue) why, times)

/-- **What is shown.** Where nothing is confirmed, today's command answers. -/
def report (e : Term) : Result → CommandElabM Unit
  | .shown text => logInfo text
  | .unread why => do logInfo m!"the reply isn't read as one record: {why}"; elabCommand (← `(#logic_neg_show $e))
  | .refused parts _ => do logWarning m!"the kernel refuses the record: {", ".intercalate parts}"; elabCommand (← `(#logic_neg_show $e))

syntax "m65_show " term : command

@[command_elab «commandM65_show_»] def elabM65Show : CommandElab := fun stx => do report ⟨stx[1]⟩ (← liftTermElabM (execute ⟨stx[1]⟩)).1

end M65
