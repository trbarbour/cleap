import Cleap.Placeholders
import Cleap.Meta.Connect
library_module generator

/-!
# Cleap.Meta.CaseTree: recovering case trees, and the lifter's state (D8)

Metaprogram module (exempt from the text check by name).

The lifter reads the *pre-definition* Lean keeps for structural recursion
(`Structural.eqnInfoExt`: the body with matchers and direct recursive calls, before `brecOn`
compilation), or the definition's value when it is not recursive, and recovers the case tree
of every matcher by unfolding it to its `casesOn` applications (D8, REPORT-3x finding 7).

**Sharing (D27, TASK-3y Y1).** Unfolding a matcher substitutes its alternatives and
discriminants into its body. Those are the only redexes this module reduces, and only when the
arguments are variables or constructors (`betaVarsWith`): the administrative lambdas that matcher
elaboration introduced. A source redex such as `(fun x => add x x) coin` is never reduced here;
the lifter binds it (`Lift`). An expression discriminant (`match f x with …`) becomes a local
that the lifter binds once with `let`, rather than an expression substituted back into every
branch that mentions it.
-/

open Lean Elab Command Meta

namespace Cleap.Meta

/-! ## State -/

/-- A recovered case tree (D8). Nodes carry an id, so that a planned flattening can refer to
one node even when two nodes case on the same local. -/
inductive CaseTree where
  /-- `casesOn x`: one branch per constructor, with the constructor's field locals. -/
  | node (id : Nat) (x : Expr) (ind : Name) (branches : Array (Name × Array Expr × CaseTree))
  /-- A right-hand side. -/
  | leaf (e : Expr)
  /-- `let x := e; t` for an expression discriminant `x ↦ e` (recorded in `exprDiscrs`): the
  discriminant is evaluated once, where its `match` is (D27). -/
  | bindDiscr (x : Expr) (t : CaseTree)
  deriving Inhabited

mutual
/-- Reduces head redexes whose arguments are variables, types or constructor constants: the
administrative lambdas of matcher elaboration (alternatives applied to their fields, `fun _ =>
rhs` applied to `()`). A redex with any other argument, including a constant such as `coin`, is
a source redex and is left for the lifter, which binds it (D27: "never beta-reduce a source
redex"). `isCtor` decides which constants are constructors. -/
partial def betaVarsWith (isCtor : Name → Bool) (e : Expr) : Expr :=
  (betaVarsMerging isCtor e).1

/-- `betaVarsWith`, with the merges it makes (step P20, R6: origins are read before beta reduction):
each binder it removes, by name, with the local substituted for it if it was one. -/
partial def betaVarsMerging (isCtor : Name → Bool) (e : Expr)
    (removed : Array (Name × Option FVarId) := #[]) : Expr × Array (Name × Option FVarId) :=
  match e.getAppFn.consumeMData with
  | .lam n _ b _ =>
    let args := e.getAppArgs
    match args[0]? with
    | some a =>
      let a' := a.consumeMData
      let atomic := a'.isFVar || a'.isSort || (a'.isConst && (isCtor a'.constName! || a'.constName! == ``Unit.unit))
      if atomic then
        betaVarsMerging isCtor (mkAppN (b.instantiate1 a) args[1:]) (removed.push (n, a'.fvarId?))
      else (e, removed)
    | none => (e, removed)
  | _ => (e, removed)
end

/-- One generated function: a group member, a flattened auxiliary or a matcher. -/
structure LUnit where
  /-- Base name; the unit declares `name.G` and `name.L`. -/
  name : Name
  /-- The structural argument (a local). -/
  struct : Expr
  /-- Other arguments, in order (locals), without the structural argument. -/
  params : Array Expr
  /-- For a group member: where the structural argument goes among `params` in the original
  order, so that `L` takes the original order. Auxiliaries and matchers take it last. -/
  structPos : Nat
  /-- The tree, rooted at a node on `struct`. -/
  tree : CaseTree
  /-- Suspended recursive calls on a sibling (D3, TASK-3y Y4): each pairs a parameter of the
  unit (a local of type `Unit → R`, also listed in `params`) with the call the caller suspends
  into it. -/
  susp : Array (Expr × Expr) := #[]
  /-- The original result type. -/
  resTy : Expr
  deriving Inhabited

/-- The original functions of a group. -/
structure Member where
  source : Name
  /-- The public base name (`f` for `f.G`, `f.L`). -/
  unitName : Name
  /-- Index of the structural argument among the value parameters. -/
  structPos : Nat
  /-- Number of value parameters (after the type parameters). -/
  arity : Nat
  /-- Number of leading type parameters. -/
  numTypeParams : Nat
  /-- Number of leading binders of the source value (its first group of lambdas). -/
  groupArity : Nat
  deriving Inhabited

/-- A mutual group of units, generated together. -/
structure LGroup where
  members : Array Member
  units : Array LUnit
  /-- Closure locals shared by every unit of a matcher group. -/
  closures : Array Expr
  supply : Bool
  deriving Inhabited

/-- What a site of a lifted definition is to its typing context (step N1): the ID of a program
choice, the ID of a logic variable with a type code, or the supply of a call, whose IDs the callee's
context describes. Sites of guards (`=:=`, `atom!`) decide nothing and are not recorded. -/
inductive SiteKind where
  | branch
  /-- `KicsLean.Site.data s`, with `s` the syntax of a `KicsLean.TypeCode`. -/
  | data (s : TSyntax `term)
  /-- A call of a unit lifted in the same run: its sites are numbered with this run's. -/
  | callSelf
  /-- A call of another lifted definition, whose context function is the given name. -/
  | callExt (ctxR : Name)
  deriving Inhabited

/-- **Which call returned a function (step P22.1, R1)**: the declaration whose body the call is
written in, and its structural place there before any reduction, as step V22 numbers places
(`Cleap.Bridge.V22Calls.Place`: argument positions, `0` and `1` for the value and the body of a `let`,
`0` under a `fun`; supply aliases substituted, `PairGen.zetaSupplies`). While a group is being lifted
the call is known by the `mark` the lifter wrote around it in the generated syntax (`callMark`), which
`Lift.placeCalls` turns into its place. `unplaced`: the record names the callee only (the test option
`eraseOrigins`, or a mark that wasn't found at one place), and the validator then compares only
that. -/
inductive CallOcc where
  | mark (k : Nat)
  | at (body : Name) (place : List Nat)
  | unplaced
  deriving Inhabited, BEq, Repr

/-- **What a function value with no name of its own is, as the lifter records it (step V19.2,
doc/TASK-V19.md J2–J5).** The record-side mirror of `Cleap.Bridge.Regions.FnBase` (this module
cannot depend on the bridge; `Cleap.Meta.PairGen.fnBaseOf` maps it totally): a lifted lambda of
the unit, numbered as the reader numbers it (J2); the function a lifted function returns past its
lambda group, by the function's lift (`f.L`, J4) and the call that returned it (step P22.1); one that a
lifted function returns unchanged, `arrow` of `arg`'s arrows consumed (P22 R3: it keeps the origin it
had, and no call is named); a function-valued parameter, by binder name; a
pattern-bound function value, by the lifted body's binder name, valid only under a contract
supplied at the use (J5); a choice between two of these at its identifier digit (J3). -/
inductive FnBaseRec where
  | lam (i : Nat)
  | ret (lift : Name) (call : CallOcc)
  | fwd (lift : Name) (arrow : Nat) (arg : FnBaseRec)
  | param (k : String)
  | contract (binder : String)
  | choice (site : Nat) (a b : FnBaseRec)
  deriving Inhabited, BEq, Repr

/-- A function value at one of its arrows (step V19.2): the mirror of `Cleap.Bridge.Regions.FnRef`.
Applying a value of reference `r` to `n` more arguments gives a value of reference
`{ r with arrow := r.arrow + n }`. -/
structure FnRefRec where
  base : FnBaseRec
  arrow : Nat
  deriving Inhabited, BEq, Repr

/-- The reference after `n` more arguments. -/
def FnRefRec.after (r : FnRefRec) (n : Nat) : FnRefRec := { r with arrow := r.arrow + n }

/-- The function a reference denotes, whatever calls returned it unchanged (step P22.1, R3): its origin,
and how many of its own arrows are consumed. -/
def FnRefRec.origin (r : FnRefRec) : FnRefRec := go r.base r.arrow
where
  go : FnBaseRec → Nat → FnRefRec
    | .fwd _ i a, j => go a (i + j)
    | b, j => { base := b, arrow := j }

/-- Rewrites the calls a function value names. -/
def FnBaseRec.mapCalls (f : CallOcc → CallOcc) : FnBaseRec → FnBaseRec
  | .ret l c => .ret l (f c)
  | .fwd l i a => .fwd l i (a.mapCalls f)
  | .choice n a b => .choice n (a.mapCalls f) (b.mapCalls f)
  | b => b

/-- The calls a function value names. -/
def FnBaseRec.calls : FnBaseRec → List CallOcc
  | .ret _ c => [c]
  | .fwd _ _ a => a.calls
  | .choice _ a b => a.calls ++ b.calls
  | _ => []

/-- Whether a function value is, or is chosen from, what a call returned. -/
def FnBaseRec.returned : FnBaseRec → Bool
  | .ret .. | .fwd .. => true
  | .choice _ a b => a.returned || b.returned
  | _ => false

/-- What one sub-supply use of a lifted body is, as the lifter knows it when it allocates the site
(step V16.3, doc/TASK-V16.md T3). Read by `#logic_summary`, which turns it into a summary
(`Cleap.Bridge.Regions.Summary`); nothing here depends on the bridge. -/
inductive UseRec where
  /-- `idAt n s`: a choice's ID or a logic variable's (a local allocation). -/
  | alloc
  /-- `site n s` handed to a unit of the group being lifted (its `G`). -/
  | callUnit (unit : Name)
  /-- `site n s` handed to another lifted function (its `L`). -/
  | callLift (lift : Name)
  /-- `site n s` handed to a supply primitive of the runtime (`KicsLean.unify`, `KicsLean.linAtom`). -/
  | prim (fn : Name)
  /-- `site n s` handed to a function-valued parameter of the unit, by its binder name. -/
  | applyParam (name : String)
  /-- `site n s` handed to a function value with no name of its own, which the lifter could name
  from the body (step V19.2): a let-bound lambda, a function a call returns, a choice between
  functions, a parameter's later arrow. -/
  | applyFn (r : FnRefRec)
  /-- `site n s` handed to a function value the lifter cannot name from the body (step V19.2, J5):
  a pattern-bound function value, by the source binder's name, or any other function-valued
  expression (`none`). The validator has no record for such a body unless a contract is supplied
  at the use. -/
  | applyUnknown (binder : Option Name)
  /-- The whole supply handed to a flattened auxiliary unit of the group (`aux.G … s …`). -/
  | aux (unit : Name)
  deriving Inhabited, BEq, Repr

/-- One recorded use (step V16.3): the unit whose body holds it, the lifted lambda it is in
(`none`: the unit's own body, sites at the unit's supply; `some i`: lambda `i`, sites at the
lambda's own supply, D27), its site digit (`none` for a use of the whole supply), what it is, and
the binding whose value it is in (V16.5, T7: a `let` or a redex binder, by its source name). -/
structure SiteRec where
  unit : Name
  lam : Option Nat
  digit : Option Nat
  kind : UseRec
  origin : Option Name
  deriving Inhabited, BEq, Repr

/-- Where a function value the lifter builds takes its supply from (step V17.3, doc/TASK-V17.md
R5): `perApplication` when the value is a function of a supply, so each application hands it a
fresh one (D27: a lifted lambda, an under-applied call); `captured` when the value closes over a
sub-supply fixed where it is built. The lifter builds no value of the second kind today; the
constructor names what a hand-written level does (V15's `hoLevel`). Not used for ordinary captured
data, which can carry a shared choice. -/
inductive LamSupply where
  | perApplication
  | captured
  deriving Inhabited, BEq, Repr

/-- What one run of the lifter recorded for summaries (step V16.3): its units that take a supply,
the lifted lambdas of each unit, and every sub-supply use; for each lifted lambda, where it takes
its supply from (step V17.3), recorded where the value is built. `consumers` (step V18.1,
doc/TASK-V18.md R1) are the units this run generated that receive closures and run at most one of
them per path (D3): a match site's closure matcher (`f.M<k>`) and a flattened auxiliary
(`f.A<k>`), whose closures are suspended leaves. The record-guided validator reads a closure handed
to one of them as consumed once per path, as it reads one handed to a Lean matcher. -/
structure LiftSummary where
  units : Array Name := #[]
  lams : Array (Nat × Name) := #[]
  sites : Array SiteRec := #[]
  lamSupply : Array (Nat × LamSupply) := #[]
  consumers : Array Name := #[]
  /-- The units that return one of their parameters (step P22.1, R3): the unit, the parameter's position
  among the source's leading binders (type parameters included), and how many of its arrows are
  consumed. Only what the lifter sees in a body with no match. -/
  forwards : Array (Name × Nat × Nat) := #[]
  deriving Inhabited, BEq, Repr

/-- Rewrites the calls that a run's records name (step P22.1). -/
def LiftSummary.mapCalls (f : CallOcc → CallOcc) (s : LiftSummary) : LiftSummary :=
  { s with sites := s.sites.map fun r => match r.kind with
      | .applyFn v => { r with kind := .applyFn { v with base := v.base.mapCalls f } }
      | _ => r }

/-- The calls that a run's records name (step P22.1). -/
def LiftSummary.calls (s : LiftSummary) : Array CallOcc :=
  s.sites.flatMap fun r => match r.kind with
    | .applyFn v => v.base.calls.toArray
    | _ => #[]

namespace PairGen

/-- Whether a binding of type `t` and value `v` is substituted by `zetaSupplies`: its type is
`Supply` or its unfolding `List Nat`, its value is a `site` application, or its value is a
variable (an alias, whose substitution duplicates nothing). -/
def isSupplyAlias (t v : Expr) : Bool :=
  t.isConstOf ``KicsLean.Supply || t == mkApp (mkConst ``List [0]) (mkConst ``Nat) ||
    v.isAppOf ``Cleap.Supply.site || v.isFVar

/-- Substitutes each `let`/`have`-bound supply (`isSupplyAlias`: a binding of type `Supply` or
`List Nat`, whose value is a `site` application, or a variable alias) into its body, keeping every
other binding: a supply alias must not hide that two calls receive one supply, and substituting a
supply duplicates no call. -/
partial def zetaSupplies : Expr → Expr
  | .letE n t v b nd =>
    let v := zetaSupplies v
    if isSupplyAlias t v then zetaSupplies (b.instantiate1 v)
    else .letE n (zetaSupplies t) v (zetaSupplies b) nd
  | .app (.lam n t b bi) v =>
    let v := zetaSupplies v
    if isSupplyAlias t v then zetaSupplies (b.instantiate1 v)
    else .app (.lam n (zetaSupplies t) (zetaSupplies b) bi) v
  | .app f a => .app (zetaSupplies f) (zetaSupplies a)
  | .lam n t b bi => .lam n (zetaSupplies t) (zetaSupplies b) bi
  | .forallE n t b bi => .forallE n (zetaSupplies t) (zetaSupplies b) bi
  | .mdata d e => .mdata d (zetaSupplies e)
  | .proj s i e => .proj s i (zetaSupplies e)
  | e => e

end PairGen

/-- What each lifted group recorded for summaries (step V16.3), under the prefix of each lift of the
group (`f` for `f.L`). Written by `liftGroup` after the group elaborated; read by `#logic_summary`. -/
initialize liftSummaryExt : MapExt LiftSummary ← registerMapExt `Cleap.Meta.liftSummaryExt

/-- **The key of a record (step V18.3, doc/TASK-V18.md R5)**: written by the lifter for each unit
that takes a supply, under the declaration whose body the record describes (the unit's level
`u.G`, or `u.L` for a unit with no level). It names the lift whose record it is (the key of
`liftSummaryExt`), the unit, the module that wrote it, and the hash of the body's value when the
record was made. A name locates a record; the hash is compared with the current declaration on
consumption (`Cleap.Meta.PairGen.findRecord`), and the validator then matches the body itself. -/
structure RecordKey where
  lift : Name
  unit : Name
  module : Name
  hash : UInt64
  deriving Inhabited, BEq, Repr

/-- Adds a key to the keys of its declaration. -/
def addRecordKey (m : NameMap (Array RecordKey)) (e : Name × RecordKey) : NameMap (Array RecordKey) :=
  m.insert e.1 (((m.find? e.1).getD #[]).push e.2)

/-- The record keys by body declaration (step V18.3). Unlike a `MapExt`, entries from different
modules under one declaration are all kept, never the last one imported: two keys for one
declaration are refused on consumption (T4), so no record is chosen by import order. -/
initialize recordKeyExt : SimplePersistentEnvExtension (Name × RecordKey) (NameMap (Array RecordKey)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addRecordKey
    addImportedFn := fun arrs => arrs.foldl (fun m a => a.foldl addRecordKey m) {} }

/-! ### The origin of a local (step P20.1)

Before a source definition is read, each `fun` and `let` of its value is tagged with its position, in
the binder's name (`sourceTag`: reserved numeric components, which no source name has). The lifter
creates every local through `newLocal`, which takes the tag off and records it, so no tagged name
reaches the lifting context or the generated syntax. Names carry the tag because nothing the lifter
does depends on one (`Expr`'s equality and hash ignore them); an annotation on the binder's type would
be seen by the code that matches on types. -/

/-- The name of a source binder `n` of the `member`-th definition of the group, at `pos`. -/
def sourceTag (n : Name) (member : Nat) (pos : SubExpr.Pos) : Name :=
  .num (.num (.str n "_src") member) pos.asNat

/-- A binder's own name, with the definition and position it is tagged with, if it is. -/
def readTag : Name → Name × Option (Nat × SubExpr.Pos)
  | .num (.num (.str n "_src") m) p => (n, some (m, p))
  | n => (n, none)

/-- A binder's own name. -/
def untag (n : Name) : Name := (readTag n).1

/-- Tags every `fun` and `let` of a value with its position. -/
def tagBinders (member : Nat) : Expr → (pos : SubExpr.Pos := .root) → Expr
  | .lam n t b bi, p => .lam (sourceTag n member p) t (tagBinders member b p.pushBindingBody) bi
  | .letE n t v b nd, p =>
    .letE (sourceTag n member p) t (tagBinders member v p.pushLetValue)
      (tagBinders member b p.pushLetBody) nd
  | .app f a, p => .app (tagBinders member f p.pushAppFn) (tagBinders member a p.pushAppArg)
  | .mdata d e, p => .mdata d (tagBinders member e p)
  | .proj s i e, p => .proj s i (tagBinders member e p.pushProj)
  | e, _ => e

/-- The number of leading `fun`s of a value: its parameters. -/
def leadingFuns : Expr → Nat
  | .lam _ _ b _ => leadingFuns b + 1
  | .mdata _ e => leadingFuns e
  | _ => 0

/-- Takes the tags off the first `k` leading `fun`s: binders an eta-expansion adds, named after a type
whose names can come from the source (step P20.1). -/
def untagLeading : Nat → Expr → Expr
  | k + 1, .lam n t b bi => .lam (untag n) t (untagLeading k b) bi
  | _, e => e

#guard readTag (sourceTag `f 1 (.ofArray #[1, 1])) == (`f, some (1, .ofArray #[1, 1]))
#guard readTag `f == (`f, none)
#guard tagBinders 0 (.lam `x (.sort .zero) (.bvar 0) .default) |>.equal
  (.lam (sourceTag `x 0 .root) (.sort .zero) (.bvar 0) .default)

/-- A parameter of a generated declaration: a local of the lifter, or a binder it writes directly
(a supply, the fuel), by its origin. -/
inductive ParamRef where
  | loc (x : FVarId)
  | made (o : BinderOrigin)
  deriving Inhabited

structure LiftState where
  lctx : LocalContext := {}
  /-- Syntax names of locals. -/
  names : Std.HashMap FVarId Name := {}
  usedNames : NameSet := {}
  /-- Locals that are matcher closures (applied without a supply). -/
  closureVars : FVarIdSet := {}
  /-- Locals bound directly to `free` (`let x := free`; step G8.1): a projection of one of them in
  a result lifts to the owner's open projection (`LiftOwner.resultProjections`). -/
  freeVars : FVarIdSet := {}
  /-- The number of leading arrows of each closure local that are its own parameters (applied
  without a supply); the rest of its type is a lifted value type. -/
  closureArity : Std.HashMap FVarId Nat := {}
  /-- The closure locals that are suspended sibling calls `Unit → R` (D3), a subset of
  `closureVars`. Unlike matcher closures they are parameters of auxiliaries, so an auxiliary
  nested in another forwards the ones it uses. -/
  suspVars : FVarIdSet := {}
  /-- The type parameters each generated unit declares, by unit name: calls pass them by name,
  since a unit's arguments need not determine them. -/
  unitTps : NameMap (Array Expr) := {}
  /-- Locals standing for an expression scrutinee. -/
  exprDiscrs : Std.HashMap FVarId Expr := {}
  /-- Type parameters of the group being lifted. -/
  typeParams : Array Expr := #[]
  /-- Planned flattenings: node id ↦ auxiliary unit name. -/
  flattened : Std.HashMap Nat Name := {}
  /-- Commands to elaborate, in order. -/
  out : Array (TSyntax `command) := #[]
  /-- Generated declaration names. -/
  generated : Array Name := #[]
  /-- The units of the main group, in continuation order (for the evidence, J2); `none` when
  the definition has no match on an argument (a plain lift). -/
  mainGroup? : Option (Array Name) := none
  /-- The units of each match-site group (`f.Mk`), in the order their generation started. A
  site's closures are built by its caller, so a site never calls a site started after it
  (step E1.1: evidence is emitted for every group, innermost first). -/
  siteGroups : Array (Array Name) := #[]
  counter : Nat := 0
  sites : Nat := 0
  /-- The kind of each recorded site (step N1). -/
  siteKinds : Array (Nat × SiteKind) := #[]
  /-- Why no typing context can be generated for this definition, if one can't (step N1). -/
  noCtx? : Option String := none
  nodeIds : Nat := 0
  /-- The unit whose body is being lifted (step V16.3). -/
  curUnit : Name := .anonymous
  /-- What this run recorded for summaries (step V16.3). -/
  summary : LiftSummary := {}
  /-- The function value each local stands for, when the lifter can name it (step V19.2): a
  `let` or redex binder bound to a lambda, a partial application, a call's returned function, a
  choice between functions, or an already-named local applied to more arguments. -/
  fnRefs : Std.HashMap FVarId FnRefRec := {}
  /-- How many `liftExpr` calls have finished (step V19.2): stamps `lastValue`. -/
  exprDone : Nat := 0
  /-- The function value the last finished construct built, stamped with `exprDone` when it was
  built (step V19.2): set by `liftLambda`, `partialApp` and a choice between functions, so that
  the `let` that binds it knows its reference exactly when the value is the bound term itself. -/
  lastValue : Option (Nat × FnRefRec) := none
  /-- The definition being lifted, by its public name: the owner of generated binders (step P20). -/
  owner : Name := .anonymous
  /-- The group's definitions, by public name, each with its number of leading `fun`s: what a tag's
  member index refers to (step P20). -/
  members : Array (Name × Nat) := #[]
  /-- What each local was created as (step P20.1). -/
  origins : Std.HashMap FVarId BinderOrigin := {}
  /-- The source binders merged into each local by the reduction of matchers (step P20.1). -/
  merged : Std.HashMap FVarId (Array SourceBinder) := {}
  /-- The alternatives of the source matches met so far (step P21.1), by the tag of the `fun` each
  starts with. -/
  altAt : Std.HashMap (Nat × Nat) (SourceMatch × Alternative) := {}
  /-- The match whose compiled body is being walked, if it is the source's (step P21.1). -/
  curMatch? : Option SourceMatch := none
  /-- The alternatives entered on the way to the subterm being walked, outermost first (step P21.1). -/
  trail : Array (SourceMatch × Alternative) := #[]
  /-- The source match each case-tree node comes from, by node id (step P21.1). -/
  nodeMatch : Std.HashMap Nat SourceMatch := {}
  /-- The alternatives entered on the way to each leaf, by its parent node and constructor (step
  P21.1). -/
  leafTrail : Std.HashMap (Nat × Name) (Array (SourceMatch × Alternative)) := {}
  /-- What a reason calls each match of the group, by definition and position (step P22.2). -/
  matchTexts : Std.HashMap (Name × Nat) MatchText := {}
  /-- Whether the calls that return functions are marked (step P22.1): not with `eraseOrigins`. -/
  markCalls : Bool := true
  /-- How many calls were marked. -/
  marks : Nat := 0
  /-- How many binders of each role were made (step P20.1). -/
  roles : Std.HashMap GenRole Nat := {}
  /-- The parameters of each generated declaration, in order (step P20.1). -/
  paramRows : Array (Name × Array ParamRef) := #[]
  /-- The type parameters of each main unit's own definition (step P20.1): the units of a mutual group
  share the first definition's locals. -/
  ownTypeParams : NameMap (Array Expr) := {}
  /-- The binders of the lifted lambdas, by the unit whose body holds them (step P20.3). -/
  lamLocals : Array (Name × FVarId) := #[]

abbrev LiftM := StateRefT LiftState TermElabM

/-- Runs a `MetaM` computation in the lifting context. -/
def inCtx {α : Type} (x : MetaM α) : LiftM α := do
  withLCtx (← get).lctx {} x

/-- A fresh syntax name based on `n`. -/
def freshSynName (n : Name) : LiftM Name := do
  let base := cleanName n "x" 0
  let mut cand := base
  let mut k := 1
  while (← get).usedNames.contains cand do
    cand := base.appendIndexAfter k
    k := k + 1
  modify fun s => { s with usedNames := s.usedNames.insert cand }
  return cand

/-- The source binder a tagged name stands for (step P20.1). -/
def sourceBinder? (n : Name) : LiftM (Option SourceBinder) := do
  let (n, some (m, pos)) := readTag n | return none
  let some (decl, arity) := (← get).members[m]? | throwError "lift: no definition {m} in the group"
  let steps := pos.toArray
  return some { decl, pos
                spelling := if n.hasMacroScopes || n.isAnonymous then none else some n.toString
                param? := if steps.all (· == 1) && steps.size < arity then some steps.size else none }

/-- The next binder of a role (step P20.1, R1). -/
def freshOrigin (role : GenRole) : LiftM BinderOrigin := do
  let st ← get
  let i := st.roles.getD role 0
  set { st with roles := st.roles.insert role (i + 1) }
  return .generated st.owner role i

/-- A new local of type `ty`, kept in the lifting context. Its origin (step P20.1) is the source binder
`n` is tagged with, or else the next of `role`: what the local is when the source has no binder for
it. -/
def newLocal (n : Name) (ty : Expr) (role : GenRole) : LiftM Expr := do
  let origin ← match ← sourceBinder? n with
    | some b => pure (.source b)
    | none => freshOrigin role
  let n := untag n
  let fid ← mkFreshFVarId
  let nm ← freshSynName n
  modify fun s => { s with lctx := s.lctx.mkLocalDecl fid n ty, names := s.names.insert fid nm
                           origins := s.origins.insert fid origin }
  return .fvar fid

/-- Records that the walk entered the alternative that starts with the `fun` named `n`, if one does
(step P21.1). -/
def enterAlt (n : Name) : LiftM Unit := do
  let (_, some (m, pos)) := readTag n | return
  if let some a := (← get).altAt[(m, pos.asNat)]? then
    modify fun s => { s with trail := s.trail.push a }

/-- The pattern `e` of an alternative with variables `xs`, spelled `names` (step P21.1). -/
partial def patternOf (env : Environment) (xs : Array Expr) (names : Array (Option String)) (e : Expr) :
    Pattern :=
  let e := e.consumeMData
  match e.getAppFn, e.rawNatLit? with
  | _, some n => #[.lit n]
  | .const c _, _ =>
    match env.find? c with
    | some (.ctorInfo ci) =>
      let args := e.getAppArgs[ci.numParams:].toArray
      #[.ctor c args.size] ++ args.flatMap (patternOf env xs names)
    | _ => match e.nat? with
      | some n => #[.lit n]
      | none => #[.other]
  | .fvar _, _ => match xs.idxOf? e with
    | some i => #[.var (names[i]?.join)]
    | none => #[.other]
  | _, _ => #[.other]

/-- The names of a term's leading `fun`s. -/
def leadingNames : Expr → List Name
  | .lam n _ b _ => n :: leadingNames b
  | .mdata _ e => leadingNames e
  | _ => []

/-- The alternatives of a matcher application, with their patterns (step P21.1): the arguments of the
motive in the type of each alternative, read off the matcher's own type, where the motive is a
variable. -/
def alternativesOf (m : MatcherApp) : MetaM (Option (Array Alternative)) := do
  let env ← getEnv
  let patterns ← forallTelescope (← getConstInfo m.matcherName).type fun ys _ => do
    ys[m.params.size + 1 + m.discrs.size:].toArray.mapM fun k => do
      forallTelescope (← inferType k) fun xs r => return (xs, r)
  unless patterns.size == m.alts.size do return none
  let mut alts := #[]
  for (xs, r) in patterns, alt in m.alts, i in [0:m.alts.size] do
    let names := (leadingNames alt).toArray.map fun n =>
      let n := untag n
      if n.hasMacroScopes || n.isAnonymous then none else some n.toString
    alts := alts.push ({ index := i, patterns := r.getAppArgs.map (patternOf env xs names) } : Alternative)
  return some alts

/-- Registers the alternatives of a matcher application (step P21.1, R1), and gives its match; `none`
when they don't come from the source. The first `fun` of each alternative carries its position, from
which the match's follows: the last argument of an application is one step from it, and each argument
before that one step more. -/
def registerMatch (m : MatcherApp) : LiftM (Option SourceMatch) := do
  let mut site? : Option (Nat × SubExpr.Pos) := none
  let mut firsts : Array (Nat × Nat) := #[]
  for alt in m.alts, i in [0:m.alts.size] do
    let n :: _ := leadingNames alt | return none
    let (_, some (member, pos)) := readTag n | return none
    -- `pos` = the match's position, then into the function part once per later alternative, then in.
    let steps := pos.toArray
    let up := m.alts.size - i
    if steps.size < up || steps.back? != some 1 then return none
    unless steps[steps.size - up : steps.size - 1].all (· == 0) do return none
    let site := (member, SubExpr.Pos.ofArray steps[:steps.size - up].toArray)
    if site?.any (· != site) then return none
    site? := some site
    firsts := firsts.push (member, pos.asNat)
  let some (member, pos) := site? | return none
  let some (decl, _) := (← get).members[member]? | return none
  let site : SourceMatch := { decl, pos }
  let some alts ← inCtx (alternativesOf m) | return none
  for k in firsts, a in alts do
    modify fun s => { s with altAt := s.altAt.insert k (site, a) }
  return some site

/-- `betaVarsWith` on a term of the lifter: the source binders it merges into locals are recorded
(step P20.1). -/
def reduceVars (e : Expr) : LiftM Expr := do
  let env ← getEnv
  let (e, removed) := betaVarsMerging (fun c => env.isConstructor c) e
  for (n, x?) in removed do
    enterAlt n
    let some x := x? | continue
    if let some b ← sourceBinder? n then
      modify fun s => { s with merged := s.merged.insert x ((s.merged.getD x #[]).push b) }
  return e

/-- **The origin of a local** (step P20.1, R2). A local made for a source binder is that binder,
whatever a pattern calls it later. One the lifter made up (a constructor field, a matched value) is
the source binder merged into it, if there is exactly one; several alternatives that name it
differently leave it ambiguous. -/
def LiftState.originOf (st : LiftState) (x : FVarId) : OriginView :=
  match st.origins[x]? with
  | none => .missing
  | some (.source b) => .known (.source b)
  | some o => match st.merged[x]? with
    | some bs => .ofCandidates (bs.map .source)
    | none => .known o

/-- The origins of the declarations a run generated (step P20): the parameters of each, and the lifted
lambdas of each unit under the declaration that holds its body. -/
def LiftState.originRecords (st : LiftState) : Array (Name × OriginRecord) :=
  st.paramRows.map fun (d, ps) =>
    let params := ps.map fun
      | .loc x => st.originOf x
      | .made o => .known o
    -- `u.G` holds the body of a unit with a match, `u.L` that of a plain lift.
    let holds := d.getString! == "G" || !st.paramRows.any (·.1 == d.getPrefix ++ `G)
    let lambdas := if !holds then #[] else st.lamLocals.filterMap fun (u, x) =>
      if u == d.getPrefix then st.names[x]?.map (·, st.originOf x) else none
    (d, { params, lambdas })

/-- Records the parameters of a generated declaration, in order (step P20.1). -/
def noteParams (d : Name) (ps : Array ParamRef) : LiftM Unit :=
  modify fun s => { s with paramRows := s.paramRows.push (d, ps) }

/-- `y` stands for the same source binder as `x` (step P20.1, R2: many to one). -/
def copyOrigin (x y : Expr) : LiftM Unit :=
  modify fun s => match s.origins[x.fvarId!]? with
    | some o => { s with origins := s.origins.insert y.fvarId! o }
    | none => s

/-- Records the binders of a lifted lambda of the current unit (step P20.3). -/
def noteLambda (xs : Array Expr) : LiftM Unit :=
  modify fun s => { s with lamLocals := s.lamLocals ++ xs.map fun x => (s.curUnit, x.fvarId!) }

/-- The identifier of a local. -/
def localIdent (x : Expr) : LiftM Ident := do
  match x with
  | .fvar fid =>
    match (← get).names[fid]? with
    | some n => return mkIdent n
    | none => throwError "lift: unknown local {x}"
  | _ => throwError "lift: not a local: {x}"

/-- A hygienic identifier, distinct from every other. -/
def freshIdent (n : Name) : LiftM Ident := do
  return mkIdent (← mkFreshUserName n)

/-- Instantiates up to `max?` leading lambdas of `e` with new locals; `role` is what one of them is
when it isn't a binder of the source. -/
def introLambdas (e : Expr) (role : GenRole) (max? : Option Nat := none) : LiftM (Array Expr × Expr) := do
  let mut xs : Array Expr := #[]
  let mut e := e
  repeat
    if let some m := max? then
      if xs.size ≥ m then break
    match e with
    | .lam n ty b _ =>
      let x ← newLocal n (ty.instantiateRev xs) role
      xs := xs.push x
      e := b
    | _ => break
  return (xs, e.instantiateRev xs)

def freshUnitName (base : Name) (tag : String) : LiftM Name := do
  let k := (← get).counter + 1
  modify fun s => { s with counter := k }
  return base ++ Name.mkSimple s!"{tag}{k}"

def freshSite : LiftM Nat := do
  let k := (← get).sites
  modify fun s => { s with sites := k + 1 }
  return k

/-- Records the kind of site `n` (step N1). -/
def noteSite (n : Nat) (k : SiteKind) : LiftM Unit :=
  modify fun s => { s with siteKinds := s.siteKinds.push (n, k) }

/-- Records one sub-supply use of the current unit for its summary (step V16.3). -/
def noteUse (lam : Option Nat) (digit : Option Nat) (kind : UseRec) (origin : Option Name) : LiftM Unit :=
  modify fun s => { s with summary := { s.summary with
    sites := s.summary.sites.push { unit := s.curUnit, lam, digit, kind, origin } } }

/-- A new lifted lambda of the current unit (step V16.3), with where it takes its supply from
(step V17.3), as the caller that builds the value knows it. -/
def freshLam (supply : LamSupply) : LiftM Nat := do
  let st ← get
  let i := st.summary.lams.size
  let summary := { st.summary with lams := st.summary.lams.push (i, st.curUnit) }
  set { st with summary := { summary with lamSupply := summary.lamSupply.push (i, supply) } }
  return i

/-- Records that the definition gets no typing context, keeping the first reason (step N1). -/
def noCtx (why : String) : LiftM Unit :=
  modify fun s => if s.noCtx?.isSome then s else { s with noCtx? := some why }

def freshNodeId : LiftM Nat := do
  let k := (← get).nodeIds
  modify fun s => { s with nodeIds := k + 1 }
  return k

def emit (c : TSyntax `command) : LiftM Unit := modify fun s => { s with out := s.out.push c }

/-- `mutual … end` around several declarations; a single declaration stays as it is. -/
def mkMutual (ds : Array (TSyntax `command)) : TSyntax `command :=
  if h : ds.size = 1 then ds[0]
  else ⟨mkNode ``Parser.Command.mutual #[mkAtom "mutual", mkNullNode (ds.map (·.raw)), mkAtom "end"]⟩

/-! ## Types -/

/-! ## Case trees (D8) -/

/-- Whether a tree decides nothing: a right-hand side, perhaps under `let`s of discriminants. -/
def CaseTree.isLeaf : CaseTree → Bool
  | .leaf _ => true
  | .bindDiscr _ t => t.isLeaf
  | .node .. => false

mutual

/-- Walks a matcher body (after beta reduction) into a case tree. A right-hand side that is
itself a matcher application is walked too (its tree is inlined). -/
partial def walkCases (e : Expr) : LiftM CaseTree := do
  let env ← getEnv
  let e ← reduceVars e
  match e.getAppFn with
  | .const cn _ =>
    if isCasesOnRecursor env cn then
      let ind := cn.getPrefix
      let iv ← getConstInfoInduct ind
      let args := e.getAppArgs
      let nPre := iv.numParams + 1 + iv.numIndices
      let some major := args[nPre]? | throwError "lift: partial casesOn {e}"
      unless major.isFVar do throwError "lift: casesOn on a non-variable {major}"
      let minors := args[nPre + 1 : nPre + 1 + iv.ctors.length].toArray
      let extra := args[nPre + 1 + iv.ctors.length :].toArray
      let params := args[:iv.numParams].toArray
      let lvls ← inCtx do
        let ty ← whnf (← inferType major)
        pure ty.getAppFn.constLevels!
      let id ← freshNodeId
      -- Step P21.1: a node of a match whose alternatives aren't entered yet decides between them.
      let st ← get
      let trail := st.trail
      if let some site := st.curMatch? then
        unless trail.any (·.1 == site) do
          modify fun s => { s with nodeMatch := s.nodeMatch.insert id site }
      let mut branches := #[]
      for (ctor, minor) in iv.ctors.toArray.zip minors do
        modify fun s => { s with trail }
        let cv ← getConstInfoCtor ctor
        let (fields, body) ← introLambdas minor .field (some cv.numFields)
        unless fields.size == cv.numFields do
          throwError "lift: unexpected minor premise for {ctor}"
        let ctorApp := mkAppN (mkConst ctor lvls) (params ++ fields)
        let body := (← reduceVars (mkAppN body extra)).replaceFVar major ctorApp
        let sub ← walkCases body
        if sub.isLeaf then
          modify fun s => { s with leafTrail := s.leafTrail.insert (id, ctor) s.trail }
        branches := branches.push (ctor, fields, sub)
      modify fun s => { s with trail }
      return .node id major ind branches
    if let some t ← matcherTree e then return t
    return .leaf e
  | f =>
    -- Step P21.1: an alternative applied to a value the lifter binds (`_` standing for `succ zero`) is a
    -- redex still, and is entered all the same.
    if let .lam n .. := f.consumeMData then enterAlt n
    return .leaf e

/-- The case tree of a matcher application, if `e` is one. Expression discriminants become
locals recorded in `exprDiscrs`. -/
partial def matcherTree (e : Expr) : LiftM (Option CaseTree) := do
  let e ← reduceVars e
  let some m ← inCtx (matchMatcherApp? e) | return none
  if m.discrInfos.any (·.hName?.isSome) then
    throwError "lift: `match h : …` is not supported"
  let info ← getConstInfo m.matcherName
  let some v := info.value? | throwError "lift: matcher {m.matcherName} has no value"
  let v := v.instantiateLevelParams info.levelParams m.matcherLevels.toList
  let mut discrs := #[]
  for d in m.discrs do
    if d.isFVar then discrs := discrs.push d
    else
      let x ← newLocal `d (← inCtx (inferType d)) .scrutinee
      modify fun s => { s with exprDiscrs := s.exprDiscrs.insert x.fvarId! d }
      discrs := discrs.push x
  -- Step P21.1: the match being walked, and none of the enclosing ones; what was entered so far stays.
  let { curMatch?, trail, .. } ← get
  let site? ← registerMatch m
  modify fun s => { s with curMatch? := site? }
  let body ← reduceVars (v.beta (m.params ++ #[m.motive] ++ discrs ++ m.alts))
  let mut t ← walkCases (mkAppN body m.remaining)
  modify fun s => { s with curMatch?, trail }
  for d in discrs.reverse do
    if (← get).exprDiscrs.contains d.fvarId! then t := .bindDiscr d t
  return some t

end

/-! ## Analysis -/

/-- Fields bound anywhere in a tree. -/
partial def boundIn : CaseTree → Array Expr
  | .leaf _ => #[]
  | .bindDiscr x t => #[x] ++ boundIn t
  | .node _ _ _ bs => bs.foldl (fun acc (_, fs, t) => acc ++ fs ++ boundIn t) #[]

/-- Leaves of a tree. -/
partial def leavesOf : CaseTree → Array Expr
  | .leaf e => #[e]
  | .bindDiscr _ t => leavesOf t
  | .node _ _ _ bs => bs.foldl (fun acc (_, _, t) => acc ++ leavesOf t) #[]

/-- Expression discriminants bound inside a tree. -/
partial def discrsBoundIn : CaseTree → Array Expr
  | .leaf _ => #[]
  | .bindDiscr x t => #[x] ++ discrsBoundIn t
  | .node _ _ _ bs => bs.foldl (fun acc (_, _, t) => acc ++ discrsBoundIn t) #[]

/-- Scrutinees of a tree. -/
partial def scrutineesOf : CaseTree → Array Expr
  | .leaf _ => #[]
  | .bindDiscr _ t => scrutineesOf t
  | .node _ x _ bs => bs.foldl (fun acc (_, _, t) => acc ++ scrutineesOf t) #[x]

/-- Arguments in structural position of calls to group members in `e`. -/
partial def recCallArgs (members : Array Member) (e : Expr) : Array Expr :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    match e with
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      let acc := args.foldl (fun acc a => go a acc) acc
      match fn with
      | .const c _ =>
        match members.find? (·.source == c) with
        | some m => match args[m.numTypeParams + m.structPos]? with
          | some a => acc.push a
          | none => acc
        | none => acc
      | _ => go fn acc
    | .lam _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | _ => acc

/-- Expands expression-scrutinee locals in `e`. -/
def expandDiscrs (e : Expr) : LiftM Expr := do
  let ds := (← get).exprDiscrs
  return ds.fold (fun e fid d => e.replaceFVar (.fvar fid) d) e

/-- The locals that occur in a tree (leaves and scrutinees), are not bound by it and satisfy
`keep`; in order of first occurrence. An expression discriminant bound inside the tree is
replaced by its expression, whose locals occur here. -/
def localsOf (t : CaseTree) (keep : LiftState → FVarId → Bool) : LiftM (Array Expr) := do
  let bound := boundIn t
  let st ← get
  -- An expression discriminant bound inside `t` (by `let`) is not free; its expression's locals
  -- are. One bound outside is an ordinary free local.
  let innerDiscrs := discrsBoundIn t
  let mut out : Array Expr := #[]
  let mut seen : FVarIdSet := {}
  -- Inner discriminants are replaced by their expressions (whose locals are free here).
  let expandInner := fun (e : Expr) => Id.run do
    let mut e := e
    for _ in [:innerDiscrs.size + 1] do
      for d in innerDiscrs do
        if let some v := st.exprDiscrs[d.fvarId!]? then e := e.replaceFVar d v
    return e
  let mut es := #[]
  for e in leavesOf t do es := es.push (expandInner e)
  for x in scrutineesOf t do es := es.push (expandInner x)
  for e in es do
    for fid in (Lean.collectFVars {} e).fvarIds do
      let x := Expr.fvar fid
      unless seen.contains fid || bound.contains x || innerDiscrs.contains x || !keep st fid do
        out := out.push x
        seen := seen.insert fid
  return out

/-- Free locals of a tree (leaves and scrutinees), excluding those it binds, type parameters
and closures; in order of first occurrence. -/
def freeLocals (t : CaseTree) : LiftM (Array Expr) :=
  localsOf t fun st fid => !st.typeParams.contains (.fvar fid) && !st.closureVars.contains fid

/-- The suspended sibling calls (`LiftState.suspVars`) that occur free in a tree. -/
def freeSuspensions (t : CaseTree) : LiftM (Array Expr) :=
  localsOf t fun st fid => st.suspVars.contains fid

/-! ## A recursive call that takes off fewer successors than its pattern (step A9.1)

A recursion on `succ (succ n)` that calls itself at `succ n`, as Fibonacci does, is structural in the
source. Its lift isn't: each level of the generated function takes one constructor off, and the inner
level has `n` alone as a subterm. The call is found in the case tree, before anything is declared, and
refused by name (doc/TASK-A9.md F1 to F4). -/

/-- **A binder of the source, with a number of successors on it**: one way in which the argument of a
call can have been written. -/
structure WrittenArg where
  binder : SourceBinder
  succs : Nat
  deriving Inhabited, BEq

/-- **A call between the pattern and what it leaves** (step A9.1, F2). -/
structure ShortCall where
  /-- The function called: a member of the group, by its source name. -/
  callee : Name
  /-- The binders of the source that name the supported argument, the innermost variable. -/
  supported : Array SourceBinder
  /-- The ways to write the argument, the nearest to its value first. -/
  written : Array WrittenArg
  /-- How many successors the call puts back. -/
  succs : Nat
  deriving Inhabited

/-- Whether `c` is a successor: a constructor whose one field has the constructor's own type. -/
def isSuccessor (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.ctorInfo cv) => cv.numParams == 0 && cv.numFields == 1 && match cv.type with
    | .forallE _ d _ _ => d.consumeMData.isConstOf cv.induct
    | _ => false
  | _ => false

/-- A value known to be `succs` successors on the local `base`, with the ways it was named on the way. -/
structure Peeled where
  base : FVarId
  succs : Nat
  names : Array WrittenArg := #[]
  deriving Inhabited

/-- The source binders that a local stands for (step P20.1): its own, and those merged into it. -/
def LiftState.bindersOf (st : LiftState) (x : FVarId) : Array SourceBinder :=
  (match st.origins[x]? with | some (.source b) => #[b] | _ => #[]) ++ st.merged.getD x #[]

/-- The short calls of a unit's case tree. `above`: the chain of variables from the structural argument
down to each variable a successor's field, the outermost first. The matches that aren't part of the tree
are not looked into for variables: there the lifter has no level for the inner variable either, so
a call is not short of one. -/
partial def shortCalls (members : Array Member) (struct : Expr) (t : CaseTree) : LiftM (Array ShortCall) := do
  let env ← getEnv
  let st ← get
  let tree := go env st (({} : Std.HashMap FVarId (Array FVarId)).insert struct.fvarId! #[]) t
  return (tree.run #[]).2
where
  go (env : Environment) (st : LiftState) (above : Std.HashMap FVarId (Array FVarId)) :
      CaseTree → StateM (Array ShortCall) Unit
    | .leaf e => visit env st above [] e
    | .bindDiscr x t => do
      if let some d := st.exprDiscrs[x.fvarId!]? then visit env st above [] d
      go env st above t
    | .node _ x _ bs => do
      for (c, fs, sub) in bs do
        let above := match above[x.fvarId!]?, fs with
          | some up, #[f] => if isSuccessor env c then above.insert f.fvarId! (up.push x.fvarId!) else above
          | _, _ => above
        go env st above sub
  /-- The value of an argument, as successors on a local. `vals`: the values of the bound variables. -/
  peel (env : Environment) (vals : List (Option Peeled)) (e : Expr) : Option Peeled :=
    match e with
    | .mdata _ b => peel env vals b
    | .fvar x => some { base := x, succs := 0 }
    | .bvar i => vals[i]?.join
    | .app (.const c _) a => do
      guard (isSuccessor env c)
      let p ← peel env vals a
      return { p with succs := p.succs + 1
                      names := p.names.map fun w => { w with succs := w.succs + 1 } }
    | _ => none
  /-- The value of a binder named `n` that is bound to `v`. -/
  bindValue (env : Environment) (st : LiftState) (vals : List (Option Peeled)) (n : Name) (v : Expr) :
      Option Peeled := do
    let p ← peel env vals v
    let (_, some (m, pos)) := readTag n | return p
    let (decl, _) ← st.members[m]?
    return { p with names := #[{ binder := { decl, pos, spelling := none, param? := none }, succs := 0 }]
                      ++ p.names }
  visit (env : Environment) (st : LiftState) (above : Std.HashMap FVarId (Array FVarId))
      (vals : List (Option Peeled)) (e : Expr) : StateM (Array ShortCall) Unit := do
    match e with
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      for a in args do visit env st above vals a
      match fn.consumeMData with
      | .const c _ =>
        let some m := members.find? (·.source == c) | return
        unless args.size ≥ m.numTypeParams + m.arity do return
        let some p := args[m.numTypeParams + m.structPos]? |>.bind (peel env vals) | return
        let some up := above[p.base]? | return
        -- `p.base` is `up.size` successors below the structural argument.
        unless 0 < p.succs && p.succs < up.size do return
        let chain := up.push p.base
        let mut written := p.names
        for i in [0:p.succs + 1] do
          let k := p.succs - i
          if let some x := chain[up.size - k]? then
            written := written ++ (st.bindersOf x).map fun binder => { binder, succs := p.succs - k }
        modify (·.push { callee := c, supported := st.bindersOf p.base, written, succs := p.succs })
      | .lam n _ b _ =>
        -- A redex: its first argument is the value of its binder.
        visit env st above (args[0]?.bind (bindValue env st vals n) :: vals) b
      | f => visit env st above vals f
    | .lam _ t b _ => visit env st above vals t; visit env st above (none :: vals) b
    | .letE n t v b _ =>
      visit env st above vals t
      visit env st above vals v
      visit env st above (bindValue env st vals n v :: vals) b
    | .mdata _ b | .proj _ _ b => visit env st above vals b
    | _ => return

/-- What the walk of a source definition knows at a term (step A9.1). -/
structure WrittenScope where
  /-- Where each binder in scope is, and the alternative it is bound in. -/
  binders : Array (FVarId × SubExpr.Pos × Option String) := #[]
  alt? : Option String := none
  deriving Inhabited

/-- The scope under the binder `x` at `pos`. -/
def WrittenScope.enter (sc : WrittenScope) (x : Expr) (pos : SubExpr.Pos) : WrittenScope :=
  { sc with binders := sc.binders.push (x.fvarId!, pos, sc.alt?) }

/-- **A recursive call as the source writes it** (step A9.1, F3). -/
structure WrittenCall where
  callee : Name
  /-- The binder in its structural argument, by position, and the successors on it. -/
  arg : SubExpr.Pos × Nat
  call : String
  /-- The binders in scope: position, name, alternative. -/
  scope : Array (SubExpr.Pos × String × Option String)
  deriving Inhabited

/-- The recursive calls of a source definition's value, in the source's order, whose structural argument
is a variable or successors on one. The positions are those of `tagBinders`. Used for a message only. -/
partial def writtenCalls (members : Array Member) (e : Expr) (pos : SubExpr.Pos)
    (sc : WrittenScope) : MetaM (Array WrittenCall) := do
  match e with
  | .mdata _ b => writtenCalls members b pos sc
  | .proj _ _ b => writtenCalls members b pos.pushProj sc
  | .lam n t b bi =>
    withLocalDecl n bi t fun x =>
      writtenCalls members (b.instantiate1 x) pos.pushBindingBody (sc.enter x pos)
  | .letE n t v b _ => do
    let out ← writtenCalls members v pos.pushLetValue sc
    return out ++ (← withLetDecl n t v fun x =>
      writtenCalls members (b.instantiate1 x) pos.pushLetBody (sc.enter x pos))
  | .app .. =>
    let env ← getEnv
    let args := e.getAppArgs
    let up (k : Nat) : SubExpr.Pos := k.fold (init := pos) fun _ _ p => p.pushAppFn
    let mut out := #[]
    if let .const c _ := e.getAppFn.consumeMData then
      if let some m := members.find? (·.source == c) then
        if args.size ≥ m.numTypeParams + m.arity then
          if let some (x, k) := (args[m.numTypeParams + m.structPos]?).bind (peeled env) then
            if let some (_, at_, _) := sc.binders.find? (·.1 == x) then
              let shown := mkAppN e.getAppFn args[:m.numTypeParams + m.arity]
              let call ← withOptions (pp.fieldNotation.set · false) (ppCall env shown)
              let scope ← sc.binders.filterMapM fun (y, p, alt?) => do
                let n ← y.getUserName
                return if n.hasMacroScopes || n.isAnonymous then none else some (p, n.toString, alt?)
              out := out.push { callee := c, arg := (at_, k), call := call.pretty (width := 1000000), scope }
    -- The argument position of the first alternative, and the alternatives, if this is a match.
    let mut first := 0
    let mut alts : Array Alternative := #[]
    if let some m ← matchMatcherApp? e then
      first := m.params.size + 1 + m.discrs.size
      alts := (← alternativesOf m).getD #[]
    out := out ++ (← writtenCalls members e.getAppFn (up args.size) sc)
    for h : i in [:args.size] do
      let sc := match (if i < first then none else alts[i - first]?) with
        | some a => { sc with alt? := some a.render }
        | none => sc
      out := out ++ (← writtenCalls members args[i] (up (args.size - 1 - i)).pushAppArg sc)
    return out
  | _ => return #[]
where
  /-- Shows a call. The functions of the group have internal names while the group is lifted: each is
  shown by the last part of its public name, as a variable. -/
  ppCall (env : Environment) (e : Expr) : MetaM Format := do
    let decls : Array (Name × FVarId × Name) ← members.mapM fun m => do
      return ((publicName env m.source).componentsRev.headD m.source, ← mkFreshFVarId, m.source)
    let mut lctx ← getLCtx
    for (shown, x, source) in decls do
      lctx := lctx.mkLocalDecl x shown (← getConstInfo source).type
    let e := e.replace fun
      | .const c _ => (decls.find? (·.2.2 == c)).map (.fvar ·.2.1)
      | _ => none
    withLCtx lctx (← getLocalInstances) (ppExpr e)
  peeled (env : Environment) : Expr → Option (FVarId × Nat)
    | .mdata _ b => peeled env b
    | .fvar x => some (x, 0)
    | .app (.const c _) a => do
      guard (isSuccessor env c)
      let (x, k) ← peeled env a
      return (x, k + 1)
    | _ => none

/-- The tag of a refusal that says itself what it refuses in the user's names (step A9.1): `liftGroup`
doesn't ask the run without tags for its message. -/
def namedRefusal : Name := `cleap.namedRefusal

/-- **The refusal of a short call** (step A9.1, F3): the function, the call as written, the alternative,
the argument that is supported there, and what is missing. `values`: the source values of the group. -/
def shortCallMessage (caller : Name) (members : Array Member) (values : Array (Name × Expr))
    (s : ShortCall) : MetaM MessageData := do
  let env ← getEnv
  let f := publicName env caller
  let last := m!"Lean accepts the recursion of `{f}`; the present translation has no justification for \
    a call of this shape."
  let of? := values.find? (·.1 == caller)
  let calls ← match of? with
    | some (_, v) => writtenCalls members v .root {}
    | none => pure #[]
  let found? := s.written.findSome? fun w =>
    if w.binder.decl != f then none
    else calls.find? fun c => c.callee == s.callee && c.arg == (w.binder.pos, w.succs)
  let some c := found? | return m!"logic: `{f}` calls `{publicName env s.callee}` on an argument with \
    fewer successors taken off than its pattern takes off, and only the innermost variable of the \
    pattern is supported there. {last}"
  let inScope (p : SubExpr.Pos) := c.scope.find? (·.1 == p)
  let supported? := s.supported.findSome? fun b => if b.decl == f then inScope b.pos else none
  -- The alternative that binds the supported variable, or else the one that binds the argument's.
  let alt? := ((supported?.map (·.2.2)).getD ((inScope c.arg.1).bind (·.2.2)))
  let place := match alt? with
    | some a => m!" in the alternative `{a}`"
    | none => m!""
  let supported := match supported?, inScope c.arg.1 with
    | some (_, n, _), _ => m!"`{n}`"
    | none, some (_, n, _) => m!"what the patterns of the other alternatives leave of `{n}`"
    | none, none => m!"the innermost variable of the pattern"
  return m!"logic: `{f}` makes the recursive call `{c.call}`{place}, where the supported argument is \
    {supported}. {last}"

end Cleap.Meta
