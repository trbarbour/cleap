import Cleap.Meta.Body
import Cleap.Meta.Plan
import Cleap.Meta.Goodness
import Cleap.Meta.Typing
import Cleap.Meta.Alts
import Cleap.Meta.ParamEvidence
import Cleap.Meta.Legal
import Cleap.Meta.Keys
import Cleap.Meta.Admissible
import Cleap.Meta.Audit
library_module generator

/-!
# Cleap.Meta.Lift: generated lifted functions (D3, D8, D11, D27; TASK-3y Y1)

Metaprogram module (exempt from the text check by name).

`liftGroup f` lifts the definition `f` and the rest of its mutual group. It emits, per unit (a
function, a flattened auxiliary or a matcher):

* `u.G (k…) (lvl : Nat) [s : Supply] (closures…) (params…) : S.L → R.L`, a single-level match
  on the structural argument with one alternative per constructor, plus the extra alternatives
  of `Shape.extraAlts`; one continuation `k` per unit of the group, the next fuel level;
* `u.L : Nat → …`, the fuel wrapper: `0 ↦ u.G (cut…) 0`, `n + 1 ↦ u.G (·.L n…) (n + 1)`.

A definition with no match is lifted to `f.L (lvl : Nat) [s : Supply] params… := body'`.

## Sharing (D27, "Lifting preserves sharing")

The rules, as the brief states them, and where each is implemented:

* **A source redex is never beta-reduced.** `(fun x => b) a` lifts to `let x := a'; b'`
  (`liftRedex`). Only the administrative lambdas of matchers are reduced, and only on variable
  or constructor arguments (`CaseTree.betaVarsWith`).
* **A `let` stays a `let`** (`liftExpr`), and an expression discriminant is bound once
  (`closureMatcher`).
* **An under-applied function binds the arguments it has before building its closure**
  (`partialApp`): `add coin` lifts to `let a := coin'; fun s y => add.L lvl a y`.
* **One supply per group of lambdas in a definition**, for direct, fully applied calls of a
  known definition: `f.L lvl s x₁ … xₙ`, where `x₁ … xₙ` are the definition's leading lambdas.
  What its body returns after a `let` or a `match` is a function *value*.
* **A function value takes one supply per arrow**: `A → B → C` lifts to
  `Supply → A.L → Supply → B.L → C.L` (`liftTy`), since its type doesn't reveal how its lambdas
  were grouped. Sites in a lambda's body use the supply of its innermost arrow, so every full
  application allocates afresh, and a partial application allocates nothing.
* **A function value fixes its fuel level where it is created**: lambdas capture `lvl`.
* **A choice between functions takes its ID when built** and acts pointwise
  (`Cleap.instNonDetFun`): `(f <|> g)` is `choice2 i (fun _ => f') (fun _ => g')` at the type
  `Supply → A.L → B.L`.

Supply (D11): a group takes `s : Supply` when its body might use a site: a placeholder, a call
of a lifted function that takes one, or an application of a function value. Each site gets
`Supply.site n s`, with `n` unique in the group.
-/

open Lean Elab Command Meta

namespace Cleap.Meta

/-- `CaseTree.betaVarsWith` with the environment's constructors. -/
def betaVars (e : Expr) : LiftM Expr := reduceVars e

/-! ## Types -/

/-- Lifts a type to syntax. Type parameters stand for themselves; `T args ↦ T.L args'`;
`A → B ↦ Supply → A' → B'` per arrow (D27); `Unit` stays `Unit` (closure thunks). -/
partial def liftTy (t : Expr) : LiftM Term := do
  let t ← instantiateMVars t
  if t.isConstOf ``Unit then return ← `(Unit)
  if t.isFVar then
    if (← get).typeParams.contains t then return ← localIdent t
    throwError "lift: cannot lift the type {t}"
  if t.isArrow then
    let .forallE _ d b _ := t | unreachable!
    if b.hasLooseBVars then throwError "lift: dependent function type {t}"
    return ← `(KicsLean.Supply → $(← liftTy d) → $(← liftTy b))
  if t.isForall then throwError "lift: dependent function type {t}"
  match t.getAppFn with
  | .const c _ =>
    let some info := findIn liftedTypeExt (← getEnv) c
      | throwError "lift: type `{c}` has no lifted type (use `deriving instance Lifted for {c}`)"
    let args ← t.getAppArgs.mapM liftTy
    if args.isEmpty then return mkCIdent info.lifted
    `($(mkCIdent info.lifted) $args*)
  | _ => throwError "lift: cannot lift the type {t}"

/-- Lifts the type of a closure local: its first `n` arrows are its own parameters, applied
without a supply; the rest is a lifted value type. -/
partial def liftClosureTy (t : Expr) (n : Nat) : LiftM Term := do
  match n, t with
  | 0, _ => liftTy t
  | n + 1, .forallE _ d b _ =>
    if b.hasLooseBVars then throwError "lift: dependent closure type {t}"
    `($(← liftTy d) → $(← liftClosureTy b n))
  | _, _ => throwError "lift: closure type {t} has too few arrows"

/-- The lifted type of a local: a closure's own type, or a value's. -/
def localTy (x : Expr) : LiftM Term := do
  let ty ← inCtx (inferType x)
  match (← get).closureArity[x.fvarId!]? with
  | some n => liftClosureTy ty n
  | none => liftTy ty

/-- The lifted constructor of an original constructor. -/
def liftedCtor (ctor : Name) : LiftM Name := do
  let cv ← getConstInfoCtor ctor
  let some info := findIn liftedTypeExt (← getEnv) cv.induct
    | throwError "lift: type `{cv.induct}` has no lifted type (use `deriving instance Lifted for {cv.induct}`)"
  let some (_, l) := info.ctors.find? (·.1 == ctor) | throwError "lift: no lifted {ctor}"
  return l

/-- The error for a call of a function that has no lift: it is tier 2 (D20), either declared
or by default, and rigid lifts are connected only in step 3i. -/
def noLiftError {α : Type} (c : Name) : LiftM α := do
  match findIn tierExt (← getEnv) c with
  | some .rigid =>
    throwError "logic: `{c}` is declared tier 2 (rigid), and rigid lifts are not connected yet (step 3i)"
  | _ =>
    throwError "logic: `{c}` is tier 2 (rigid): it has no tier declaration, so logic code uses it rigidly, and rigid lifts are not connected yet (step 3i)"

/-- `u.sfx (α := α) … args`: a call of a generated unit, passing the type parameters it
declares by name, since its arguments need not determine them (a flattened auxiliary may not
mention all of the group's type parameters). -/
def unitApp (u : Name) (sfx : Name) (args : Array Term) : LiftM Term := do
  let tps := ((← get).unitTps.find? u).getD #[]
  let mut named : Array Term := #[]
  for t in tps do
    let x ← localIdent t
    named := named.push ⟨(← `(Parser.Term.namedArgument| ($x:ident := $x))).raw⟩
  return Syntax.mkApp (mkIdent (u ++ sfx)) (named ++ args)

/-- Identifiers as terms. -/
def idTerms (xs : Array Ident) : Array Term := xs.map fun x => ⟨x.raw⟩

/-! ## Analysis -/

/-- Whether an expression might use a supply site: a placeholder, a lifted function that takes
a supply, an application of a function value (D11, D27) other than a `fun` whose binders only give
variables other names (`onlyRenames`, step A12), or a call of a known function with
more arguments than its first lambda group takes, since the extra ones apply the function value
it returns. `arities` gives the group arity of the members of the group being lifted, which are
not recorded yet. An over-approximation. -/
def needsSupplyExpr (env : Environment) (arities : NameMap Nat) (closures : FVarIdSet) (e : Expr) :
    Bool :=
  (e.find? fun sub => match sub with
    | .const c _ =>
      c == ``Logic.choice || c == ``Logic.free || c == ``Logic.unify || c == ``Logic.atom ||
        (findIn liftedFunExt env c |>.map (·.supply) |>.getD false)
    | .app .. =>
      match sub.getAppFn.consumeMData with
      | .fvar fid => !closures.contains fid
      | .const c _ =>
        let arity? : Option Nat := match findIn liftedFunExt env c with
          | some lf => some lf.groupArity
          | none => match arities.find? c with
            | some a => some a
            | none => match env.find? c with
              | some (.ctorInfo cv) => some (cv.numParams + cv.numFields)
              | _ =>
                if c == ``Logic.choice then some 4
                else if c == ``Logic.failed || c == ``Logic.free then some 2
                else if c == ``Logic.unify || c == ``Logic.ensure then some 3
                else if c == ``Logic.atom then some 3
                else none
        arity?.any (sub.getAppNumArgs > ·)
      -- `reduceVars` writes the variables in the body, which this search meets by itself (step A12).
      | .lam .. => !onlyRenames sub
      | _ => true
    | _ => false).isSome

/-- Whether evaluating `e` does no work that allocates IDs: a variable, a lambda, a type, a
constant other than a placeholder or a constant that is not a function, or a constructor or a
partial application of a lifted function applied to such values. Eta-expanding the body of a definition that is an under-application with such
arguments preserves sharing, since nothing would be bound. -/
partial def isValueExpr (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar _ | .lam .. | .sort _ | .lit _ | .forallE .. => true
  | .const c _ =>
    !(c == ``Logic.choice || c == ``Logic.failed || c == ``Logic.free || c == ``Logic.unify ||
        c == ``Logic.ensure || c == ``Logic.atom) &&
      !(findIn liftedFunExt env c |>.map (·.groupArity == 0) |>.getD false)
  | e@(.app ..) =>
    match e.getAppFn.consumeMData with
    | .const c _ =>
      -- A constructor application, or a partial application of a lifted function (it binds
      -- its arguments and allocates nothing), of values.
      let partialLifted := (findIn liftedFunExt env c).any (e.getAppNumArgs < ·.groupArity)
      let isCtorOrType := match env.find? c with
        | some (.ctorInfo _) | some (.inductInfo _) => true
        | _ => false
      (isCtorOrType || partialLifted) && e.getAppArgs.all (isValueExpr env)
    | _ => false
  | _ => false

/-- How many binders eta-expanding the point-free value body `e` may add without moving an
application boundary (D27; REVIEW-3Y-2D-T2 §2): the parameters still missing from the head's
first lambda group, for a lifted function or a constructor. `none` for any other head, such as
a function parameter, whose grouping is unknown: flattening through its arrows would defer
every call to the last argument, and so make each later application choose again. -/
def etaBound (env : Environment) (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e.getAppFn.consumeMData with
  | .const c _ =>
    let k := e.getAppNumArgs
    match findIn liftedFunExt env c with
    | some lf => if k < lf.groupArity then some (lf.groupArity - k) else none
    | none => match env.find? c with
      | some (.ctorInfo cv) =>
        let n := cv.numParams + cv.numFields
        if k < n then some (n - k) else none
      | _ => none
  | _ => none

/-- The type code (`KicsLean.TypeCode`) of a logic variable's type, as syntax, when it has one (step N1):
a type connected to `KicsLean.N.L` or `KicsLean.Bool.L`, or a product of such types. -/
partial def typeCodeStx (ty : Expr) : LiftM (Option Term) := do
  let ty ← inCtx (whnf ty)
  let env ← getEnv
  match ty.getAppFn.constName? with
  | some ``Prod =>
    let args := ty.getAppArgs
    unless args.size == 2 do return none
    let some a ← typeCodeStx args[0]! | return none
    let some b ← typeCodeStx args[1]! | return none
    return some (← `(KicsLean.TypeCode.prod $a $b))
  | some t =>
    match findIn connectionExt env t with
    | some c =>
      if c.ref == ``KicsLean.N.L then return some (← `(KicsLean.TypeCode.nat))
      else if c.ref == ``KicsLean.Bool.L then return some (← `(KicsLean.TypeCode.bool))
      else return none
    | none => return none
  | none => return none

/-! ## Bodies -/

/-- The argument order of `L`: a main unit takes the structural argument at its original
position, an auxiliary or matcher takes it last. -/
def argOrder {α : Type} (isMain : Bool) (pos : Nat) (st : α) (ps : Array α) : Array α :=
  if isMain then (ps.toList.take pos ++ [st] ++ ps.toList.drop pos).toArray else ps.push st

/-- Context while lifting the body of one unit. -/
structure BodyCtx where
  group : LGroup
  /-- Continuation identifiers, one per unit of the group. -/
  ks : Array Ident
  lvl : Ident
  supply? : Option Ident
  /-- Base name for matchers created while lifting this body. -/
  baseName : Name
  /-- Inside a lambda, whose sites hang off the supply of each application (D27), so their
  paths are not known statically (step N1). -/
  dynamic : Bool := false
  /-- The lifted lambda whose body this is, if any (step V16.3): its sites hang off its own supply. -/
  lam? : Option Nat := none
  /-- The binding (`let` or redex binder, by source name) whose value this is (step V16.5, T7). -/
  origin? : Option Name := none
  /-- The unit's own parameters: an application of one of them is a delegation to a named
  higher-order parameter (step V16.3). -/
  params : Array FVarId := #[]

/-! ### Marks on calls (step P22.1)

A call that returns a function is written `cleap_call% k (…)` in the lifter's output, so that its place
in the elaborated body can be found (`placeCalls`). The declarations that stay are elaborated from the
same syntax with the marks taken out (`unmark`): they are what they were without them. -/

/-- The lifter's mark `k` on a call: the call, annotated. -/
syntax (name := callMark) "cleap_call% " num ppSpace term : term

/-- The annotation of a marked call. -/
def callMarkKey : Name := `cleap.call

@[term_elab callMark] def elabCallMark : Term.TermElab := fun stx ty? => do
  let some k := stx[1].isNatLit? | throwUnsupportedSyntax
  return mkMData (KVMap.empty.insert callMarkKey (.ofNat k)) (← Term.elabTerm stx[2] ty?)

/-- The mark on a term, if it is a marked call. -/
def markOf? : Expr → Option Nat
  | .mdata d _ => match d.find callMarkKey with
    | some (.ofNat k) => some k
    | _ => none
  | _ => none

/-- Marks a call. -/
def markCall (k : Nat) (call : Term) : Term :=
  ⟨mkNode ``callMark #[mkAtom "cleap_call% ", Syntax.mkNatLit k, call]⟩

/-- The marks in a command. -/
def marksIn (c : TSyntax `command) : Array Nat := Id.run do
  let mut out := #[]
  for s in c.raw.topDown do
    if s.isOfKind ``callMark then out := out ++ s[1].isNatLit?.toArray
  return out

/-- A command without its marks. -/
def unmark (c : TSyntax `command) : TSyntax `command :=
  ⟨Id.run <| c.raw.rewriteBottomUpM fun s => pure (if s.isOfKind ``callMark then s[2] else s)⟩

/-- The connection of the generated `Bool.L`, needed by `=:=` and `&>` (TASK-3i I2). -/
def boolConnection {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] : m Connection := do
  match findIn connectionExt (← getEnv) ``Bool with
  | some c => return c
  | none => throwError "logic: `=:=` and `&>` need `deriving instance Lifted for Bool`"

/-- `let x₁ : T₁ := v₁; …; body`. -/
def mkLets (binds : Array (Ident × Term × Term)) (body : Term) : MetaM Term :=
  binds.foldrM (fun (x, t, v) b => `(let $x:ident : $t := $v; $b)) body

/-- Re-elaborates the callee of a rigid call the way the generated call will: `c` with a
fresh metavariable for each argument, the explicit ones' types and the result type unified with
the source call's, and instance arguments synthesized (Lean fills in no default for an
implicit `optParam`). With `proof := true` the callee's next binder (after the `nb` given
arguments) is a precondition, and only the type after it is unified: the precondition may
mention an implicit or instance argument, and unifying it with the source's would copy the
source's argument instead of checking it (Codex on PR 47). Returns
the first implicit or instance argument that doesn't come out as the source's (up to
definitional equality), with the reason, or `none` when all do. -/
def rebuiltMismatch (c : Name) (args : Array Expr) (nb : Nat) (proof : Bool := false) :
    MetaM (Option (Nat × Expr × MessageData)) := withNewMCtxDepth do
  let k := min args.size nb
  let cm ← mkConstWithFreshMVarLevels c
  let origTy ← inferType (mkAppN cm args[:k])
  let (ms, bis, rest) ← forallMetaTelescopeReducing (← inferType cm) (some k)
  for i in [:k] do
    if bis[i]!.isExplicit then
      discard <| isDefEq (← inferType ms[i]!) (← inferType args[i]!)
  -- Past a precondition binder: the result type, which doesn't depend on the proof (checked by
  -- the caller), so the body has no loose bound variable.
  let past (t : Expr) : MetaM Expr := do
    match ← whnf t with
    | .forallE _ _ b _ =>
      if b.hasLooseBVars then throwError "logic: a result type that depends on a proof"
      return b
    | t => return t
  if proof && k == nb then
    discard <| isDefEq (← past rest) (← past origTy)
  else
    discard <| isDefEq rest origTy
  for i in [:k] do
    if bis[i]!.isInstImplicit && !(← ms[i]!.mvarId!.isAssigned) then
      if let some s ← synthInstance? (← instantiateMVars (← inferType ms[i]!)) then
        discard <| isDefEq ms[i]! s
  for i in [:k] do
    if bis[i]!.isExplicit then continue
    let a := args[i]!
    if a.hasFVar then
      return some (i, a, m!"is local, and generated code can't name it")
    let v ← instantiateMVars ms[i]!
    if v.hasExprMVar then
      return some (i, a, m!"is not determined by the argument and result types, and generated code can't name it")
    unless ← isDefEq v a do
      return some (i, a, m!"is not the one generated code would find:{indentExpr v}")
  return none

/-- The first place where the condition `a` of an `if h :` and the callee's precondition `b`
differ before unfolding (D35, TASK-E2 K2): `none` when they are the same term up to metadata,
universe levels and instance arguments, which are compared at reducible transparency. -/
partial def guardDiff (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let a := (← instantiateMVars a).consumeMData
  let b := (← instantiateMVars b).consumeMData
  if a == b then return none
  match a, b with
  | .const n ls, .const n' ls' =>
    if n == n' && ls.length == ls'.length then
      for (l, l') in ls.zip ls' do
        unless ← isLevelDefEq l l' do return some (a, b)
      return none
    return some (a, b)
  | .app .., .app .. =>
    let fa := a.getAppFn
    let as := a.getAppArgs
    let bs := b.getAppArgs
    unless as.size == bs.size do return some (a, b)
    if let some d ← guardDiff fa b.getAppFn then return some d
    let info ← getFunInfoNArgs fa as.size
    for h : i in [:as.size] do
      let inst := (info.paramInfo[i]?.map (·.isInstImplicit)).getD false
      if inst then
        unless ← withReducible (isDefEq as[i] bs[i]!) do return some (as[i], bs[i]!)
      else if let some d ← guardDiff as[i] bs[i]! then return some d
    return none
  | _, _ => return some (a, b)

/-- The precondition of a tier 2 callee `c` whose last binder (at `pi`) is a proof (TASK-E1,
E1.5, decision K8′): the proposition, abstracted over the value binders `vals` (one or two),
with every other binder instantiated from the call's arguments `args` (at least `pi` of them),
together with its `Decidable` instance, abstracted the same way. This is what the generated
`rigidDec`/`rigidDec2` call elaborates to: `p := fun a b => P a b` by pattern unification, and the
instance of `∀ a b, Decidable (p a b)`. Fails with a reason when the proposition has no instance,
when the instance is local, noncomputable, or needs `Classical.choice` in a computational
position (K9, A1's check 2 on the instance term). -/
def preconditionOf (c : Name) (args : Array Expr) (vals : Array Nat) (pi : Nat) :
    MetaM (Except MessageData (Expr × Expr)) := do
  let cm ← mkConstWithFreshMVarLevels c
  let rec go (i : Nat) (ty : Expr) (acc : Array Expr) (fuel : Nat) :
      MetaM (Except MessageData (Expr × Expr)) := do
    match fuel with
    | 0 => return .error m!"its type has fewer binders than expected"
    | fuel + 1 =>
    let ty ← whnf ty
    let .forallE n d b _ := ty | return .error m!"its type has fewer binders than expected"
    if i < pi then
      if vals.contains i then
        withLocalDeclD n d fun x => go (i + 1) (b.instantiate1 x) (acc.push x) fuel
      else
        go (i + 1) (b.instantiate1 args[i]!) acc fuel
    else
      let p := d.cleanupAnnotations
      let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p)
        | return .error (← addMessageContext m!"its precondition is not decidable: no `Decidable` instance for{indentExpr p}")
      let inst ← instantiateMVars inst
      if (Lean.collectFVars {} inst).fvarIds.any (fun f => !acc.any (·.fvarId! == f)) then
        return .error (← addMessageContext m!"the `Decidable` instance of its precondition is local, and generated code can't name it:{indentExpr inst}")
      -- K9: computable, and no `Classical.choice` in a computational position.
      let ((), (cs, _)) ← (Cleap.Meta.compConsts inst).run ({}, {})
      let env ← getEnv
      for k in cs.toList do
        if isNoncomputable env k then
          return .error (← addMessageContext m!"the `Decidable` instance of its precondition is noncomputable (`{k}`):{indentExpr inst}")
      let (rs, _) ← (cs.toList.mapM Cleap.Meta.compAxioms).run {}
      if rs.any (·.axioms.any (·.1 == ``Classical.choice)) then
        return .error (← addMessageContext m!"the `Decidable` instance of its precondition needs `Classical.choice`:{indentExpr inst}")
      return .ok (← mkLambdaFVars acc p, ← mkLambdaFVars acc inst)
  go 0 (← inferType cm) #[] (pi + 1)

/-- An integer literal of `atom!`'s spine (`Int.ofNat n` or `Int.negSucc n`), as a term. -/
def intTerm (e : Expr) : MetaM Term := do
  let e ← instantiateMVars e
  let lit (a : Expr) : MetaM Nat := do
    match (← whnf a).rawNatLit? <|> a.nat? with
    | some n => pure n
    | none => throwError "logic: an `atom!` coefficient must be a numeral"
  if e.isAppOfArity ``Int.ofNat 1 then
    let n ← lit e.appArg!
    `(($(quote n) : Int))
  else if e.isAppOfArity ``Int.negSucc 1 then
    let n ← lit e.appArg!
    `((-$(quote (n + 1)) : Int))
  else throwError "logic: an `atom!` coefficient must be a numeral"

mutual

/-- Lifts an expression (D27: sharing is preserved, see the module doc). Each finished call is
counted (`exprDone`, step V19.2), so a `let` knows whether its value is the construct that last
stamped `lastValue`. -/
partial def liftExpr (ctx : BodyCtx) (e : Expr) : LiftM Term := do
  let t ← liftExprCore ctx e
  modify fun st => { st with exprDone := st.exprDone + 1 }
  return t

/-- Stamps `r` as the function value the construct being finished builds (step V19.2). -/
partial def stampValue (r : FnRefRec) : LiftM Unit :=
  modify fun st => { st with lastValue := some (st.exprDone, r) }

/-- The `lastValue` stamped by the construct that finished last, if the call of `liftExpr` that
just returned was that construct (`exprDone` one past its stamp). -/
partial def topValue : LiftM (Option FnRefRec) := do
  let st ← get
  return match st.lastValue with
    | some (k, r) => if k + 1 == st.exprDone then some r else none
    | none => none

/-- **The function value an expression denotes, as the lifter can name it from the body (step
V19.2, J2–J4)**: lifts `v` and returns its reference when `v` is a lambda, a partial application
or a choice between functions (stamped by the construct that built it), a local that stands for
a named value or a parameter, such a local applied to more arguments, or a lifted function
applied past its lambda group (its returned function, J4). `none` for anything else: an
application of such a value records an unknown receiver. -/
partial def liftExprRef (ctx : BodyCtx) (v : Expr) : LiftM (Term × Option FnRefRec) := do
  let v := v.consumeMData
  let t ← liftExpr ctx v
  if let some r ← topValue then return (t, some r)
  return (t, ← sourceRef ctx v)

/-- The reference of a local, or of an application of one (step V19.2), from the source alone. A call of
a lifted function past its group is stamped by `liftConstApp`, which knows the call (step P22.1). -/
partial def sourceRef (ctx : BodyCtx) (v : Expr) : LiftM (Option FnRefRec) := do
  let fn := v.getAppFn.consumeMData
  let n := v.getAppNumArgs
  match fn with
  | .fvar fid =>
    if (← get).closureVars.contains fid then return none
    if let some r := (← get).fnRefs[fid]? then return some (r.after n)
    if ctx.params.contains fid then
      return some { base := .param (← localIdent fn).getId.toString, arrow := n }
    return none
  | _ => return none

/-- Lifts an argument of a lifted function, and returns the function value it is when the validator's
reader can name it at the call too (step P22.1, R3): a local, an application of one, or a call. Any
other function (a lambda, an under-applied call) is written in this call and nowhere else, so the call
identifies it. -/
partial def liftArgRef (ctx : BodyCtx) (a : Expr) : LiftM (Term × Option FnRefRec) := do
  let (t, r?) ← liftExprRef ctx a
  let env ← getEnv
  let named := match a.consumeMData.getAppFn.consumeMData with
    | .fvar _ => true
    | .const c _ => match findIn liftedFunExt env c with
      | some lf => lf.groupArity ≤ a.consumeMData.getAppNumArgs
      | none => false
    | _ => false
  return (t, if named then r? else none)

/-- The body of `liftExpr`. -/
partial def liftExprCore (ctx : BodyCtx) (e : Expr) : LiftM Term := do
  if let some t ← matcherTree e then
    return ← liftTree ctx t
  match e with
  | .fvar _ => localIdent e
  | .mdata _ b =>
    let (t, r?) ← liftExprRef ctx b
    if let some r := r? then stampValue r
    return t
  | .letE n t v b _ =>
    let (v', r?) ← liftExprRef { ctx with origin? := some (untag n) } v
    let x ← newLocal n t .captured
    if let some r := r? then
      modify fun st => { st with fnRefs := st.fnRefs.insert x.fvarId! r }
    let (b', rb?) ← liftExprRef ctx (b.instantiate1 x)
    -- A value whose body is a named function value is that value (step V19.2): re-stamped, so
    -- the binding around this `let` sees it; a bare local in the body is resolved through
    -- `fnRefs` (review of PR 275)
    if let some r := rb? then stampValue r
    `(let $(← localIdent x) : $(← liftTy t) := $v'; $b')
  | .lam .. => liftLambda ctx e
  | .lit _ => throwError "lift: literals are not supported yet (D9): {e}"
  | _ =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match fn with
    | .const c _ =>
      if let some t ← liftResultProj? ctx c args then return t
      liftConstApp ctx c args
    | .lam .. => liftRedex ctx fn args
    | .fvar fid =>
      if (← get).closureVars.contains fid then
        let ar := (← get).closureArity[fid]?.getD args.size
        let own := args[:ar].toArray
        let call : Term ← if own.size == 1 && own[0]! == mkConst ``Unit.unit then `($(← localIdent fn) ())
          else `($(← localIdent fn) $(← own.mapM (liftExpr ctx))*)
        return ← liftValueApp ctx call args[ar:].toArray none
      let ref ← sourceRef ctx fn
      let who ← if ref.isNone then pure (some (← localIdent fn).getId) else pure none
      liftValueApp ctx (← localIdent fn) args ref who
    | _ =>
      -- A function-valued expression applied to arguments.
      let (f', ref) ← liftExprRef ctx fn
      liftValueApp ctx (← `(($f'))) args ref

/-- A source redex `(fun x₁ … xₖ => b) a₁ … aₙ`: each argument is bound once with `let`, never
substituted (D27). Arguments beyond the lambdas are applied to the resulting value. -/
partial def liftRedex (ctx : BodyCtx) (fn : Expr) (args : Array Expr) : LiftM Term := do
  let mut f := fn
  let mut i := 0
  let mut binds : Array (Ident × Term × Term) := #[]
  while h : i < args.size do
    match f with
    | .lam n ty b _ =>
      let (a', r?) ← liftExprRef { ctx with origin? := some (untag n) } args[i]
      let x ← newLocal n ty .captured
      if let some r := r? then
        modify fun st => { st with fnRefs := st.fnRefs.insert x.fvarId! r }
      binds := binds.push (← localIdent x, ← liftTy ty, a')
      f := b.instantiate1 x
      i := i + 1
    | .mdata _ b => f := b
    | _ => break
  let (core, rc?) ← liftExprRef ctx (mkAppN f args[i:])
  let t ← mkLets binds core
  -- the redex's value is its body's (review of PR 275): re-stamped for the binding around it
  if let some r := rc? then stampValue r
  return t

/-- An operand of `atom!` (step P11.0, Fable's ruling 1): a projection `Prod.fst x` or `Prod.snd x`
of a local variable `x` of an owned type is read as the owner's structural projection of the
unopened value (`LiftOwner.projections`, e.g. `Prod.L.fstP`), the field hole at `.arg k i` for a
hole `i`, which the search opens at the post. Anywhere else a projection opens the pair
(`liftResultProj?`). -/
partial def liftAtomOperand (ctx : BodyCtx) (e : Expr) : LiftM Term := do
  let e' := e.consumeMData
  if let .const c _ := e'.getAppFn.consumeMData then
    let args := e'.getAppArgs
    if args.size == 3 && args[2]!.consumeMData.isFVar then
      let owner? := liftOwners.find? fun o => o.projections.any (·.1 == c)
      if let some o := owner? then
        if let some (_, proj) := o.projections.find? (·.1 == c) then
          if (← getEnv).contains proj then
            let x' ← liftExpr ctx args[2]!
            return ← `($(mkCIdent proj) $x')
    -- Step G17.1 (E5): an operand is never opened by its projection, so only a variable has one here.
    if liftOwners.any (fun o => o.projections.any (·.1 == c)) then
      throwError m!"logic: an `atom!` operand is `{c}` of an expression: bind the pair with `let` first, and use the projection of its name (steps P11, G17)"
  liftExpr ctx e

/-- **A projection where a value stands** (step G17.1; step G8.1 for a variable bound to `free`): `Prod.fst x`
and `Prod.snd x` are read as the owner's open projections (`LiftOwner.resultProjections`, e.g. `Prod.L.fstO`). An
open projection means what `match x with | (a, _) => a` means at that place (`Cleap.Bridge.G17Proj`): it demands the
pair up to its constructor and no field, and every projection of one variable reads the same choices.
A projection of an expression binds the expression first (E4), so it is computed once. `none` for anything else. -/
partial def liftResultProj? (ctx : BodyCtx) (c : Name) (args : Array Expr) : LiftM (Option Term) := do
  let some o := liftOwners.find? (fun o => o.resultProjections.any (·.1 == c)) | return none
  let some (_, proj) := o.resultProjections.find? (·.1 == c) | return none
  unless (← getEnv).contains proj do return none
  let #[_, _, p] := args | return none
  if p.consumeMData.isFVar then return some (← `($(mkCIdent proj) $(← liftExpr ctx p)))
  let v ← liftExpr ctx p
  let x ← newLocal `pair (← inCtx (inferType p)) .captured
  let b ← `($(mkCIdent proj) $(← localIdent x))
  return some (← `((let $(← localIdent x) : $(← liftTy (← inCtx (inferType p))) := $v; $b)))

/-- Applies a lifted function value to arguments, one supply per arrow (D27). `ref?` is the
value's reference when the lifter can name it (step V19.2): the `j`-th argument's supply goes to
arrow `ref.arrow + j`, and a parameter's first arrow stays a delegation to the parameter by name
(step V16.3). Without one, each supply goes to an unknown receiver, named by `who` when it is a
local (J5). -/
partial def liftValueApp (ctx : BodyCtx) (head : Term) (args : Array Expr)
    (ref? : Option FnRefRec) (who : Option Name := none) : LiftM Term := do
  let mut r := head
  let mut j := 0
  for a in args do
    let use : UseRec := match ref? with
      | some { base := .param k, arrow := 0 } => if j == 0 then .applyParam k
          else .applyFn { base := .param k, arrow := j }
      | some ref => .applyFn (ref.after j)
      | none => .applyUnknown who
    j := j + 1
    let s ← siteSupply ctx none use
    r ← `($r $s $(← liftExpr ctx a))
  -- the application's value is the reference past the arrows it fed (review of PR 275): stamped,
  -- so a binding of a partial application names it
  if let some ref := ref? then stampValue (ref.after j)
  return r

/-- `fun x₁ … xₙ => b` as a function value: `fun (s₁ : Supply) (x₁ : A₁') => … fun sₙ xₙ =>
b'`, where `b'` takes its sites from `sₙ` and captures the current fuel level (D27). -/
partial def liftLambda (ctx : BodyCtx) (e : Expr) : LiftM Term := do
  let (xs, body) ← introLambdas e .eta
  let ss ← xs.mapM fun _ => newLocal `s (mkConst ``KicsLean.Supply) .supply
  noteLambda (xs ++ ss)
  let some sLast := ss.back? | liftExpr ctx body
  -- Its sites are drawn from `sLast`, a binder of the value: a fresh supply per application.
  let lam ← freshLam .perApplication
  let lctx := { ctx with supply? := some (← localIdent sLast), dynamic := true, lam? := some lam }
  let body' ← liftExpr { lctx with origin? := none } body
  let mut r := body'
  for (x, s) in (xs.zip ss).reverse do
    r ← `(fun ($(← localIdent s) : KicsLean.Supply) ($(← localIdent x) : $(← localTy x)) => $r)
  stampValue { base := .lam lam, arrow := 0 }
  return r

/-- The supply for a new site, recorded for the summary as the use `use` (step V16.3). -/
partial def siteSupply (ctx : BodyCtx) (kind : Option SiteKind) (use : UseRec) : LiftM Term := do
  let some s := ctx.supply? | throwError "lift: a supply is needed here but the group has none"
  let n ← freshSite
  noteUse ctx.lam? (some n) use ctx.origin?
  match kind with
  | some k => if ctx.dynamic then noCtx "a call inside a lambda" else noteSite n k
  | none => noCtx "an application of a function value"
  `(Cleap.Supply.site $(quote n) $s)

/-- A partial application: binds the arguments it has (D27), then builds a function value over
the missing explicit binders of `ty` (the callee's type, already instantiated with the given
arguments), whose innermost body is `mk sₙ args`. Only the `missing` binders the callee's
first lambda group still needs are abstracted; a function value it returns is left intact, so
that the sharing set up when the group is applied is kept (D27). -/
partial def partialApp (ctx : BodyCtx) (givens : Array (Expr × Bool)) (ty : Expr) (missing : Nat)
    (mk : Nat → Option Term → Array Term → LiftM Term) : LiftM Term := do
  let mut binds : Array (Ident × Term × Term) := #[]
  let mut args' : Array Term := #[]
  for (a, explicit) in givens do
    unless explicit do continue
    if a.consumeMData.isFVar then
      args' := args'.push (← liftExpr ctx a)
    else
      let aTy ← inCtx (inferType a)
      let x ← newLocal `a aTy .captured
      binds := binds.push (← localIdent x, ← liftTy aTy, ← liftExpr ctx a)
      args' := args'.push (← localIdent x)
  -- The missing binders.
  let missing ← inCtx <| forallBoundedTelescope ty missing fun ys _ => ys.mapM fun y => do
    return (← y.fvarId!.getUserName, ← inferType y, (← y.fvarId!.getBinderInfo).isExplicit)
  let mut xs : Array (Ident × Term) := #[]
  for (n, t, explicit) in missing do
    unless explicit do throwError "lift: a partial application with a missing implicit argument"
    if t.hasLooseBVars then throwError "lift: a partial application at a dependent type"
    -- The callee's own binder name: a parameter this value adds, not a binder of the source.
    let x ← newLocal (untag n) t .eta
    noteLambda #[x]
    xs := xs.push (← localIdent x, ← liftTy t)
  let ss ← xs.mapM fun _ => freshIdent `s
  -- The value built here is a lifted lambda (step V16.3), whatever it calls (a lifted function,
  -- a constructor, a rigid function): it is recorded, with a fresh supply per application (step
  -- V17.3). It is numbered once the given arguments are lifted, the order in which the lifted
  -- term binds them (by `let`, before the value) and the validator reads them (step V18).
  let lam ← freshLam .perApplication
  let call ← mk lam (ss.back?.map fun s => ⟨s.raw⟩) (args' ++ xs.map fun (x, _) => (⟨x.raw⟩ : Term))
  let mut r := call
  for ((x, t), s) in (xs.zip ss).reverse do
    r ← `(fun ($s : KicsLean.Supply) ($x : $t) => $r)
  let out ← mkLets binds r
  stampValue { base := .lam lam, arrow := 0 }
  return out

/-- Applications of constants. -/
partial def liftConstApp (ctx : BodyCtx) (c : Name) (args : Array Expr) : LiftM Term := do
  let env ← getEnv
  -- Placeholders (D6).
  if c == ``Logic.choice && args.size ≥ 4 then
    let (a', ra) ← liftExprRef ctx args[2]!
    let (b', rb) ← liftExprRef ctx (← betaVars (mkApp args[3]! (mkConst ``Unit.unit)))
    let n ← freshSite
    noteUse ctx.lam? (some n) .alloc ctx.origin?
    if ctx.dynamic then noCtx "a choice inside a lambda" else noteSite n .branch
    let some sv := ctx.supply? | throwError "lift: a supply is needed here but the group has none"
    let ch ← `(Cleap.choice2 (Cleap.Supply.idAt $(quote n) $sv) (fun _ => $a') (fun _ => $b'))
    -- A choice between two named function values is a value of its own (step V19.2, J3); its
    -- alternatives are taken at arrow 0, as the choice is.
    let ref? : Option FnRefRec := match ra, rb with
      | some { base := x, arrow := 0 }, some { base := y, arrow := 0 } =>
        some { base := .choice n x y, arrow := 0 }
      | _, _ => none
    if args.size == 4 then
      if let some r := ref? then stampValue r
      return ch
    return ← liftValueApp ctx (← `(($ch))) args[4:].toArray ref?
  if c == ``Logic.failed && args.size ≥ 2 then
    return ← liftValueApp ctx (← `((KicsLean.NonDet.fail))) args[2:].toArray none
  if c == ``Logic.free && args.size ≥ 2 then
    if (← inCtx (whnf args[0]!)).isForall then
      throwError "logic: `free` at a function type is not supported (D27)"
    -- Every branch narrowing will offer must have a ground instance (Q15).
    inCtx (checkAdmissible args[0]!)
    let n ← freshSite
    noteUse ctx.lam? (some n) .alloc ctx.origin?
    if ctx.dynamic then noCtx "a logic variable inside a lambda"
    else match ← typeCodeStx args[0]! with
      | some st => noteSite n (.data st)
      | none => noCtx s!"a logic variable of a type with no type code"
    let some sv := ctx.supply? | throwError "lift: a supply is needed here but the group has none"
    return ← `(KicsLean.NonDet.hole (Cleap.Supply.idAt $(quote n) $sv))
  if c == ``Logic.unify && args.size ≥ 3 then
    -- `a =:= b` (D10): the operands' type must be connected to the runtime (J1), and the
    -- result crosses from `KicsLean.Bool.L` to the generated `Bool.L` through `ofRef`.
    let ty ← inCtx (whnf args[0]!)
    let connected := match ty.getAppFn.constName? with
      | some t => (findIn connectionExt env t).isSome
      | none => false
    unless connected do
      throwError "logic: `=:=` at type `{ty}` needs a type connected to the runtime \
        (Peano or two-constant shape, TASK-3i J1)"
    let bc ← boolConnection
    let a' ← liftExpr ctx args[1]!
    let b' ← liftExpr ctx args[2]!
    let n ← freshSite
    noteUse ctx.lam? (some n) (.prim ``KicsLean.unify) ctx.origin?
    let some sv := ctx.supply? | throwError "lift: a supply is needed here but the group has none"
    let u ← `($(mkCIdent bc.ofRef) (KicsLean.unify (Cleap.Supply.site $(quote n) $sv) $a' $b'))
    return ← liftValueApp ctx (← `(($u))) args[3:].toArray none
  if c == ``Logic.atom && args.size ≥ 3 then
    -- `atom!` (step C3d): the operands' type must be connected to the runtime with a Peano
    -- shape; each operand crosses to `KicsLean.N.L` through `toRef`, and the result crosses
    -- from `KicsLean.Bool.L` through `ofRef`. The macro's spine must be literal.
    let ty ← inCtx (whnf args[0]!)
    let conn? := match ty.getAppFn.constName? with
      | some t => findIn connectionExt env t
      | none => none
    let some conn := conn?.filter (·.ref == ``KicsLean.N.L) |
      throwError "logic: `atom!` operand at type `{ty}` needs a Peano-shaped type connected to \
        the runtime"
    let rel ← match (← inCtx (whnf args[1]!)).constName? with
      | some ``Logic.Rel.le => `(KicsLean.LinRel.le)
      | some ``Logic.Rel.eq => `(KicsLean.LinRel.eq)
      | _ => throwError "logic: `atom!` needs a literal relation"
    let mut ops : Array Term := #[]
    let mut l := args[2]!
    let mut k? : Option Term := none
    for _ in [:l.approxDepth.toNat + 1] do
      let l' ← inCtx (instantiateMVars l)
      if l'.isAppOfArity ``Logic.Lin.nil 2 then
        k? := some (← inCtx (intTerm l'.appArg!))
        break
      else if l'.isAppOfArity ``Logic.Lin.cons 4 then
        let c ← inCtx (intTerm (l'.getArg! 1))
        let x' ← liftAtomOperand ctx (l'.getArg! 2)
        ops := ops.push (← `(($c, $(mkCIdent conn.toRef) $x')))
        l := l'.getArg! 3
      else throwError "logic: `atom!` needs a literal linear expression"
    let some k := k? | throwError "logic: `atom!` needs a literal linear expression"
    let bc ← boolConnection
    let n ← freshSite
    noteUse ctx.lam? (some n) (.prim ``KicsLean.linAtom) ctx.origin?
    let some sv := ctx.supply? | throwError "lift: a supply is needed here but the group has none"
    let a ← `($(mkCIdent bc.ofRef)
      (KicsLean.linAtom (Cleap.Supply.site $(quote n) $sv) $rel [$ops,*] $k))
    return ← liftValueApp ctx (← `(($a))) args[3:].toArray none
  if c == ``Logic.ensure && args.size ≥ 3 then
    -- `b &> x`: the generated `Bool.L` crosses to `KicsLean.Bool.L` through `toRef`.
    let bc ← boolConnection
    let b' ← liftExpr ctx args[1]!
    let x' ← liftExpr ctx args[2]!
    let e ← `(KicsLean.ensure.L $ctx.lvl ($(mkCIdent bc.toRef) $b') $x')
    return ← liftValueApp ctx (← `(($e))) args[3:].toArray none
  if c == ``dite then return ← liftDite ctx args
  let ci ← getConstInfo c
  let binders ← inCtx (forallTelescopeReducing ci.type fun xs _ => pure xs.size)
  let instTy ← inCtx (instantiateForall ci.type args[:min args.size binders].toArray)
  -- Constructors.
  if let .ctorInfo cv := ci then
    let lc ← liftedCtor c
    let n := cv.numParams + cv.numFields
    if args.size < n then
      -- The lifted constructor takes every field explicitly.
      let givens := args.mapIdx fun i a => (a, decide (i ≥ cv.numParams))
      return ← partialApp ctx givens instTy (n - args.size) fun _ _ as => do
        if as.isEmpty then `($(mkCIdent lc)) else `($(mkCIdent lc) $as*)
    let fields' ← args[cv.numParams:n].toArray.mapM fun a => do
      liftExpr ctx a
    let r : Term ← if fields'.isEmpty then `($(mkCIdent lc)) else `($(mkCIdent lc) $fields'*)
    return r
  -- Calls inside the group.
  if let some m := ctx.group.members.find? (·.source == c) then
    let n := m.numTypeParams + m.arity
    unless args.size ≥ n do
      throwError "lift: a partial application of `{c}` inside its own group is not supported"
    let vals := args[m.numTypeParams:n].toArray
    let some st := vals[m.structPos]? | throwError "lift: recursive call without its structural argument"
    let others' ← (vals.toList.eraseIdx m.structPos).toArray.mapM (liftExpr ctx)
    let st' ← liftExpr ctx st
    let sArg ← if ctx.group.supply then pure #[← siteSupply ctx (some .callSelf) (.callUnit m.unitName)]
      else pure #[]
    let call ← unitApp m.unitName `G (idTerms ctx.ks ++ #[(⟨ctx.lvl.raw⟩ : Term)] ++ sArg ++ others' ++ #[st'])
    return ← liftValueApp ctx (← `(($call))) args[n:].toArray none
  -- Lifted functions.
  if let some lf := findIn liftedFunExt env c then
    let n := lf.groupArity
    -- The generated declaration takes its type parameters implicitly and every value
    -- parameter explicitly, whatever the source binder's visibility.
    let ntp ← inCtx (forallTelescopeReducing ci.type fun xs _ => do
      let mut k := 0
      for x in xs do
        if (← inferType x).isSort then k := k + 1 else break
      return k)
    let mask := fun (i : Nat) => decide (i ≥ ntp)
    if args.size < n then
      let givens := args.mapIdx fun i a => (a, mask i)
      -- The closure built here is a lifted lambda (`partialApp` records it): it hands its own
      -- supply to `lf`, a binder of the value.
      return ← partialApp ctx givens instTy (n - args.size) fun lam s? as => do
        let sArg : Array Term ← if lf.supply then
            match s? with
            | some s => do noteUse (some lam) none (.callLift lf.lift) none; pure #[s]
            | none => pure #[← siteSupply ctx none (.callLift lf.lift)]
          else pure #[]
        `($(mkCIdent lf.lift) $ctx.lvl $sArg* $as*)
    let mut args' : Array Term := #[]
    -- What each function-valued argument is, by position (step P22.1).
    let mut refs : Array (Option FnRefRec) := #[]
    for i in [:n] do
      if mask i then
        let (a', r?) ← liftArgRef ctx args[i]!
        args' := args'.push a'
        refs := refs.push r?
      else refs := refs.push none
    let ctxR := lf.lift.getPrefix ++ `ctxR
    if lf.supply && !env.contains ctxR then noCtx s!"a call of `{lf.lift.getPrefix}`, which has no typing context"
    let sArg ← if lf.supply then
        pure #[← siteSupply ctx (if env.contains ctxR then some (.callExt ctxR) else none) (.callLift lf.lift)]
      else pure #[]
    let call ← `($(mkCIdent lf.lift) $ctx.lvl $sArg* $args'*)
    -- Past its lambda group, the function the lifted function returns (step V19.2, J4): one of its
    -- arguments, which keeps its origin, or else this call's (step P22.1, R1 and R3).
    let returnsFn ← inCtx do
      let f := mkConst c (ci.levelParams.map fun _ => Level.zero)
      return (← whnf (← inferType (mkAppN f args[:n].toArray))).isForall
    unless returnsFn do return ← liftValueApp ctx (← `(($call))) args[n:].toArray none
    let argument? : Option FnBaseRec := do
      let (_, i, k) ← (← findIn liftSummaryExt env lf.lift.getPrefix).forwards.find?
        (·.1 == lf.lift.getPrefix)
      let r ← (← refs[i]?)
      return .fwd lf.lift (r.arrow + k) r.base
    let (call, base) ← match argument? with
      | some b => pure (call, b)
      | none => do
        let st ← get
        if !st.markCalls then pure (call, FnBaseRec.ret lf.lift .unplaced) else
          set { st with marks := st.marks + 1 }
          pure (markCall st.marks call, .ret lf.lift (.mark st.marks))
    return ← liftValueApp ctx (← `(($call))) args[n:].toArray (some { base, arrow := 0 })
  liftRigid ctx c ci args instTy

/-- Tier 2 (J5, TASK-3i I7): a call of a function with no lift is emitted inline as
`KicsLean.rigid1/2/3 f lvl x₁ …`: each argument is made known (narrowed if it is a hole, at
fuel `lvl`), then `f` runs unchanged on plain values, and its result is embedded. Implicit and
instance arguments are left to elaboration; the explicit ones, one to three, are the lifted
arguments, each let-bound once (K8, K9), so a shared argument is narrowed once. A partial
application becomes a function value over the missing arguments.

**Preconditions** (TASK-E1, E1.5, decision K8′). A callee whose last explicit binder is a proof
of a decidable proposition `p a` (or `p a b`) over its one or two value arguments is emitted as
`KicsLean.rigidDec f lvl x` (or `rigidDec2`): the proposition is decided on each ground
alternative, and a false one is `fail`. The source proof is erased (D21). The request comes in
one of two forms:

* a call with a proof argument, `f x pf` (K8's literal form; `pre? = none`);
* Lean's `if h : p x then f x h else failed` (`liftDite`, `pre? = some (p x, inst)`), since a
  logic definition can't prove anything about a nondeterministic argument (its placeholders
  are opaque). `args` then excludes the proof; the condition must be the callee's predicate
  applied to the call's arguments, compared before any unfolding (`guardDiff`; D35, TASK-E2
  K2); each value argument the condition mentions must be a local variable (so the condition
  and the call see one value); and the `if`'s instance must be the one generated code finds
  (D31). The condition is tested first (D35, TASK-E2 K1): the arguments it mentions are made
  known and it is decided before the others are made known (`rigidCond2a`, `rigidCond2b` when it
  mentions one of two arguments; `rigidDec`, `rigidDec2` when it mentions all). A supplied
  proof keeps the strict `rigidDec`/`rigidDec2` (K4).

The instance is synthesised here and must be computable and free of `Classical.choice` in
computational positions (K9). Refused with a message: a function declared tier 1 (it should
have a lift), an explicit type argument, a proof argument that isn't last, a precondition over
zero or more than two value arguments, a dependent result, more than three value arguments,
and argument or result types not connected to the runtime (J1). -/
partial def liftRigid (ctx : BodyCtx) (c : Name) (ci : ConstantInfo) (args : Array Expr)
    (instTy : Expr) (pre? : Option (Expr × Expr) := none) : LiftM Term := do
  let env ← getEnv
  if findIn tierExt env c == some .narrowing then noLiftError c
  if c == ``OfNat.ofNat then
    throwError "logic: numeric literals are not supported yet (they need native numbers, D9)"
  -- What `liftAtomOperand` and `liftResultProj?` leave: a projection that is not applied to one pair.
  if liftOwners.any (fun o => o.projections.any (·.1 == c)) then
    throwError m!"logic: `{c}` is lifted only when it is applied to a pair and its result is not applied further; open the pair with `match`"
  let fail {α : Type} (why : MessageData) : LiftM α :=
    throwError m!"logic: `{c}` is called rigidly (tier 2), but {why}"
  let shape : Except MessageData (Nat × Array Nat × Array Nat × Option Nat) ←
      inCtx <| forallTelescopeReducing ci.type fun xs body => do
    let mut vals : Array Nat := #[]
    let mut insts : Array Nat := #[]
    let mut proof? : Option Nat := none
    for i in [:xs.size] do
      let x := xs[i]!
      let t ← inferType x
      if (← x.fvarId!.getBinderInfo).isInstImplicit then insts := insts.push i
      if (← x.fvarId!.getBinderInfo).isExplicit then
        if t.isSort then return Except.error m!"it has an explicit type argument"
        if ← Meta.isProp t then
          if i + 1 != xs.size then
            return Except.error m!"it takes a proof argument that is not its last argument \
              (a precondition must be the last argument, TASK-E1 E1.5)"
          proof? := some i
        else
          vals := vals.push i
    for j in [:xs.size] do
      if proof? == some j then continue
      let tj ← inferType xs[j]!
      if vals.any fun i => tj.containsFVar xs[i]!.fvarId! then
        return Except.error m!"a later argument's type depends on an argument"
    if let some pi := proof? then
      if body.containsFVar xs[pi]!.fvarId! then
        return Except.error m!"its result type depends on its proof argument"
    if vals.any fun i => body.containsFVar xs[i]!.fvarId! then
      return Except.error m!"its result type depends on an argument"
    if proof?.isSome then
      unless vals.size == 1 || vals.size == 2 do
        return Except.error m!"its precondition is over {vals.size} value arguments \
          (`rigidDec` and `rigidDec2` take one or two)"
    if (← whnf body).isForall then
      return Except.error m!"it returns a function"
    return Except.ok (xs.size, vals, insts, proof?)
  let (nb, vals, insts, proof?) ← match shape with
    | .ok r => pure r
    | .error m => fail m
  unless vals.size ≤ 3 do fail m!"it has {vals.size} value arguments (at most 3)"
  if pre?.isSome && proof?.isNone then
    fail m!"it takes no proof argument, so `if h : …` has nothing to check"
  -- The arguments that are not proofs.
  let nArgs := match proof? with
    | some pi => pi
    | none => nb
  if proof?.isSome && pre?.isNone && args.size < nb then
    fail m!"it has a precondition, and a call of it must give every argument"
  -- The generated call names only `c` and leaves every implicit and instance argument to
  -- elaboration. Each must come out as the source call's own argument (up to definitional
  -- equality), or the generated code would silently call a different function.
  if let some (i, a, why) ← inCtx (rebuiltMismatch c args[:min args.size nArgs] nArgs proof?.isSome) then
    let what := if insts.contains i then "instance argument" else "implicit argument"
    fail m!"its {what}{indentExpr a}\n{why}"
  -- The precondition, its instance (K9) and, for `if h :`, agreement with the condition (D31).
  -- `mentions[j]`: whether the precondition mentions the `j`-th value argument.
  let mut mentions : Array Bool := #[]
  if let some pi := proof? then
    let (pAbs, iAbs) ← match ← inCtx (preconditionOf c args vals pi) with
      | .ok r => pure r
      | .error m => fail m
    mentions ← vals.mapM fun i => inCtx <| forallTelescopeReducing ci.type fun xs _ => do
      let t ← inferType xs[pi]!
      return t.containsFVar xs[i]!.fvarId!
    if pre?.isSome && !mentions.any id then
      fail m!"the condition of `if h :` mentions none of its value arguments, and such a \
        condition is not supported (TASK-E2)"
    if let some (cond, dInst) := pre? then
      let vargs := vals.map (args[·]!)
      for (i, m) in vals.zip mentions do
        if m && !args[i]!.consumeMData.isFVar then
          fail m!"the condition of `if h :` is about the argument{indentExpr args[i]!}\nwhich is \
            not a local variable: bind it with `let` first, so the condition and the call see one value"
      -- D35, TASK-E2 K2: the condition is the callee's predicate at these arguments, compared
      -- before any unfolding (instance arguments at reducible transparency), so that a hidden
      -- demand such as `p (g b failed)` with `g` reducing to `b` is never dropped.
      let pHere := pAbs.beta vargs
      if let some (x, y) ← inCtx (guardDiff cond pHere) then
        fail (← inCtx (addMessageContext m!"the condition of `if h :`{indentExpr cond}\nis not \
          its precondition at these arguments{indentExpr pHere}\nbefore unfolding (D35): its \
          subterm{indentExpr x}\nstands where the precondition has{indentExpr y}"))
      let iHere := iAbs.beta vargs
      unless ← inCtx (isDefEq dInst iHere) do
        fail (← inCtx (addMessageContext m!"the `Decidable` instance of `if h :`{indentExpr dInst}\nis \
          not the one generated code would find:{indentExpr iHere}"))
  -- Every value argument's type and the result type must be connected (J1).
  let connected (t : Expr) : LiftM Bool := do
    let t ← inCtx (whnf t)
    return match t.getAppFn.constName? with
      | some n => (findIn connectionExt env n).isSome
      | none => false
  let givens := vals.filter (· < args.size)
  for i in givens do
    let t ← inCtx (inferType args[i]!)
    unless ← connected t do fail m!"an argument type is not connected to the runtime (J1):{indentExpr t}"
  let restTy ← inCtx <| forallTelescopeReducing instTy fun ys r => do
    let mut tys := #[]
    for y in ys do tys := tys.push (← inferType y)
    return (tys, r)
  -- With a precondition the call is complete, and only the proof can remain in `instTy`.
  unless proof?.isSome do
    for t in restTy.1 do
      unless ← connected t do fail m!"an argument type is not connected to the runtime (J1):{indentExpr t}"
  unless ← connected restTy.2 do
    fail m!"its result type is not connected to the runtime (J1):{indentExpr restTy.2}"
  modifyEnv fun env => rigidCalleeExt.addEntry env (c, ())
  let f := mkCIdent c
  let mk (as : Array Term) : LiftM Term := do
    if proof?.isSome then
      -- K4: a supplied proof keeps the strict call. D35, TASK-E2 K1: `if h :` makes known the
      -- arguments its condition mentions first, decides, and only then the others.
      if pre?.isNone || mentions.all id then
        if as.size == 1 then `(KicsLean.rigidDec $f $ctx.lvl $as*)
        else `(KicsLean.rigidDec2 $f $ctx.lvl $as*)
      else if mentions == #[true, false] then `(KicsLean.rigidCond2a $f $ctx.lvl $as*)
      else `(KicsLean.rigidCond2b $f $ctx.lvl $as*)
    else match as.size with
    | 0 => `(KicsLean.embed $f)
    | 1 => `(KicsLean.rigid1 $f $ctx.lvl $as*)
    | 2 => `(KicsLean.rigid2 $f $ctx.lvl $as*)
    | _ => `(KicsLean.rigid3 $f $ctx.lvl $as*)
  if args.size < nArgs then
    let explicitPos := fun (i : Nat) => vals.contains i
    let givens := args.mapIdx fun i a => (a, explicitPos i)
    return ← partialApp ctx givens instTy (nb - args.size) fun _ _ as => mk as
  let mut binds : Array (Ident × Term × Term) := #[]
  let mut as : Array Term := #[]
  for i in vals do
    let a := args[i]!
    if a.consumeMData.isFVar then
      as := as.push (← liftExpr ctx a)
    else
      let aTy ← inCtx (inferType a)
      let x ← newLocal `r aTy .captured
      binds := binds.push (← localIdent x, ← liftTy aTy, ← liftExpr ctx a)
      as := as.push ⟨(← localIdent x).raw⟩
  let call ← mkLets binds (← mk as)
  let rest := if pre?.isSome then #[] else args[nb:].toArray
  liftValueApp ctx (← `(($call))) rest none

/-- `if h : p then t h else e h` (`dite`) in logic code: supported only as the request to check
a tier 2 callee's precondition (TASK-E1, E1.5, decision K8′), `if h : p x then f x h else
failed`, which `liftRigid` emits as `rigidDec`/`rigidDec2`. Any other shape is refused with a
message; the general lift of `if h :` (DESIGN, "Decidable p becomes the lifted Bool") is a
separate work item. -/
partial def liftDite (ctx : BodyCtx) (args : Array Expr) : LiftM Term := do
  let failD {α : Type} (why : MessageData) : LiftM α :=
    throwError m!"logic: `if h : … then … else …` is supported only as a checked precondition, \
      `if h : p x then f x h else failed` with `f` called rigidly (TASK-E1 E1.5), but {why}"
  unless args.size == 5 do failD m!"it is applied to further arguments or is incomplete"
  let cond := args[1]!
  let dInst := args[2]!
  let .lam _ _ eb _ := args[4]!.consumeMData | failD m!"its else branch is not `failed`"
  let eb := eb.consumeMData
  unless eb.getAppFn.consumeMData.isConstOf ``Logic.failed && eb.getAppNumArgs == 2 &&
      !eb.hasLooseBVars do
    failD m!"its else branch is not `failed` (a general `if h :` is not supported yet)"
  let .lam _ _ tb _ := args[3]!.consumeMData | failD m!"its then branch is not a call"
  let tb := tb.consumeMData
  let .const f _ := tb.getAppFn.consumeMData | failD m!"its then branch is not a call of a named function"
  let targs := tb.getAppArgs
  unless targs.size > 0 && targs.back!.consumeMData == .bvar 0 do
    failD m!"its then branch doesn't pass `h` as the last argument of `{f}`"
  let targs := targs.pop
  if targs.any (·.hasLooseBVars) then failD m!"its then branch uses `h` other than as the proof argument"
  let env ← getEnv
  if (findIn liftedFunExt env f).isSome || ctx.group.members.any (·.source == f) ||
      env.isConstructor f then
    failD m!"`{f}` is not called rigidly (tier 2)"
  let ci ← getConstInfo f
  let instTy ← inCtx (instantiateForall ci.type targs)
  liftRigid ctx f ci targs instTy (pre? := some (cond, dInst))

/-- Lifts a case tree below a unit's root. -/
partial def liftTree (ctx : BodyCtx) (t : CaseTree) : LiftM Term := do
  match t with
  | .leaf e => liftExpr ctx e
  | .bindDiscr x sub =>
    let some d := (← get).exprDiscrs[x.fvarId!]? | throwError "lift: unknown discriminant {x}"
    let d' ← liftExpr ctx d
    let sub' ← liftTree ctx sub
    `(let $(← localIdent x) : $(← localTy x) := $d'; $sub')
  | .node id x _ _ =>
    if let some aux := (← get).flattened[id]? then
      let some u := ctx.group.units.find? (·.name == aux)
        | throwError "lift: planned auxiliary {aux} is not in the group"
      let ps' ← u.params.mapM fun p => do
        match u.susp.find? (·.1 == p) with
        | some (_, call) => `(fun (_ : Unit) => $(← liftExpr ctx call))
        | none => liftExpr ctx p
      let sArg : Array Term := ctx.supply?.map (fun (s : Ident) => (⟨s.raw⟩ : Term)) |>.toArray
      let sArg := if ctx.group.supply then sArg else #[]
      if ctx.group.supply then noteUse ctx.lam? none (.aux aux) ctx.origin?
      let cs ← ctx.group.closures.mapM localIdent
      unitApp aux `G (idTerms ctx.ks ++ #[(⟨ctx.lvl.raw⟩ : Term)] ++ sArg ++ idTerms cs ++ ps' ++
        #[(⟨(← localIdent x).raw⟩ : Term)])
    else
      closureMatcher ctx t

/-- A fuel-indexed matcher whose leaves are closures built here (D3). An expression
discriminant was bound once with `let` where its `match` is (`CaseTree.bindDiscr`, D27). -/
partial def closureMatcher (ctx : BodyCtx) (t : CaseTree) : LiftM Term := do
  let .node _ x _ _ := t | throwError "lift: closureMatcher on a leaf"
  let (mtree, cls) ← splitMatcher x t
  let some e0 := (leavesOf t)[0]? | throwError "lift: empty tree"
  let resTy ← inCtx (inferType e0)
  let name ← freshUnitName ctx.baseName "M"
  -- a closure matcher runs one leaf per path (D3): recorded for the validator (step V18.1)
  modify fun st => { st with summary := { st.summary with consumers := st.summary.consumers.push name } }
  let mu : LUnit := { name, struct := x, params := #[], structPos := 0, tree := mtree, resTy }
  genGroup { members := #[], units := #[mu], closures := cls.map (·.1), supply := false } 0
  -- The closures, built in the caller so that recursive calls stay under its match.
  let closureTerms ← cls.mapM fun (_, vars, sub) => do
    let body ← liftTree ctx sub
    noteLambda vars
    if vars.isEmpty then `(fun (_ : Unit) => $body) else do
      let bs ← vars.mapM fun v => do
        `(Parser.Term.funBinder| ($(← localIdent v) : $(← localTy v)))
      `(fun $bs* => $body)
  unitApp name `L (#[(⟨ctx.lvl.raw⟩ : Term)] ++ closureTerms ++ #[(⟨(← localIdent x).raw⟩ : Term)])

/-- The root match of a unit: `fun x => match x with …`, with the extra alternatives. -/
partial def liftRootAlts (ctx : BodyCtx) (ui : Nat) : LiftM Term := do
  let u := ctx.group.units[ui]!
  let .node _ _ ind branches := u.tree | throwError "lift: unit without a root match"
  let some tinfo := findIn liftedTypeExt (← getEnv) ind
    | throwError "lift: type `{ind}` has no lifted type (use `deriving instance Lifted for {ind}`)"
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for (ctor, fields, sub) in branches do
    let lc ← liftedCtor ctor
    let body ← liftTree ctx sub
    let fieldIds ← fields.mapM localIdent
    let pat : Term ← if fieldIds.isEmpty then `($(mkCIdent lc)) else `($(mkCIdent lc) $fieldIds*)
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat => $body))
  let sArg : Array Term := if ctx.group.supply then ctx.supply?.map (fun (s : Ident) => (⟨s.raw⟩ : Term)) |>.toArray else #[]
  let cs ← ctx.group.closures.mapM localIdent
  let ps ← u.params.mapM localIdent
  let some k := ctx.ks[ui]? | throwError "lift: missing continuation"
  let recur := fun (t : Term) => do
    unitApp u.name `G (idTerms ctx.ks ++ #[(⟨ctx.lvl.raw⟩ : Term)] ++ sArg ++ idTerms cs ++ idTerms ps ++ #[t])
  let narrowK := fun (i : Term) => do
    `($(mkCIdent tinfo.narrow) $i ($k $sArg* $ps*))
  alts := alts ++ (← Shape.extraAlts tinfo.lifted recur narrowK)
  let x ← freshIdent `x
  `(fun $x:ident => match $x:ident with $alts:matchAlt*)

/-- Generates the `G` and `L` declarations of a group; the first `mainCount` units are the
main units of `g.members` (their `L` takes the original argument order). -/
partial def genGroup (g : LGroup) (mainCount : Nat) : LiftM Unit := do
  -- Plan flattening first, so the set of units (and continuations) is known.
  let mut units := g.units
  let mut i := 0
  while h : i < units.size do
    units := units ++ (← planUnit g.members units[i])
    i := i + 1
  -- the flattened auxiliaries run one suspended leaf per path (D3): recorded for the validator
  -- (step V18.1)
  let aux := (units.extract g.units.size units.size).map (·.name)
  modify fun st => { st with summary := { st.summary with consumers := st.summary.consumers ++ aux } }
  let g := { g with units }
  let names := units.map (·.name)
  modify fun st => if mainCount == 0 then { st with siteGroups := st.siteGroups.push names }
    else { st with mainGroup? := some names }
  let ks ← units.mapM fun _ => freshIdent `k
  let knots ← units.mapM fun _ => return ParamRef.made (← freshOrigin .knot)
  let fuel ← freshOrigin .fuel
  let supplies ← if g.supply then pure #[ParamRef.made (← freshOrigin .supply)] else pure #[]
  let lvl ← freshIdent `lvl
  let s ← freshIdent `s
  let ctx : BodyCtx := { group := g, ks, lvl, supply? := if g.supply then some s else none
                         baseName := g.units[0]!.name }
  let sigTypes ← inCtx do
    let mut ts := #[]
    for u in units do
      ts := ts.push u.resTy |>.push (← inferType u.struct)
      for p in u.params do ts := ts.push (← inferType p)
    for c in g.closures do ts := ts.push (← inferType c)
    return ts
  let tps ← typeParamBinders sigTypes
  let used ← typeParamsIn sigTypes
  for u in units do modify fun st => { st with unitTps := st.unitTps.insert u.name used }
  -- The origin of each declaration's parameters, in the order of the binders below (step P20.1).
  let insts ← used.mapM fun _ => return ParamRef.made (← freshOrigin .inst)
  let locs := fun (xs : Array Expr) => xs.map fun x => ParamRef.loc x.fvarId!
  for h : ui in [:units.size] do
    let u := units[ui]
    let st ← get
    let own := (st.ownTypeParams.find? u.name).getD st.typeParams
    let tps := used.map fun t => ((st.typeParams.idxOf? t).bind (own[·]?)).getD t
    let shared := locs tps ++ insts
    let rest := supplies ++ locs g.closures
    noteParams (u.name ++ `G) (shared ++ knots ++ #[.made fuel] ++ rest ++ locs (u.params.push u.struct))
    noteParams (u.name ++ `L) (shared ++ #[.made fuel] ++ rest ++
      locs (argOrder (ui < mainCount) u.structPos u.struct u.params))
  let kBinders ← (units.zip ks).mapM fun (u, k) => do
    `(Parser.Term.bracketedBinderF| ($k : $(← unitKType u g.supply)))
  let sBinder ← if g.supply then pure #[← `(Parser.Term.bracketedBinderF| ($s : KicsLean.Supply))] else pure #[]
  let cBinders ← g.closures.mapM fun c => do
    `(Parser.Term.bracketedBinderF| ($(← localIdent c) : $(← localTy c)))
  let mut gDecls : Array (TSyntax `command) := #[]
  if g.supply then
    modify fun st => { st with summary := { st.summary with units := st.summary.units ++ names } }
  let outerUnit := (← get).curUnit
  for h : ui in [:units.size] do
    let u := units[ui]
    modify fun st => { st with curUnit := u.name }
    let body ← liftRootAlts { ctx with params := u.params.map (·.fvarId!) } ui
    modify fun st => { st with curUnit := outerUnit }
    let pBinders ← u.params.mapM fun p => do
      `(Parser.Term.bracketedBinderF| ($(← localIdent p) : $(← localTy p)))
    let sT ← liftTy (← inCtx (inferType u.struct))
    let rT ← liftTy u.resTy
    gDecls := gDecls.push (← `(command|
      def $(mkIdent (u.name ++ `G)):ident $tps:bracketedBinder* $kBinders:bracketedBinder*
          ($lvl : Nat) $sBinder:bracketedBinder* $cBinders:bracketedBinder* $pBinders:bracketedBinder* :
          $sT → $rT := $body))
  emit (mkMutual gDecls)
  -- Fuel wrappers.
  let n ← freshIdent `n
  let m ← freshIdent `m
  let sIds : Array Ident := if g.supply then #[s] else #[]
  let cIds ← g.closures.mapM localIdent
  let sFun ← if g.supply then pure #[← `(Parser.Term.funBinder| ($s : KicsLean.Supply))] else pure #[]
  let cFun ← g.closures.mapM fun c => do
    `(Parser.Term.funBinder| ($(← localIdent c) : $(← localTy c)))
  let lOrder := fun {α : Type} (ui : Nat) (u : LUnit) (st : α) (ps : Array α) =>
    argOrder (ui < mainCount) u.structPos st ps
  let cutKs ← units.mapM fun v => do
    let arity := (if g.supply then 1 else 0) + v.params.size + 1
    let holes ← (List.replicate arity ()).toArray.mapM fun _ => `(Parser.Term.funBinder| _)
    `(fun $holes* => KicsLean.NonDet.cut)
  let nextKs ← units.mapIdxM fun vi v => do
    let vps : Array Ident ← v.params.mapM fun _ => freshIdent `p
    let vx : Ident ← freshIdent `x
    let vargs : Array Term := (lOrder vi v vx vps).map fun i => ⟨i.raw⟩
    let sB ← if g.supply then pure #[← `(Parser.Term.funBinder| ($s : KicsLean.Supply))] else pure #[]
    let pB ← vps.mapM fun p => `(Parser.Term.funBinder| $p:ident)
    let call ← unitApp v.name `L (#[(⟨m.raw⟩ : Term)] ++ idTerms sIds ++ idTerms cIds ++ vargs)
    `(fun $sB* $pB* $vx:ident => $call)
  let mut lDecls : Array (TSyntax `command) := #[]
  for h : ui in [:units.size] do
    let u := units[ui]
    let ps ← u.params.mapM localIdent
    let st ← localIdent u.struct
    let ordered := lOrder ui u u.struct u.params
    let binders ← ordered.mapM fun p => do
      `(Parser.Term.funBinder| ($(← localIdent p) : $(← localTy p)))
    let mut lType ← liftTy u.resTy
    for p in ordered.reverse do
      lType ← `($(← localTy p) → $lType)
    for c in g.closures.reverse do
      lType ← `($(← localTy c) → $lType)
    if g.supply then lType ← `(KicsLean.Supply → $lType)
    let rest : Array Term := idTerms sIds ++ idTerms cIds ++ idTerms ps ++ #[(⟨st.raw⟩ : Term)]
    let zero ← `(0)
    let succ ← `($m + 1)
    let call0 ← unitApp u.name `G (cutKs ++ #[zero] ++ rest)
    let callS ← unitApp u.name `G (nextKs ++ #[succ] ++ rest)
    lDecls := lDecls.push (← `(command|
      def $(mkIdent (u.name ++ `L)):ident $tps:bracketedBinder* : Nat → $lType :=
        fun $n:ident => match $n:ident with
          | 0 => fun $sFun* $cFun* $binders* => $call0
          | $m + 1 => fun $sFun* $cFun* $binders* => $callS))
  emit (mkMutual lDecls)
  modify fun st => { st with generated := st.generated ++ units.flatMap fun u => #[u.name ++ `G, u.name ++ `L] }

/-- The type of a unit's continuation: `[Supply →] params → S.L → R.L`. -/
partial def unitKType (u : LUnit) (supply : Bool) : LiftM Term := do
  let mut r ← `($(← liftTy (← inCtx (inferType u.struct))) → $(← liftTy u.resTy))
  for p in u.params.reverse do
    r ← `($(← localTy p) → $r)
  if supply then r ← `(KicsLean.Supply → $r)
  return r

/-- The group's type parameters that occur in `tys`. -/
partial def typeParamsIn (tys : Array Expr) : LiftM (Array Expr) := do
  let tys ← tys.mapM instantiateMVars
  return (← get).typeParams.filter fun t => tys.any (·.containsFVar t.fvarId!)

/-- `{α : Type} [NonDet α]` for the group's type parameters that occur in `tys` (a matcher may
not mention all of them, and an unused `[NonDet α]` can't be inferred; REPORT-3x finding 11). -/
partial def typeParamBinders (tys : Array Expr) : LiftM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let tps ← typeParamsIn tys
  let mut bs := #[]
  for t in tps do
    bs := bs.push (← `(Parser.Term.bracketedBinderF| {$(← localIdent t) : Type}))
  for t in tps do
    bs := bs.push (← `(Parser.Term.bracketedBinderF| [KicsLean.NonDet $(← localIdent t)]))
  return bs

end

/-! ## Entry point -/

/-- The typing context of each source `f` of a lifted group (step N1), when every site is known:
`f.ctxR` reads a root path from the outermost site inward (`Supply.site` puts the newest site
first, so `f.ctx p := f.ctxR p.reverse`). A choice's site is a branch site, a logic variable's
site is a data root of its type's type code, and a call's site continues in the callee's context;
everything else has none. -/
def emitTypingCtx (sources : Array Name) : LiftM Unit := do
  if (← get).noCtx?.isSome then return
  let kinds := (← get).siteKinds
  for src in sources do
    let self := mkIdent (src ++ `ctxR)
    let r ← freshIdent `r
    let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    for (n, k) in kinds do
      let alt ← match k with
        | .branch => `(Parser.Term.matchAltExpr| | $(quote n), [] => some KicsLean.Site.branch)
        | .data st => `(Parser.Term.matchAltExpr| | $(quote n), [] => some (KicsLean.Site.data $st))
        | .callSelf => `(Parser.Term.matchAltExpr| | $(quote n), $r:ident => $self $r)
        | .callExt g => `(Parser.Term.matchAltExpr| | $(quote n), $r:ident => $(mkCIdent g) $r)
      alts := alts.push alt
    alts := alts.push (← `(Parser.Term.matchAltExpr| | _, _ => none))
    let p ← freshIdent `p
    let m ← freshIdent `m
    let rest ← freshIdent `rest
    emit (← `(command|
      /-- The typing context of the lifted definition, read from the outermost site (step N1). -/
      def $self:ident : List Nat → Option KicsLean.Site
        | [] => none
        | $m:ident :: $rest:ident => match $m:ident, $rest:ident with $alts:matchAlt*))
    emit (← `(command|
      /-- The typing context of the lifted definition (step N1). -/
      def $(mkIdent (src ++ `ctx)):ident : KicsLean.TypingCtx := fun $p => $self (List.reverse $p)))
    modify fun st => { st with generated := st.generated ++ #[src ++ `ctxR, src ++ `ctx] }

/-- The longest scrutinee a reason shows whole (step P22.2). -/
def scrutineeWidth : Nat := 60

/-- The matches of a definition's value with what each inspects (step P22.2, R5), in the source's order:
a match before those inside it. The positions are `SourceMatch.pos`'s. -/
partial def matchScrutinees (e : Expr) (pos : SubExpr.Pos) : MetaM (Array (SubExpr.Pos × String)) := do
  match e with
  | .mdata _ b => matchScrutinees b pos
  | .proj _ _ b => matchScrutinees b pos.pushProj
  | .lam n t b bi => withLocalDecl n bi t fun x => matchScrutinees (b.instantiate1 x) pos.pushBindingBody
  | .letE n t v b _ => do
    let out ← matchScrutinees v pos.pushLetValue
    return out ++ (← withLetDecl n t v fun x => matchScrutinees (b.instantiate1 x) pos.pushLetBody)
  | .app .. =>
    let args := e.getAppArgs
    let up (k : Nat) : SubExpr.Pos := k.fold (init := pos) fun _ _ p => p.pushAppFn
    let mut out := #[]
    let mut motive? := none
    if let some m ← matchMatcherApp? e then
      motive? := some m.params.size
      let texts ← m.discrs.mapM fun d => return (← ppExpr d).pretty (width := 1000000)
      let text := ", ".intercalate texts.toList
      let text := if text.length ≤ scrutineeWidth then text else (text.take scrutineeWidth).copy ++ "…"
      out := out.push (up m.remaining.size, text)
    out := out ++ (← matchScrutinees e.getAppFn (up args.size))
    for h : i in [:args.size] do
      if motive? == some i then continue
      out := out ++ (← matchScrutinees args[i] (up (args.size - 1 - i)).pushAppArg)
    return out
  | _ => return #[]

/-- What a reason calls each match of a definition's value (step P22.2, R5), by position. -/
def matchTextsOf (value : Expr) : MetaM (Array (SubExpr.Pos × MatchText)) := do
  let all ← matchScrutinees value .root
  return all.mapIdx fun i (pos, scrutinee) =>
    let same := fun (x : SubExpr.Pos × String) => x.2 == scrutinee
    (pos, { scrutinee, ordinal := (all.extract 0 i).countP same, total := all.countP same })

/-- Lifts `src` and its mutual group. Returns the recorded entries; the commands are in the
state. -/
def liftGroupM (src : Name) (tagged : Bool := true) : LiftM (Array (Name × LiftedFun)) := do
  let env ← getEnv
  if (WF.eqnInfoExt.find? env src).isSome then
    throwError "logic: `{src}` uses well-founded recursion; tier 1 needs structural recursion (D20: declare it `logic_rigid`)"
  let (names, eqn?) := match Structural.eqnInfoExt.find? env src with
    | some info => (info.declNames, some info)
    | none => (#[src], none)
  if eqn?.isNone then
    if let some _ := (← getConstInfo src).value? then pure ()
    else throwError "logic: `{src}` has no definition to lift"
  -- Step P20.1: the definitions a binder of the source can belong to.
  let sources ← names.mapM fun n => do
    let v? := ((Structural.eqnInfoExt.find? env n).map (·.value)) <|> (← getConstInfo n).value?
    return (publicName env n, (v?.map leadingFuns).getD 0)
  modify fun st => { st with owner := publicName env src, members := sources }
  -- Step P22.2: what a reason calls each match.
  if tagged then
    for n in names do
      let v? := ((Structural.eqnInfoExt.find? env n).map (·.value)) <|> (← getConstInfo n).value?
      if let some v := v? then
        for (pos, text) in ← matchTextsOf v do
          modify fun st => { st with matchTexts := st.matchTexts.insert (publicName env n, pos.asNat) text }
  let mut members : Array Member := #[]
  let mut mains : Array LUnit := #[]
  let mut plains : Array (Name × Array Expr × Expr) := #[]
  let mut bodies : Array Expr := #[]
  let mut arities : NameMap Nat := {}
  for n in names do
    let ci ← getConstInfo n
    let (lparams, value, recArg?) ← match Structural.eqnInfoExt.find? env n with
      | some info => pure (info.levelParams, info.value, some info.recArgPos)
      | none => match ci.value? with
        | some v => pure (ci.levelParams, v, none)
        | none => throwError "logic: `{n}` has no definition"
    let value := value.instantiateLevelParams lparams (lparams.map fun _ => Level.zero)
    -- Step P20.1: each source binder carries its position until `newLocal` records it.
    let value := if tagged then tagBinders ((names.idxOf? n).getD 0) value else value
    let (xs, body) ← introLambdas value .eta
    let body ← betaVars body
    -- A point-free body (`zipWith Prod.mk`) is eta-expanded when that binds nothing, and only
    -- up to the end of its head's first lambda group (`etaBound`, D27): a function that group
    -- returns stays a value, so the definition keeps the head's application boundaries.
    let (xs, body) ← do
      let bty ← inCtx (do whnf (← inferType body))
      match bty.isForall, (← matcherTree body).isNone && isValueExpr env body, etaBound env body with
      | true, true, some k =>
        let lam ← inCtx <| forallBoundedTelescope (← inferType body) k fun ys _ =>
          mkLambdaFVars ys (mkAppN body ys)
        let (ys, body') ← introLambdas (untagLeading k lam) .eta (some k)
        pure (xs ++ ys, ← betaVars body')
      | _, _, _ => pure (xs, body)
    arities := arities.insert n xs.size
    -- Leading type parameters (shared across the group).
    let mut ntp := 0
    for x in xs do
      if (← inCtx (inferType x)).isSort then ntp := ntp + 1 else break
    let tps := xs[:ntp].toArray
    let st ← get
    let (vals, body) ← if st.typeParams.isEmpty then do
        modify fun s => { s with typeParams := tps }
        pure (xs[ntp:].toArray, body)
      else do
        unless st.typeParams.size == tps.size do
          throwError "logic: members of a group with different type parameters"
        let sub := fun (e : Expr) => e.replaceFVars tps st.typeParams
        let mut vals := #[]
        let mut body := body
        for x in xs[ntp:] do
          let x' ← newLocal (← inCtx x.fvarId!.getUserName) (sub (← inCtx (inferType x))) .eta
          copyOrigin x x'
          body := body.replaceFVar x x'
          vals := vals.push x'
        pure (vals, sub body)
    for x in vals do
      if (← inCtx x.fvarId!.getBinderInfo).isInstImplicit then
        throwError "logic: instance arguments are not supported ({n})"
    -- A type parameter that only the body mentions can't be inferred where the lifted function
    -- is called: calls pass type arguments implicitly, by unification with the signature.
    let sig ← inCtx do return (← vals.mapM inferType).push (← inferType body)
    for t in (← get).typeParams do
      if body.containsFVar t.fvarId! && !sig.any (·.containsFVar t.fvarId!) then
        throwError "logic: type parameter `{← inCtx t.fvarId!.getUserName}` of `{publicName env n}` occurs only in its body, so calls of the lifted function could not infer it; mention it in the signature"

    bodies := bodies.push body
    let resTy ← inCtx (inferType body)
    let unitName := publicName env n
    modify fun s => { s with ownTypeParams := s.ownTypeParams.insert unitName tps }
    let tree? ← matcherTree body
    let pos? := match tree? with
      | some (.node _ x _ _) => vals.findIdx? (· == x)
      | _ => none
    match tree?, pos?, recArg? with
    | some tree, some pos, _ =>
      if let some r := recArg? then
        unless r == ntp + pos do
          throwError "logic: `{n}` first cases on argument {pos}, not on its structural argument {r - ntp}"
      let .node _ x _ _ := tree | unreachable!
      members := members.push { source := n, unitName, structPos := pos, arity := vals.size,
                                numTypeParams := ntp, groupArity := xs.size }
      mains := mains.push { name := unitName, struct := x, params := (vals.toList.eraseIdx pos).toArray,
                            structPos := pos, tree, resTy }
    | _, _, some _ =>
      throwError "logic: recursive `{n}` doesn't start with a match on its structural argument"
    | _, _, none =>
      plains := plains.push (unitName, vals, body)
  let closures := (← get).closureVars
  let needSupply := bodies.any (needsSupplyExpr env arities closures)
  if !plains.isEmpty && names.size > 1 then
    throwError "logic: a mutual group with a member without a match on an argument"
  let mut entries := #[]
  if let some (unitName, vals, body) := plains[0]? then
    -- No match on an argument: `f.L lvl [s] args := body'`.
    let lvl ← freshIdent `lvl
    let s ← freshIdent `s
    let ctx : BodyCtx := { group := { members := #[], units := #[], closures := #[], supply := needSupply }
                           ks := #[], lvl, supply? := if needSupply then some s else none
                           baseName := unitName }
    -- Recorded before the body is lifted, so that the entry's group arity is known.
    let groupArity := (← get).typeParams.size + vals.size
    modify fun st => { st with curUnit := unitName }
    if needSupply then
      modify fun st => { st with summary := { st.summary with units := st.summary.units.push unitName } }
    let (body', r?) ← liftExprRef { ctx with params := vals.map (·.fvarId!) } body
    -- A unit that returns one of its parameters (step P22.1, R3).
    if let some r := (r?.map (·.origin) : Option FnRefRec) then
      if let .param k := r.base then
        if let some i ← vals.findIdxM? fun v => return (← localIdent v).getId.toString == k then
          modify fun st => { st with summary := { st.summary with
            forwards := st.summary.forwards.push (unitName, st.typeParams.size + i, r.arrow) } }
    let sigTypes := (← inCtx (vals.mapM inferType)).push (← inCtx (inferType body))
    let tps ← typeParamBinders sigTypes
    let used ← typeParamsIn sigTypes
    let mut row := used.map fun t => ParamRef.loc t.fvarId!
    for _ in used do row := row.push (.made (← freshOrigin .inst))
    row := row.push (.made (← freshOrigin .fuel))
    if needSupply then row := row.push (.made (← freshOrigin .supply))
    noteParams (unitName ++ `L) (row ++ vals.map fun v => .loc v.fvarId!)
    let sB ← if needSupply then pure #[← `(Parser.Term.bracketedBinderF| ($s : KicsLean.Supply))] else pure #[]
    let vB ← vals.mapM fun v => do
      `(Parser.Term.bracketedBinderF| ($(← localIdent v) : $(← localTy v)))
    emit (← `(command| def $(mkIdent (unitName ++ `L)):ident $tps:bracketedBinder* ($lvl : Nat)
      $sB:bracketedBinder* $vB:bracketedBinder* : $(← liftTy (← inCtx (inferType body))) := $body'))
    modify fun st => { st with generated := st.generated.push (unitName ++ `L) }
    entries := entries.push (src, { source := src, lift := unitName ++ `L, supply := needSupply, groupArity })
  else
    -- Step A9.1: found in the trees as the source has them, refused when nothing else is.
    -- Step A10.2: what else the generated level may not justify is noted, for `liftGroup`.
    let found ← mains.filterMapM fun u => do
      let some caller := members.find? (·.unitName == u.name) | return none
      return some (caller.source, ← callFindings members u.struct u.tree)
    genGroup { members, units := mains, closures := #[], supply := needSupply } mains.size
    for mb in members do
      entries := entries.push (mb.source, { source := mb.source, lift := mb.unitName ++ `L,
                                            supply := needSupply, groupArity := mb.groupArity })
    if found.any fun (_, r) => !r.short.isEmpty || !r.notes.isEmpty || r.besideComputed then
      let values ← names.mapM fun n => do
        let v? := ((Structural.eqnInfoExt.find? env n).map (·.value)) <|> (← getConstInfo n).value?
        return (n, v?.getD (mkConst n))
      for (caller, r) in found do
        if let some call := r.short[0]? then
          throwError .tagged namedRefusal (← shortCallMessage caller members values call)
      for (caller, r) in found do
        if (← get).recursionNote?.isNone then
          -- A note is only a text: a fault in finding it may not stop a program.
          let note? ← try inCtx (r.noteMessage? caller members values)
            catch e => if e.isRuntime || e.isInterrupt then throw e else pure none
          modify fun st => { st with recursionNote? := note? }
  emitTypingCtx (entries.map (·.2.lift.getPrefix))
  return entries

/-- Option: log the generated commands. -/
register_option cleap.showGenerated : Bool := {
  defValue := false
  descr := "log the declarations the Cleap generator emits for a lifted function" }

/-- The reading of a lifted group from the declarations it generated (R5 of doc/TASK-B1.md): joint
when one of them mentions `KicsLean.linAtom` (the only form `atom!` lifts to), or calls the lift
of another query whose reading is joint; a lift with no recorded reading counts as joint, so a
missed atom can't make the reading binding. Over-approximate: an atom that can never be
posted still makes the reading joint, which only asks for the joint statement. -/
def readingOf (env : Environment) (generated : Array Name) : Reading := Id.run do
  let gen : NameSet := (generatedExt.getState env).foldl (·.insert ·) {}
  for d in generated do
    -- Where the uses aren't known, the answer is the safe one: joint, with the cause in `viaText`.
    let .ok used := usesOf env d | return .joint d
    if used.contains ``KicsLean.linAtom then return .joint d
    for c in used do
      if generated.contains c then continue
      -- Another generated lift (`f.L`, or a match site of another group).
      if c.isStr && c.getString! == "L" && gen.contains c then
        match findIn readingExt env c.getPrefix with
        | some .binding => pure ()
        | some (.joint _) | none => return .joint c
  return .binding

/-- **The places of the marked calls in a body** (step P22.1, R1), as step V22 numbers places. `pl` is
the place of `e`, innermost step first. A `let` or a redex at the head of an application takes the
other arguments inside, as the readers do. -/
partial def markedPlaces (pl : List Nat) (e : Expr) (out : Array (Nat × List Nat)) :
    Array (Nat × List Nat) :=
  match e with
  | .mdata _ b => markedPlaces pl b (note e out)
  | .lam _ _ b _ => markedPlaces (0 :: pl) b out
  | .proj _ _ b => markedPlaces (0 :: pl) b out
  | .letE _ _ v b _ => markedPlaces (1 :: pl) b (markedPlaces (0 :: pl) v out)
  | .app .. =>
    let (head, args, out) := spine e [] out
    match head, args with
    | .lam n t b _, a :: rest => markedPlaces pl (mkAppN (.letE n t a b false) rest.toArray) out
    | .letE n t v b nd, _ =>
      markedPlaces pl (.letE n t v (mkAppN b (args.map (·.liftLooseBVars 0 1)).toArray) nd) out
    | _, _ => args.zipIdx.foldl (init := out) fun out (a, i) => markedPlaces (i :: pl) a out
  | _ => out
where
  note (e : Expr) (out : Array (Nat × List Nat)) : Array (Nat × List Nat) :=
    match markOf? e with
    | some k => out.push (k, pl.reverse)
    | none => out
  /-- The head and arguments of an application, through annotations: a mark on the way is on a call
  whose place is the whole application's. -/
  spine (e : Expr) (args : List Expr) (out : Array (Nat × List Nat)) :
      Expr × List Expr × Array (Nat × List Nat) :=
    match e with
    | .app f a => spine f (a :: args) out
    | .mdata _ b => spine b args (note e out)
    | e => (e, args, out)

/-- **Where the marked calls of one generated command are** (step P22.1, R1): the command is
elaborated once with its marks, their places are read in the bodies it declares, before any
reduction, and everything is undone. A mark that isn't at one place is left out. -/
def placeCalls (st : LiftState) (c : TSyntax `command) : CommandElabM (Array (Nat × CallOcc)) := do
  let s ← get
  try
    elabCommand c
    let env ← getEnv
    let mut found : Array (Nat × CallOcc) := #[]
    for (D, params) in st.paramRows do
      unless env.contains D && !s.env.contains D do continue
      let places ← liftTermElabM do
        let some eqn ← getUnfoldEqnFor? D (nonRec := true) | return #[]
        forallTelescope (← inferType (mkConst eqn)) fun xs b => do
          let some (_, _, r) := b.eq? | return #[]
          -- The binders past the unit's own are those of a function its body returns.
          let r ← mkLambdaFVars (xs.extract params.size xs.size) r
          return markedPlaces [] (PairGen.zetaSupplies r) #[]
      found := found ++ places.map fun (k, pl) => (k, .at D pl)
    return found.filter fun (k, _) => found.countP (·.1 == k) == 1
  catch e =>
    if e.isRuntime || e.isInterrupt then throw e
    return #[]
  finally set s

/-- Lifts `src` and its group, elaborates the result at the root namespace and records it.
Returns whether it succeeded; on failure the environment is left as it was. -/
def liftGroup (src : Name) : CommandElabM Bool := do
  if (findIn liftedFunExt (← getEnv) src).isSome then return true
  let erase := Atomic.cleap.test.eraseOrigins.get (← getOptions)
  let (entries, st) ← liftTermElabM do
    let s ← saveState
    try (liftGroupM src (tagged := !erase)).run { markCalls := !erase }
    catch e =>
      -- Step P20 (R3): the message of a refusal can show source terms, whose binders are tagged; the
      -- run without tags says it in the user's names, and decides.
      -- Step A9.1: one that names what it refuses by itself needs no second run.
      if erase || e.isRuntime || e.isInterrupt || e.toMessageData.hasTag (· == namedRefusal) then throw e
      s.restore
      (liftGroupM src (tagged := false)).run { markCalls := !erase }
  if cleap.showGenerated.get (← getOptions) then
    for c in st.out do
      logInfo m!"{← liftCoreM <| PrettyPrinter.ppCommand (unmark c)}"
  -- All or none (doc/TASK-E8.md H1): an error undoes the group; its messages stay, they say why.
  let messages0 := (← get).messages
  let errors0 := Atomic.errorCount messages0
  let named := st.summary.calls.filterMap fun | .mark k => some k | _ => none
  let placed ← Atomic.atomically <| atRoot do
    let mut placed : Std.HashMap Nat CallOcc := {}
    for c in st.out do
      if (marksIn c).any named.contains then placed := placed.insertMany (← placeCalls st c)
      elabCommand (unmark c)
    return placed
  if Atomic.errorCount (← get).messages > errors0 then
    -- Step A10.2: where Lean's only complaint is that a generated recursion doesn't end, and the walk
    -- found the call in the source, the user is told of the call.
    if let some note := st.recursionNote? then
      let new := (← get).messages.toList.drop messages0.toList.length |>.filter (·.severity == .error)
      if ← new.allM fun m => return (← m.data.toString).startsWith "fail to show termination for" then
        modify ({ · with messages := messages0 })
        throwError note
    return false
  for e in entries do
    modifyEnv fun env => liftedFunExt.addEntry env e
  -- Where the parameters and lambdas of each generated declaration come from (step P20).
  unless erase do
    for (d, r) in st.originRecords do
      if (← getEnv).contains d then modifyEnv fun env => binderOriginExt.insert env d r
  -- The origin of each query's typing context (R2 of doc/TASK-B1.md), as `emitTypingCtx` decided.
  let origin : CtxOrigin := match st.noCtx? with
    | some why => .declined why
    | none => .generated
  for e in entries do
    modifyEnv fun env => ctxOriginExt.addEntry env (e.2.lift.getPrefix, origin)
  -- What the lifter knew at each allocation, for `#logic_summary` (step V16.3).
  -- The calls it names are named by their places (step P22.1).
  let summary := st.summary.mapCalls fun
    | .mark k => placed.getD k .unplaced
    | c => c
  for e in entries do
    modifyEnv fun env => liftSummaryExt.addEntry env (e.2.lift.getPrefix, summary)
  -- The key of each unit's record (step V18.3): its body declaration and that body's hash now.
  let mod ← getMainModule
  for u in st.summary.units do
    let env ← getEnv
    let D := if env.contains (u ++ `G) then u ++ `G else u ++ `L
    let some ci := env.find? D | continue
    let some v := ci.value? | continue
    let lift := ((entries.map (·.2.lift.getPrefix)).find? (· == u)).getD
      ((entries[0]?.map (·.2.lift.getPrefix)).getD u)
    modifyEnv fun env => recordKeyExt.addEntry env (D, { lift, unit := u, module := mod, hash := v.hash })
  -- The reading of the group (R5 of doc/TASK-B1.md), syntactically: joint if a declaration the
  -- group generated mentions `linAtom`, or calls a lift whose reading is joint or unrecorded.
  let reading := readingOf (← getEnv) st.generated
  for e in entries do
    modifyEnv fun env => readingExt.addEntry env (e.2.lift.getPrefix, reading)
  recordGenerated st.generated
  -- Refinement evidence (TASK-3i I3, J2); a group outside its scope gets none. Every group
  -- gets its attempt, callees first: the match sites (innermost first), then the main group
  -- or the plain lift (step E1.1; before it, only the last group generated was attempted).
  let lifts := entries.map (·.2.lift)
  for g in st.siteGroups.reverse do emitEvidence g none (g.map (· ++ `L))
  match st.mainGroup? with
  | some g => emitEvidence g none lifts
  | none => emitEvidence #[] lifts[0]? lifts
  -- Goodness (TASK-E1, E1.3), in the same order; independent of the evidence (K11).
  for g in st.siteGroups.reverse do emitGoodness g none (g.map (· ++ `L))
  match st.mainGroup? with
  | some g => emitGoodness g none lifts
  | none => emitGoodness #[] lifts[0]? lifts
  -- Typing (step N2d): the match sites (stage 2), then a plain query (stage 1).
  for g in st.siteGroups.reverse do emitTypedGroup g
  match st.mainGroup?, lifts[0]? with
  | none, some l => if ← isQueryLift l then emitTyping l else emitTypingParam l
  | some g, _ => emitTypedGroup g
  | _, none => pure ()
  -- The bound on alternatives (step S4, A3), in the same order; independent of the rest (K11).
  for g in st.siteGroups.reverse do emitAltsGroup g
  match st.mainGroup?, lifts[0]? with
  | none, some l => if ← isQueryLift l then emitAlts l else emitAltsParam l
  | some g, _ => emitAltsGroup g
  | _, none => pure ()
  -- Legality of atom references (step S5.1, C2), in the same order; independent of the rest.
  for g in st.siteGroups.reverse do emitLegality g none (g.map (· ++ `L))
  match st.mainGroup? with
  | some g => emitLegality g none lifts
  | none => emitLegality #[] lifts[0]? lifts
  -- Pathwise key consistency (step S5.2, C3), in the same order; independent of the rest.
  for g in st.siteGroups.reverse do emitKeys g none (g.map (· ++ `L))
  match st.mainGroup? with
  | some g => emitKeys g none lifts
  | none => emitKeys #[] lifts[0]? lifts
  return true

end Cleap.Meta
