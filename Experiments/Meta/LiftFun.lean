import Experiments.Placeholders
import Experiments.Meta.LogicDef
import Experiments.Meta.LiftType

/-!
# Experiments.Meta.LiftFun: generated lifted functions (X4; D3, D8, D27, Q4)

Metaprogram module (exempt from the text check by name).

`liftGroup f` lifts the definition `f` and the rest of its mutual group, reading:

* the *pre-definition* Lean keeps for structural recursion (`Structural.eqnInfoExt`: the body
  with matchers and direct recursive calls, and the structural argument's position), or the
  definition's value when it is not recursive;
* the case tree of every matcher, by unfolding it to its `casesOn` applications (D8).

It emits, per unit (a function, a flattened auxiliary or a matcher):

* `u.G (k…) (lvl : Nat) [s : Supply] (closures…) (params…) : S.L → R.L`, a single-level match
  on the structural argument with one alternative per constructor, plus the extra alternatives
  of `Shape.extraAlts`; one continuation `k` per unit of the group, the next fuel level;
* `u.L : Nat → …`, the fuel wrapper: `0 ↦ u.G (cut…) 0`, `n + 1 ↦ u.G (·.L n…) (n + 1)`.

Case-tree nodes below the root are treated by one rule (REPORT-3x, design findings):

* a node on a field of the structural argument whose recursive calls all go to its own
  sub-fields is **flattened** into a mutual auxiliary of the same group (`half`);
* any other node (another argument, a call's result, or a field whose subtree calls the group
  on something else) becomes a **fuel-indexed matcher** `M`, a separate group whose leaves are
  closures built in the caller, so that recursive calls stay under the caller's structural
  match (`zip`, `take`, `compare`).

Supply (D11, D27): a group takes `s : Supply` when it contains a placeholder, calls a lifted
function that takes one, or applies a function-typed argument. Each such site in a body gets
`Supply.site n s` for a number `n` unique in the group. Function types `A → B` lift to
`Supply → A.L → B.L`: a function value receives its supply at each application (D27).

This is an experiment: unsupported shapes are rejected with a message naming them.
-/

open Lean Elab Command Meta

namespace Exp.Meta

/-! ## State -/

/-- A recovered case tree (D8). Nodes carry an id, so that a planned flattening can refer to
one node even when two nodes case on the same local. -/
inductive CaseTree where
  /-- `casesOn x`: one branch per constructor, with the constructor's field locals. -/
  | node (id : Nat) (x : Expr) (ind : Name) (branches : Array (Name × Array Expr × CaseTree))
  /-- A right-hand side. -/
  | leaf (e : Expr)
  deriving Inhabited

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
  deriving Inhabited

/-- A mutual group of units, generated together. -/
structure LGroup where
  members : Array Member
  units : Array LUnit
  /-- Closure locals shared by every unit of a matcher group. -/
  closures : Array Expr
  supply : Bool
  deriving Inhabited

structure LiftState where
  lctx : LocalContext := {}
  /-- Syntax names of locals. -/
  names : Std.HashMap FVarId Name := {}
  usedNames : NameSet := {}
  /-- Locals that are matcher closures (applied without a supply). -/
  closureVars : FVarIdSet := {}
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
  counter : Nat := 0
  sites : Nat := 0
  nodeIds : Nat := 0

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

/-- A new local of type `ty`, kept in the lifting context. -/
def newLocal (n : Name) (ty : Expr) : LiftM Expr := do
  let fid ← mkFreshFVarId
  let nm ← freshSynName n
  modify fun s => { s with lctx := s.lctx.mkLocalDecl fid n ty, names := s.names.insert fid nm }
  return .fvar fid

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

/-- Instantiates up to `max?` leading lambdas of `e` with new locals. -/
def introLambdas (e : Expr) (max? : Option Nat := none) : LiftM (Array Expr × Expr) := do
  let mut xs : Array Expr := #[]
  let mut e := e
  repeat
    if let some m := max? then
      if xs.size ≥ m then break
    match e with
    | .lam n ty b _ =>
      let x ← newLocal n (ty.instantiateRev xs)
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

/-- Lifts a type to syntax. Type parameters stand for themselves; `T args ↦ T.L args'`;
`A → B ↦ Supply → A' → B'` (D27) unless `closure` is set. -/
partial def liftTy (t : Expr) (closure := false) : LiftM Term := do
  let t ← instantiateMVars t
  if t.isConstOf ``Unit then return ← `(Unit)
  if t.isFVar then
    if (← get).typeParams.contains t then return ← localIdent t
    throwError "lift: cannot lift the type {t}"
  if t.isArrow then
    let (doms, body) ← inCtx <| forallTelescope t fun xs body => do
      let tys ← xs.mapM inferType
      let dep := fun (e : Expr) => e.hasAnyFVar (fun v => xs.any (·.fvarId! == v))
      if tys.any dep || dep body then throwError "lift: dependent function type {t}"
      return (tys, body)
    let mut r ← liftTy body
    for d in doms.reverse do
      r ← `($(← liftTy d) → $r)
    if closure then return r
    return ← `(Exp.Supply → $r)
  match t.getAppFn with
  | .const c _ =>
    let some info := findIn liftedTypeExt (← getEnv) c
      | throwError "lift: type `{c}` has no lifted type (use `attribute [logic] {c}`)"
    let args ← t.getAppArgs.mapM (liftTy ·)
    if args.isEmpty then return mkCIdent info.lifted
    `($(mkCIdent info.lifted) $args*)
  | _ => throwError "lift: cannot lift the type {t}"

/-- The lifted constructor of an original constructor. -/
def liftedCtor (ctor : Name) : LiftM Name := do
  let cv ← getConstInfoCtor ctor
  let some info := findIn liftedTypeExt (← getEnv) cv.induct
    | throwError "lift: type `{cv.induct}` has no lifted type (use `attribute [logic] {cv.induct}`)"
  let some (_, l) := info.ctors.find? (·.1 == ctor) | throwError "lift: no lifted {ctor}"
  return l

/-! ## Case trees (D8) -/

mutual

/-- Walks a matcher body (after beta reduction) into a case tree. A right-hand side that is
itself a matcher application is walked too (its tree is inlined). -/
partial def walkCases (e : Expr) : LiftM CaseTree := do
  let e := e.headBeta
  let env ← getEnv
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
      let mut branches := #[]
      for (ctor, minor) in iv.ctors.toArray.zip minors do
        let cv ← getConstInfoCtor ctor
        let (fields, body) ← introLambdas minor (some cv.numFields)
        unless fields.size == cv.numFields do
          throwError "lift: unexpected minor premise for {ctor}"
        let ctorApp := mkAppN (mkConst ctor lvls) (params ++ fields)
        let body := (mkAppN body extra).headBeta.replaceFVar major ctorApp
        branches := branches.push (ctor, fields, ← walkCases body)
      return .node (← freshNodeId) major ind branches
    if let some t ← matcherTree e then return t
    return .leaf e
  | _ => return .leaf e

/-- The case tree of a matcher application, if `e` is one. Expression discriminants become
locals recorded in `exprDiscrs`. -/
partial def matcherTree (e : Expr) : LiftM (Option CaseTree) := do
  let e := e.headBeta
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
      let x ← newLocal `d (← inCtx (inferType d))
      modify fun s => { s with exprDiscrs := s.exprDiscrs.insert x.fvarId! d }
      discrs := discrs.push x
  let body := (v.beta (m.params ++ #[m.motive] ++ discrs ++ m.alts)).headBeta
  return some (← walkCases (mkAppN body m.remaining))

end

/-! ## Analysis -/

/-- Fields bound anywhere in a tree. -/
partial def boundIn : CaseTree → Array Expr
  | .leaf _ => #[]
  | .node _ _ _ bs => bs.foldl (fun acc (_, fs, t) => acc ++ fs ++ boundIn t) #[]

/-- Leaves of a tree. -/
partial def leavesOf : CaseTree → Array Expr
  | .leaf e => #[e]
  | .node _ _ _ bs => bs.foldl (fun acc (_, _, t) => acc ++ leavesOf t) #[]

/-- Scrutinees of a tree. -/
partial def scrutineesOf : CaseTree → Array Expr
  | .leaf _ => #[]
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

/-- Free locals of a tree (leaves and scrutinees), excluding those it binds, type parameters
and closures; in order of first occurrence. -/
def freeLocals (t : CaseTree) : LiftM (Array Expr) := do
  let bound := boundIn t
  let st ← get
  let mut out : Array Expr := #[]
  let mut seen : FVarIdSet := {}
  let mut es := #[]
  for e in leavesOf t do es := es.push (← expandDiscrs e)
  for x in scrutineesOf t do es := es.push (← expandDiscrs x)
  for e in es do
    for fid in (Lean.collectFVars {} e).fvarIds do
      let x := Expr.fvar fid
      unless seen.contains fid || bound.contains x || st.typeParams.contains x ||
          st.closureVars.contains fid || st.exprDiscrs.contains fid do
        out := out.push x
        seen := seen.insert fid
  return out

/-- Whether an expression needs a supply: a placeholder or a call of a lifted function that
takes one. -/
def needsSupplyExpr (env : Environment) (e : Expr) : Bool :=
  (e.find? fun sub => match sub with
    | .const c _ =>
      c == ``Logic.choice || c == ``Logic.free ||
        (findIn liftedFunExt env c |>.map (·.supply) |>.getD false)
    | _ => false).isSome

/-- Plans flattening for the nodes of `t` below a unit's root (D3): a node on a structural
field whose recursive calls all go to its own sub-fields becomes an auxiliary unit. -/
partial def planNodes (members : Array Member) (unitName : Name) (structFields : Array Expr)
    (resTy : Expr) (t : CaseTree) : LiftM (Array LUnit) := do
  match t with
  | .leaf _ => return #[]
  | .node id x _ bs =>
    -- Calls hidden in expression scrutinees count too (`match f t with …`).
    let mut calls := #[]
    for e in leavesOf t ++ scrutineesOf t do
      calls := calls ++ recCallArgs members (← expandDiscrs e)
    let bound := boundIn t
    if structFields.contains x && calls.all (bound.contains ·) then
      let params := (← freeLocals t).filter (· != x)
      let name ← freshUnitName unitName "A"
      modify fun s => { s with flattened := s.flattened.insert id name }
      return #[{ name, struct := x, params, structPos := params.size, tree := t, resTy }]
    let mut out := #[]
    for (_, _, sub) in bs do
      out := out ++ (← planNodes members unitName structFields resTy sub)
    return out

/-- Plans the auxiliaries of a unit (below its root). -/
def planUnit (members : Array Member) (u : LUnit) : LiftM (Array LUnit) := do
  let .node _ _ _ bs := u.tree | return #[]
  let rootFields := bs.foldl (fun acc (_, fs, _) => acc ++ fs) #[]
  let mut out := #[]
  for (_, _, sub) in bs do
    out := out ++ (← planNodes members u.name rootFields u.resTy sub)
  return out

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

/-- Splits a matcher subtree: nodes on `desc` stay; every other subtree becomes a call of a
new closure local over the path variables it uses. -/
partial def splitTree (desc : Array Expr) (path : Array Expr) (t : CaseTree) :
    LiftM (CaseTree × Array (Expr × Array Expr × CaseTree)) := do
  match t with
  | .node id y ind branches =>
    if desc.contains y then
      let mut bs := #[]
      let mut cls := #[]
      for (c, fs, sub) in branches do
        let (sub', cs) ← splitTree (desc ++ fs) (path ++ fs) sub
        bs := bs.push (c, fs, sub')
        cls := cls ++ cs
      return (.node id y ind bs, cls)
    else closureLeaf path t
  | .leaf _ => closureLeaf path t
where
  closureLeaf (path : Array Expr) (t : CaseTree) :
      LiftM (CaseTree × Array (Expr × Array Expr × CaseTree)) := do
    let free ← freeLocals t
    let vars := path.filter (free.contains ·)
    let some e := (leavesOf t)[0]? | throwError "lift: empty subtree"
    let resTy ← inCtx (inferType e)
    -- A closure without variables takes `Unit`, so that it stays suspended.
    let ty ← if vars.isEmpty then inCtx (mkArrow (mkConst ``Unit) resTy)
      else inCtx (mkForallFVars vars resTy)
    let c ← newLocal `c ty
    modify fun s => { s with closureVars := s.closureVars.insert c.fvarId! }
    let call := if vars.isEmpty then mkApp c (mkConst ``Unit.unit) else mkAppN c vars
    return (.leaf call, #[(c, vars, t)])

mutual

/-- Lifts a right-hand side. -/
partial def liftExpr (ctx : BodyCtx) (e : Expr) : LiftM Term := do
  let e := e.headBeta
  if let some t ← matcherTree e then
    return ← liftTree ctx t
  match e with
  | .fvar fid =>
    if let some d := (← get).exprDiscrs[fid]? then return ← liftExpr ctx d
    localIdent e
  | .mdata _ b => liftExpr ctx b
  | .letE n t v b _ =>
    let v' ← liftExpr ctx v
    let x ← newLocal n t
    let b' ← liftExpr ctx (b.instantiate1 x)
    `(let $(← localIdent x) := $v'; $b')
  | .lam .. => liftLambda ctx e
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const c _ => liftConstApp ctx c args e
    | .fvar fid =>
      if (← get).closureVars.contains fid then
        if args.size == 1 && args[0]! == mkConst ``Unit.unit then
          return ← `($(← localIdent fn) ())
        return ← `($(← localIdent fn) $(← args.mapM (liftExpr ctx))*)
      let args' ← args.mapM (liftExpr ctx)
      -- A function-typed argument: applied with a fresh supply site (D27).
      let s ← siteSupply ctx
      `($(← localIdent fn) $s $args'*)
    | _ => throwError "lift: unsupported expression {e}"

/-- `fun x => b` ↦ `fun (s : Supply) (x : A') => b'` (D27). -/
partial def liftLambda (ctx : BodyCtx) (e : Expr) : LiftM Term := do
  let (xs, body) ← introLambdas e
  let s ← newLocal `s (mkConst ``Exp.Supply)
  let sId ← localIdent s
  let binders ← xs.mapM fun x => do
    `(Parser.Term.funBinder| ($(← localIdent x) : $(← liftTy (← inCtx (inferType x)))))
  let body' ← liftExpr { ctx with supply? := some sId } body
  `(fun ($sId : Exp.Supply) $binders* => $body')

/-- The supply for a new site. -/
partial def siteSupply (ctx : BodyCtx) : LiftM Term := do
  let some s := ctx.supply? | throwError "lift: a supply is needed here but the group has none"
  let n ← freshSite
  `(Exp.Supply.site $(quote n) $s)

/-- Applications of constants. -/
partial def liftConstApp (ctx : BodyCtx) (c : Name) (args : Array Expr) (e : Expr) : LiftM Term := do
  let env ← getEnv
  -- Placeholders (D6).
  if c == ``Logic.choice && args.size == 4 then
    let a' ← liftExpr ctx args[2]!
    let b' ← liftExpr ctx (args[3]!.beta #[mkConst ``Unit.unit])
    let s ← siteSupply ctx
    return ← `(Exp.choice2 (Exp.Supply.id $s) (fun _ => $a') (fun _ => $b'))
  if c == ``Logic.failed then return ← `(Exp.NonDet.fail)
  if c == ``Logic.free then
    let s ← siteSupply ctx
    return ← `(Exp.NonDet.hole (Exp.Supply.id $s))
  let ci ← getConstInfo c
  let arity ← inCtx (forallTelescopeReducing ci.type fun xs _ => pure xs.size)
  if args.size < arity then
    -- Under-applied: eta-expand and lift as a function value (D27).
    return ← liftLambda ctx (← inCtx (etaExpand e))
  -- Constructors.
  if let .ctorInfo cv := ci then
    let lc ← liftedCtor c
    let fields' ← args[cv.numParams:].toArray.mapM (liftExpr ctx)
    if fields'.isEmpty then return mkCIdent lc
    return ← `($(mkCIdent lc) $fields'*)
  -- Calls inside the group.
  if let some m := ctx.group.members.find? (·.source == c) then
    let vals := args[m.numTypeParams:m.numTypeParams + m.arity].toArray
    let some st := vals[m.structPos]? | throwError "lift: partial recursive call {e}"
    let others' ← (vals.toList.eraseIdx m.structPos).toArray.mapM (liftExpr ctx)
    let st' ← liftExpr ctx st
    let sArg ← if ctx.group.supply then pure #[← siteSupply ctx] else pure #[]
    let call ← `($(mkIdent (m.unitName ++ `G)) $ctx.ks* $ctx.lvl $sArg* $others'* $st')
    let extra := args[m.numTypeParams + m.arity:].toArray
    if extra.isEmpty then return call
    return ← `($call $(← extra.mapM (liftExpr ctx))*)
  -- Lifted functions.
  if let some lf := findIn liftedFunExt env c then
    let explicit ← inCtx (forallTelescopeReducing ci.type fun xs _ => xs.mapM fun x => do
      return (← x.fvarId!.getBinderInfo).isExplicit)
    let mut args' : Array Term := #[]
    for h : i in [:args.size] do
      if explicit[i]?.getD true then
        args' := args'.push (← liftExpr ctx args[i])
    let sArg ← if lf.supply then pure #[← siteSupply ctx] else pure #[]
    return ← `($(mkCIdent lf.lift) $ctx.lvl $sArg* $args'*)
  throwError "lift: no lift for `{c}` (use `attribute [logic] {c}`, or tier 2 when it exists)"

/-- Lifts a case tree below a unit's root. -/
partial def liftTree (ctx : BodyCtx) (t : CaseTree) : LiftM Term := do
  match t with
  | .leaf e => liftExpr ctx e
  | .node id x _ _ =>
    if let some aux := (← get).flattened[id]? then
      let some u := ctx.group.units.find? (·.name == aux)
        | throwError "lift: planned auxiliary {aux} is not in the group"
      let ps' ← u.params.mapM (liftExpr ctx)
      let sArg : Array Term := ctx.supply?.map (fun (s : Ident) => (⟨s.raw⟩ : Term)) |>.toArray
      let cs ← ctx.group.closures.mapM localIdent
      `($(mkIdent (aux ++ `G)) $ctx.ks* $ctx.lvl $sArg* $cs* $ps'* $(← localIdent x))
    else
      closureMatcher ctx t

/-- A fuel-indexed matcher whose leaves are closures built here (D3). -/
partial def closureMatcher (ctx : BodyCtx) (t : CaseTree) : LiftM Term := do
  let .node _ x _ _ := t | throwError "lift: closureMatcher on a leaf"
  let (mtree, cls) ← splitTree #[x] #[] t
  let some e0 := (leavesOf t)[0]? | throwError "lift: empty tree"
  let resTy ← inCtx (inferType e0)
  let name ← freshUnitName ctx.baseName "M"
  let mu : LUnit := { name, struct := x, params := #[], structPos := 0, tree := mtree, resTy }
  genGroup { members := #[], units := #[mu], closures := cls.map (·.1), supply := false } 0
  -- The closures, built in the caller so that recursive calls stay under its match.
  let closureTerms ← cls.mapM fun (_, vars, sub) => do
    let body ← liftTree ctx sub
    if vars.isEmpty then `(fun (_ : Unit) => $body) else do
      let bs ← vars.mapM fun v => do
        `(Parser.Term.funBinder| ($(← localIdent v) : $(← liftTy (← inCtx (inferType v)))))
      `(fun $bs* => $body)
  `($(mkIdent (name ++ `L)) $ctx.lvl $closureTerms* $(← liftExpr ctx x))

/-- The root match of a unit: `fun x => match x with …`, with the extra alternatives. -/
partial def liftRootAlts (ctx : BodyCtx) (ui : Nat) : LiftM Term := do
  let u := ctx.group.units[ui]!
  let .node _ _ ind branches := u.tree | throwError "lift: unit without a root match"
  let some tinfo := findIn liftedTypeExt (← getEnv) ind
    | throwError "lift: type `{ind}` has no lifted type (use `attribute [logic] {ind}`)"
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for (ctor, fields, sub) in branches do
    let lc ← liftedCtor ctor
    let body ← liftTree ctx sub
    let fieldIds ← fields.mapM localIdent
    let pat : Term ← if fieldIds.isEmpty then `($(mkCIdent lc)) else `($(mkCIdent lc) $fieldIds*)
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat => $body))
  let sArg : Array Term := ctx.supply?.map (fun (s : Ident) => (⟨s.raw⟩ : Term)) |>.toArray
  let cs ← ctx.group.closures.mapM localIdent
  let ps ← u.params.mapM localIdent
  let some k := ctx.ks[ui]? | throwError "lift: missing continuation"
  let recur := fun (t : Term) => do
    `($(mkIdent (u.name ++ `G)) $ctx.ks* $ctx.lvl $sArg* $cs* $ps* $t)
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
  while i < units.size do
    units := units ++ (← planUnit g.members units[i]!)
    i := i + 1
  let g := { g with units }
  let ks ← units.mapM fun _ => freshIdent `k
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
  let kBinders ← (units.zip ks).mapM fun (u, k) => do
    `(Parser.Term.bracketedBinderF| ($k : $(← unitKType u g.supply)))
  let sBinder ← if g.supply then pure #[← `(Parser.Term.bracketedBinderF| ($s : Exp.Supply))] else pure #[]
  let cBinders ← g.closures.mapM fun c => do
    `(Parser.Term.bracketedBinderF| ($(← localIdent c) : $(← liftTy (← inCtx (inferType c)) (closure := true))))
  let mut gDecls : Array (TSyntax `command) := #[]
  for h : ui in [:units.size] do
    let u := units[ui]
    let body ← liftRootAlts ctx ui
    let pBinders ← u.params.mapM fun p => do
      `(Parser.Term.bracketedBinderF| ($(← localIdent p) : $(← liftTy (← inCtx (inferType p)))))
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
  let sFun ← if g.supply then pure #[← `(Parser.Term.funBinder| ($s : Exp.Supply))] else pure #[]
  let cFun ← g.closures.mapM fun c => do
    `(Parser.Term.funBinder| ($(← localIdent c) : $(← liftTy (← inCtx (inferType c)) (closure := true))))
  let lOrder := fun {α : Type} (ui : Nat) (u : LUnit) (st : α) (ps : Array α) =>
    argOrder (ui < mainCount) u.structPos st ps
  let cutKs ← units.mapM fun v => do
    let arity := (if g.supply then 1 else 0) + v.params.size + 1
    let holes ← (List.replicate arity ()).toArray.mapM fun _ => `(Parser.Term.funBinder| _)
    `(fun $holes* => Exp.NonDet.cut)
  let nextKs ← units.mapIdxM fun vi v => do
    let vps : Array Ident ← v.params.mapM fun _ => freshIdent `p
    let vx : Ident ← freshIdent `x
    let vargs : Array Term := (lOrder vi v vx vps).map fun i => ⟨i.raw⟩
    let sB ← if g.supply then pure #[← `(Parser.Term.funBinder| ($s : Exp.Supply))] else pure #[]
    let pB ← vps.mapM fun p => `(Parser.Term.funBinder| $p:ident)
    `(fun $sB* $pB* $vx:ident => $(mkIdent (v.name ++ `L)) $m $sIds* $cIds* $vargs*)
  let mut lDecls : Array (TSyntax `command) := #[]
  for h : ui in [:units.size] do
    let u := units[ui]
    let ps ← u.params.mapM localIdent
    let st ← localIdent u.struct
    let ordered := lOrder ui u u.struct u.params
    let binders ← ordered.mapM fun p => do
      `(Parser.Term.funBinder| ($(← localIdent p) : $(← liftTy (← inCtx (inferType p)))))
    let mut lType ← liftTy u.resTy
    for p in ordered.reverse do
      lType ← `($(← liftTy (← inCtx (inferType p))) → $lType)
    for c in g.closures.reverse do
      lType ← `($(← liftTy (← inCtx (inferType c)) (closure := true)) → $lType)
    if g.supply then lType ← `(Exp.Supply → $lType)
    let gName := mkIdent (u.name ++ `G)
    lDecls := lDecls.push (← `(command|
      def $(mkIdent (u.name ++ `L)):ident $tps:bracketedBinder* : Nat → $lType :=
        fun $n:ident => match $n:ident with
          | 0 => fun $sFun* $cFun* $binders* => $gName $cutKs* 0 $sIds* $cIds* $ps* $st
          | $m + 1 => fun $sFun* $cFun* $binders* =>
              $gName $nextKs* ($m + 1) $sIds* $cIds* $ps* $st))
  emit (mkMutual lDecls)
  modify fun st => { st with generated := st.generated ++ units.flatMap fun u => #[u.name ++ `G, u.name ++ `L] }

/-- The type of a unit's continuation: `[Supply →] params → S.L → R.L`. -/
partial def unitKType (u : LUnit) (supply : Bool) : LiftM Term := do
  let mut r ← `($(← liftTy (← inCtx (inferType u.struct))) → $(← liftTy u.resTy))
  for p in u.params.reverse do
    r ← `($(← liftTy (← inCtx (inferType p))) → $r)
  if supply then r ← `(Exp.Supply → $r)
  return r

/-- `{α : Type} [Exp.NonDet α]` for the group's type parameters that occur in `tys` (a
matcher may not mention all of them, and an unused `[Exp.NonDet α]` cannot be inferred). -/
partial def typeParamBinders (tys : Array Expr) : LiftM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let tys ← tys.mapM instantiateMVars
  let tps := (← get).typeParams.filter fun t => tys.any (·.containsFVar t.fvarId!)
  let mut bs := #[]
  for t in tps do
    bs := bs.push (← `(Parser.Term.bracketedBinderF| {$(← localIdent t) : Type}))
  for t in tps do
    bs := bs.push (← `(Parser.Term.bracketedBinderF| [Exp.NonDet $(← localIdent t)]))
  return bs

end

/-! ## Entry point -/

/-- The public name of a source definition: a skeleton's public name, or the name itself. -/
def publicName (env : Environment) (src : Name) : Name :=
  ((skeletonExt.getState env).toList.find? (·.2 == src)).map (·.1) |>.getD src

/-- Lifts `src` and its mutual group. Returns the generated commands and the recorded entries. -/
def liftGroupM (src : Name) : LiftM (Array (Name × LiftedFun)) := do
  let env ← getEnv
  if (WF.eqnInfoExt.find? env src).isSome then
    throwError "lift: `{src}` uses well-founded recursion; tier 1 needs structural recursion (D20: use `attribute [logic rigid] {src}`)"
  let (names, eqn?) := match Structural.eqnInfoExt.find? env src with
    | some info => (info.declNames, some info)
    | none => (#[src], none)
  if eqn?.isNone then
    if let some _ := (← getConstInfo src).value? then pure ()
    else throwError "lift: `{src}` has no definition to lift"
  -- Members: values with universe levels set to zero, eta-expanded.
  let mut members : Array Member := #[]
  let mut mains : Array LUnit := #[]
  let mut plains : Array (Name × Array Expr × Expr) := #[]
  let mut needSupply := false
  for n in names do
    let ci ← getConstInfo n
    let (lparams, value, recArg?) ← match Structural.eqnInfoExt.find? env n with
      | some info => pure (info.levelParams, info.value, some info.recArgPos)
      | none => match ci.value? with
        | some v => pure (ci.levelParams, v, none)
        | none => throwError "lift: `{n}` has no definition"
    let value := value.instantiateLevelParams lparams (lparams.map fun _ => Level.zero)
    let value ← inCtx (etaExpand value)
    let (xs, body) ← introLambdas value
    let body := body.headBeta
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
          throwError "lift: members of a group with different type parameters"
        let sub := fun (e : Expr) => e.replaceFVars tps st.typeParams
        -- Re-create value locals with substituted types.
        let mut vals := #[]
        let mut body := body
        for x in xs[ntp:] do
          let x' ← newLocal (← inCtx x.fvarId!.getUserName) (sub (← inCtx (inferType x)))
          body := body.replaceFVar x x'
          vals := vals.push x'
        pure (vals, sub body)
    for x in vals do
      if (← inCtx x.fvarId!.getBinderInfo).isInstImplicit then
        throwError "lift: instance arguments are not supported ({n})"
      if (← inCtx (inferType x)).isArrow then needSupply := true
    if needsSupplyExpr env body then needSupply := true
    let resTy ← inCtx (inferType body)
    let unitName := publicName env n
    let tree? ← matcherTree body
    match tree?, recArg? with
    | some tree@(.node _ x _ _), _ =>
      let some pos := vals.findIdx? (· == x)
        | throwError "lift: `{n}` first cases on something other than an argument"
      if let some r := recArg? then
        unless r == ntp + pos do
          throwError "lift: `{n}` first cases on argument {pos}, not on its structural argument {r - ntp}"
      members := members.push { source := n, unitName, structPos := pos, arity := vals.size,
                                numTypeParams := ntp }
      mains := mains.push { name := unitName, struct := x, params := (vals.toList.eraseIdx pos).toArray,
                            structPos := pos, tree, resTy }
    | _, some _ => throwError "lift: recursive `{n}` without a match on its structural argument"
    | _, none =>
      if names.size > 1 then throwError "lift: mutual group with a member without a match"
      plains := plains.push (unitName, vals, body)
  let mut entries := #[]
  if let some (unitName, vals, body) := plains[0]? then
    -- No match: `f.L lvl [s] args := body'`.
    let lvl ← freshIdent `lvl
    let s ← freshIdent `s
    let ctx : BodyCtx := { group := { members := #[], units := #[], closures := #[], supply := needSupply }
                           ks := #[], lvl, supply? := if needSupply then some s else none
                           baseName := unitName }
    let body' ← liftExpr ctx body
    let tps ← typeParamBinders ((← inCtx (vals.mapM inferType)).push (← inCtx (inferType body)))
    let sB ← if needSupply then pure #[← `(Parser.Term.bracketedBinderF| ($s : Exp.Supply))] else pure #[]
    let vB ← vals.mapM fun v => do
      `(Parser.Term.bracketedBinderF| ($(← localIdent v) : $(← liftTy (← inCtx (inferType v)))))
    emit (← `(command| def $(mkIdent (unitName ++ `L)):ident $tps:bracketedBinder* ($lvl : Nat)
      $sB:bracketedBinder* $vB:bracketedBinder* : $(← liftTy (← inCtx (inferType body))) := $body'))
    modify fun st => { st with generated := st.generated.push (unitName ++ `L) }
    entries := entries.push (src, { source := src, lift := unitName ++ `L, supply := needSupply })
  else
    genGroup { members, units := mains, closures := #[], supply := needSupply } mains.size
    for mb in members do
      entries := entries.push (mb.source, { source := mb.source, lift := mb.unitName ++ `L, supply := needSupply })
  return entries

/-- Option: log the generated commands. -/
register_option logic.showGenerated : Bool := {
  defValue := false
  descr := "log the declarations generated by `attribute [logic]`" }

/-- Lifts `src` and its group, elaborates the result at the root namespace and records it. -/
def liftGroup (src : Name) : CommandElabM Unit := do
  if (findIn liftedFunExt (← getEnv) src).isSome then return
  let (entries, st) ← liftTermElabM <| (liftGroupM src).run {}
  if logic.showGenerated.get (← getOptions) then
    for c in st.out do
      logInfo m!"{← liftCoreM <| PrettyPrinter.ppCommand c}"
  atRoot do
    for c in st.out do elabCommand c
  if (← MonadLog.hasErrors) then return
  for e in entries do
    modifyEnv fun env => liftedFunExt.addEntry env e
  recordGenerated st.generated

end Exp.Meta
