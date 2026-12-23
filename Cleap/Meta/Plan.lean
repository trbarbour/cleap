import Cleap.Meta.CaseTree
import Cleap.Meta.LetNames
library_module generator

/-!
# Cleap.Meta.Plan: flattening nested patterns (D3; TASK-3y Y4)

Metaprogram module (exempt from the text check by name).

Each case-tree node below a unit's root is treated by the rule of D3, as the design states it:

* A node on a field of the structural argument becomes a **mutual auxiliary** of the same
  group if every recursive call below it is either on one of its own sub-fields, or on a
  *sibling*: an expression built only from locals bound outside the node, typically another
  field of the parent (`mixed`'s `mixed r`). A sibling call is passed to the auxiliary as a
  **suspended argument** `Unit → R` built in the caller, so the recursion stays structural in
  both (the caller recurses on its own field, the auxiliary on its sub-fields).
* Every other node (on another argument, on a call's result, or on a field whose subtree calls
  the group on something else) becomes a **fuel-indexed matcher** whose leaves are closures
  built in the caller (`Lift.closureMatcher`).

Calls hidden in `match` scrutinees count, so `List.unzip` (`match unzip t with …` under the pair
pattern of the head) is flattened with `unzip t` suspended.

A name that a `let` gives to a variable is that variable here (step A11): `resolveCalls` writes the
variable in the recursive calls, and all the readers below see what it wrote.
-/

open Lean Elab Command Meta

namespace Cleap.Meta

/-- The recursive calls to group members in `e`: each call expression with its structural
argument. Calls with too few arguments to reach the structural argument are not included. -/
partial def recCalls (members : Array Member) (e : Expr) : Array (Expr × Expr) :=
  go e #[]
where
  go (e : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
    match e with
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      let acc := args.foldl (fun acc a => go a acc) acc
      match fn with
      | .const c _ =>
        match members.find? (·.source == c) with
        | some m =>
          let n := m.numTypeParams + m.arity
          match args[m.numTypeParams + m.structPos]? with
          | some a => if args.size ≥ n then acc.push (mkAppN fn args[:n], a) else acc
          | none => acc
        | none => acc
      | _ => go fn acc
    | .lam _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | _ => acc

/-- Replaces each occurrence of a sibling call in `e` (one for which `isSib call structArg`
holds) by `rec ()` for a new suspension local `rec : Unit → R`, recorded with its call. -/
partial def suspendExpr (members : Array Member) (isSib : Expr → Expr → Bool) (e : Expr) :
    StateRefT (Array (Expr × Expr)) LiftM Expr := do
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const c _ := fn then
      if let some m := members.find? (·.source == c) then
        let n := m.numTypeParams + m.arity
        if let some a := args[m.numTypeParams + m.structPos]? then
          if args.size ≥ n then
            let call := mkAppN fn args[:n]
            if isSib call a then
              let ty ← inCtx (inferType call)
              let sr ← newLocal `rec (← inCtx (mkArrow (mkConst ``Unit) ty)) .suspended
              modify fun s => s.push (sr, call)
              modifyThe LiftState fun s => { s with closureVars := s.closureVars.insert sr.fvarId!
                                                    suspVars := s.suspVars.insert sr.fvarId!
                                                    closureArity := s.closureArity.insert sr.fvarId! 1 }
              let rest ← args[n:].toArray.mapM (suspendExpr members isSib)
              return mkAppN (mkApp sr (mkConst ``Unit.unit)) rest
    let fn' ← suspendExpr members isSib fn
    let args' ← args.mapM (suspendExpr members isSib)
    return mkAppN fn' args'
  | .lam n t b bi => return .lam n t (← suspendExpr members isSib b) bi
  | .letE n t v b nd => return .letE n t (← suspendExpr members isSib v) (← suspendExpr members isSib b) nd
  | .mdata d b => return .mdata d (← suspendExpr members isSib b)
  | _ => return e

/-- `suspendExpr` on every leaf of a tree. -/
partial def suspendTree (members : Array Member) (isSib : Expr → Expr → Bool) :
    CaseTree → StateRefT (Array (Expr × Expr)) LiftM CaseTree
  | .leaf e => return .leaf (← suspendExpr members isSib e)
  | .bindDiscr x t => return .bindDiscr x (← suspendTree members isSib t)
  | .node id x ind bs => return .node id x ind (← bs.mapM fun (c, fs, sub) => do
      return (c, fs, ← suspendTree members isSib sub))

/-- The place of the structural argument in a call of the group member `c`. -/
def structuralArg? (members : Array Member) (c : Name) : Option Nat :=
  (members.find? (·.source == c)).map fun m => m.numTypeParams + m.structPos

/-- `resolveCalls` on every leaf of a tree. -/
partial def resolveLeaves (members : Array Member) : CaseTree → CaseTree
  | .leaf e => .leaf (resolveCalls (structuralArg? members) e)
  | .bindDiscr x t => .bindDiscr x (resolveLeaves members t)
  | .node id x ind bs => .node id x ind (bs.map fun (c, fs, sub) => (c, fs, resolveLeaves members sub))

/-- Plans flattening for the nodes of `t` below a unit's root (D3, see the module doc). -/
partial def planNodes (members : Array Member) (unitName : Name) (structFields : Array Expr)
    (resTy : Expr) (t : CaseTree) : LiftM (Array LUnit) := do
  match t with
  | .leaf _ => return #[]
  | .bindDiscr _ sub => planNodes members unitName structFields resTy sub
  | .node id x _ bs =>
    let st ← get
    -- Locals bound inside the node: fields and expression discriminants.
    let bound := boundIn t
    -- Step A11: the readers below, and the auxiliary, have each recursive call about a local itself.
    let t := resolveLeaves members t
    let discrs := (discrsBoundIn t).filterMap fun y =>
      (st.exprDiscrs[y.fvarId!]?).map fun d => (y, resolveCalls (structuralArg? members) d)
    let isBound := fun (e : Expr) => e.hasAnyFVar fun v => bound.contains (.fvar v)
    -- Calls hidden in expression scrutinees count too (`match f t with …`).
    let mut calls := #[]
    for e in leavesOf t do calls := calls ++ recCalls members e
    for (_, d) in discrs do calls := calls ++ recCalls members d
    let own := fun ((_, a) : Expr × Expr) => a.isFVar && bound.contains a
    let sibling := fun ((c, _) : Expr × Expr) => !c.hasLooseBVars && !isBound c
    if structFields.contains x && calls.all (fun c => own c || sibling c) then
      -- Suspend each sibling call (D3: "passed to the auxiliary as a suspended argument built in
      -- the caller"), one parameter per occurrence: two occurrences of a call are two calls,
      -- each with its own supply site (call-time choice).
      let isSib := fun (c : Expr) (a : Expr) => !(a.isFVar && bound.contains a) && sibling (c, a)
      let (t', susp0) ← (suspendTree members isSib t).run #[]
      let mut susp := susp0
      for (y, d) in discrs do
        let (d', susp') ← (suspendExpr members isSib d).run susp
        modify fun s => { s with exprDiscrs := s.exprDiscrs.insert y.fvarId! d' }
        susp := susp'
      -- Suspensions made for an enclosing auxiliary that this node still uses are forwarded
      -- unchanged: they are parameters there, and plain locals here.
      let mine := susp.map (·.1)
      let inherited := (← freeSuspensions t').filter (!mine.contains ·)
      let params := ((← freeLocals t').filter (· != x)) ++ inherited ++ mine
      let name ← freshUnitName unitName "A"
      modify fun s => { s with flattened := s.flattened.insert id name }
      return #[{ name, struct := x, params, structPos := params.size, tree := t', resTy, susp }]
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

/-- The trails (`LiftState.leafTrail`) of the leaves of `t`, itself under constructor `at?.2` of node
`at?.1` (step P21.1). A leaf without a record has the empty trail. -/
partial def leafTrails (st : LiftState) (at? : Option (Nat × Name)) :
    CaseTree → Array (Array (SourceMatch × Alternative))
  | .leaf _ => #[(at?.bind (st.leafTrail[·]?)).getD #[]]
  | .bindDiscr _ t => leafTrails st at? t
  | .node id _ _ bs => bs.flatMap fun (c, _, sub) => leafTrails st (some (id, c)) sub

/-- **What a continuation stands for** (step P21.1): `t` is what it runs, reached under a constructor
of a node of the source match `site`. The alternatives of `site` met on the way to `t`'s leaves: one,
or several when nothing has decided between them yet. `none` when a leaf is under no alternative of
`site`: then nothing is claimed. -/
def branchOf (st : LiftState) (at? : Option (Nat × Name)) (t : CaseTree) :
    Option (SourceMatch × Array Alternative) := do
  let site ← st.nodeMatch[(← at?).1]?
  let alts ← (leafTrails st at? t).mapM fun trail => (trail.find? (·.1 == site)).map (·.2)
  let distinct := alts.foldl (init := #[]) fun acc a =>
    if acc.any (·.index == a.index) then acc else acc.push a
  return (site, distinct)

/-- Splits a matcher subtree: nodes on `desc` stay; every other subtree becomes a call of a
new closure local over the path variables it uses. -/
partial def splitTree (desc : Array Expr) (path : Array Expr) (t : CaseTree)
    (at? : Option (Nat × Name) := none) (ctors : Array Name := #[]) :
    LiftM (CaseTree × Array (Expr × Array Expr × CaseTree)) := do
  match t with
  | .node id y ind branches =>
    if desc.contains y then
      let mut bs := #[]
      let mut cls := #[]
      for (c, fs, sub) in branches do
        let (sub', cs) ← splitTree (desc ++ fs) (path ++ fs) sub (some (id, c)) (ctors.push c)
        bs := bs.push (c, fs, sub')
        cls := cls ++ cs
      return (.node id y ind bs, cls)
    else closureLeaf path t
  | .leaf _ | .bindDiscr .. => closureLeaf path t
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
    let c ← newLocal `c ty .continuation
    -- Step P21.1: the match and the alternatives it stands for, where they are the source's.
    let st ← get
    if let some (site, alts) := branchOf st at? t then
      if let some (.generated _ _ i) := st.origins[c.fvarId!]? then
        let text? := st.matchTexts[(site.decl, site.pos.asNat)]?
        set { st with origins := st.origins.insert c.fvarId! (.branch site alts ctors false i text?) }
    modify fun s => { s with closureVars := s.closureVars.insert c.fvarId!
                             closureArity := s.closureArity.insert c.fvarId! (max vars.size 1) }
    let call := if vars.isEmpty then mkApp c (mkConst ``Unit.unit) else mkAppN c vars
    return (.leaf call, #[(c, vars, t)])

/-- `splitTree` on the root of a generated matcher (step P21.1): a continuation whose one alternative
has another continuation here says so. -/
def splitMatcher (x : Expr) (t : CaseTree) : LiftM (CaseTree × Array (Expr × Array Expr × CaseTree)) := do
  let (t', cls) ← splitTree #[x] #[] t
  let origins := (← get).origins
  let one? := fun (c : Expr) => match origins[c.fvarId!]? with
    | some (.branch site #[a] ..) => some (site, a.index)
    | _ => none
  for (c, _, _) in cls do
    let some k := one? c | continue
    if (cls.filter fun (c', _, _) => one? c' == some k).size > 1 then
      if let some (.branch site alts path _ i text?) := origins[c.fvarId!]? then
        modify fun s => { s with origins := s.origins.insert c.fvarId! (.branch site alts path true i text?) }
  return (t', cls)

end Cleap.Meta
