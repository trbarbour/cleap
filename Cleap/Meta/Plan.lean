import Cleap.Meta.CaseTree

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

/-- Replaces every occurrence of `old` in the leaves of `t` by `new`. -/
partial def replaceInTree (old new : Expr) : CaseTree → CaseTree
  | .leaf e => .leaf (e.replace fun sub => if sub == old then some new else none)
  | .bindDiscr x t => .bindDiscr x (replaceInTree old new t)
  | .node id x ind bs => .node id x ind (bs.map fun (c, fs, sub) => (c, fs, replaceInTree old new sub))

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
    let isBound := fun (e : Expr) => e.hasAnyFVar fun v => bound.contains (.fvar v)
    -- Calls hidden in expression scrutinees count too (`match f t with …`).
    let mut calls := #[]
    for e in leavesOf t do calls := calls ++ recCalls members e
    for y in discrsBoundIn t do
      if let some d := st.exprDiscrs[y.fvarId!]? then calls := calls ++ recCalls members d
    let own := fun ((_, a) : Expr × Expr) => a.isFVar && bound.contains a
    let sibling := fun ((c, _) : Expr × Expr) => !isBound c
    if structFields.contains x && calls.all (fun c => own c || sibling c) then
      -- Suspend each distinct sibling call (D3: "passed to the auxiliary as a suspended
      -- argument built in the caller").
      let mut t' := t
      let mut susp : Array (Expr × Expr) := #[]
      for (c, a) in calls do
        if own (c, a) || susp.any (·.2 == c) then continue
        let ty ← inCtx (inferType c)
        let srTy ← inCtx (mkArrow (mkConst ``Unit) ty)
        let sr ← newLocal `rec srTy
        modify fun s => { s with closureVars := s.closureVars.insert sr.fvarId!
                                 closureArity := s.closureArity.insert sr.fvarId! 1 }
        let call := mkApp sr (mkConst ``Unit.unit)
        t' := replaceInTree c call t'
        -- Inside expression scrutinees of this node too.
        for y in discrsBoundIn t do
          if let some d := (← get).exprDiscrs[y.fvarId!]? then
            let d' := d.replace fun sub => if sub == c then some call else none
            modify fun s => { s with exprDiscrs := s.exprDiscrs.insert y.fvarId! d' }
        susp := susp.push (sr, c)
      let params := ((← freeLocals t').filter (· != x)) ++ susp.map (·.1)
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
    let c ← newLocal `c ty
    modify fun s => { s with closureVars := s.closureVars.insert c.fvarId!
                             closureArity := s.closureArity.insert c.fvarId! (max vars.size 1) }
    let call := if vars.isEmpty then mkApp c (mkConst ``Unit.unit) else mkAppN c vars
    return (.leaf call, #[(c, vars, t)])

end Cleap.Meta
