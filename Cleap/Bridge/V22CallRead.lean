import Cleap.Bridge.V22Calls
import Cleap.Meta.PairTarget

/-!
# Cleap.Bridge.V22CallRead: reading the calls that return functions (step V22.1, W1)

doc/TASK-V22.md W1. `readUnit D` reads a generated body, before inlining, into the data of
`Cleap.Bridge.V22Calls`: each call of a lifted function with its structural place and the function
values it is given, the function the unit returns, and each site handed to a function value.
`#call_identities D` evaluates `eval` on it, the function the theorems are about.

The lifter's record, and the validator that compares a body with it, name the callee only
(`FnBase.ret`). The lifter is not changed in this step, so this reading stands beside the validator
and is compared with it: forgetting the places must give the validator's own occurrences
(`sameUses`). A use one reading has and the other lacks is a refusal.

**What it doesn't name** (`none`, printed as unknown): a function a pattern binds or a matcher
returns; what a recursive unit returns; a value made inside a lambda, whose runs are invocations
of their own that this data doesn't tell apart.
-/

namespace Cleap.Bridge.V22CallRead

open Lean Meta
open Cleap.Bridge.V22Calls
open Cleap.Meta.PairGen (liftedFunOf bodyDeclOf calleeName isSupplyArg endsMidArrow modelledConsumer
  zetaSupplies)

/-- A site handed to a function value: its path below the supply of its scope, the callee where the
value is a call's result (the validator's name for it), and the value. -/
structure UseAt where
  path : List Nat
  callee : Option String
  ref : Option Ref
  deriving Inhabited, BEq, Repr

/-- What is read from a body. -/
structure Out where
  sites : Array Site := #[]
  uses : Array UseAt := #[]
  callees : Array Name := #[]

/-- The reader's context: the function each local stands for, with the validator's name for it, and
whether the term runs at most once in an invocation of the unit. -/
structure Cx where
  refs : Std.HashMap FVarId (Option Ref × Option String) := {}
  once : Bool := true

abbrev ReadM := StateT Out MetaM

/-- A refusal of the reader. -/
def refuse {α : Type} (msg : MessageData) : MetaM α :=
  throwError m!"the calls of the body cannot be read: {msg}"

/-- The nesting the reader follows. Past it the reader refuses: a limit of the analysis. -/
def depthLimit : Nat := 400

/-- The path of a supply below the supply it is built from, by literal sites. -/
def sitePath? : Nat → Expr → MetaM (Option (List Nat))
  | 0, _ => return none
  | n + 1, e => do
    let e := e.consumeMData
    if e.isFVar then return some []
    unless e.isAppOfArity ``Cleap.Supply.site 2 do return none
    let some p ← sitePath? n e.appArg! | return none
    let some d := (← whnf e.appFn!.appArg!).rawNatLit? | return none
    return some (d :: p)

/-- **How many arguments a lifted function's own group takes**: its type parameters and instances,
its fuel, its supply if it has one, and its source's value arguments. Past them an application is
of the function it returns. -/
def groupEnd (c : Name) (lf : Cleap.Meta.LiftedFun) : MetaM (Option Nat) := do
  forallTelescope (← inferType (mkConst c)) fun xs _ => do
    let isSup (x : Expr) : MetaM Bool := return (← inferType x).isConstOf ``KicsLean.Supply
    let some k ← (if lf.supply then xs.findIdxM? isSup
        else xs.findIdxM? fun x => return (← inferType x).isConstOf ``Nat) | return none
    let ntp ← (xs.extract 0 k).foldlM (init := 0) fun acc x => do
      return if (← whnf (← inferType x)).isSort then acc + 1 else acc
    let e := k + 1 + (lf.groupArity - ntp)
    return if e ≤ xs.size then some e else none

/-- Reads a term at a place, and returns the function value it is, if it is one. -/
def go (cx : Cx) (pl : Place) (e : Expr) : Nat → ReadM (Option Ref × Option String)
  | 0 => do refuse m!"it nests deeper than {depthLimit} terms (an analysis limit)"
  | fuel + 1 => do
    let made (cx : Cx) : Option Ref × Option String :=
      (if cx.once then some ⟨.made pl, 0⟩ else none, none)
    let isFn (e : Expr) : MetaM Bool := return (← whnf (← inferType e)).isForall
    match e with
    | .mdata _ e => go cx pl e fuel
    | .fvar x => return (cx.refs[x]?).getD (none, none)
    | .letE n t v b _ =>
      let r ← go cx (pl ++ [0]) v fuel
      withLetDecl n t v fun x =>
        go { cx with refs := cx.refs.insert x.fvarId! r } (pl ++ [1]) (b.instantiate1 x) fuel
    | .lam n t b bi =>
      -- a lambda met here is a value: its runs are not the unit's invocation
      withLocalDecl n bi t fun x => do
        discard <| go { cx with once := false } (pl ++ [0]) (b.instantiate1 x) fuel
        return made cx
    | .proj _ _ e => discard <| go cx (pl ++ [0]) e fuel; return (none, none)
    | .app .. =>
      let head := e.getAppFn.consumeMData
      let args := e.getAppArgs
      if let .lam n t b _ := head then
        return ← go cx pl (mkAppN (.letE n t args[0]! b false) (args.extract 1 args.size)) fuel
      if let .letE n t v b nd := head then
        return ← go cx pl (.letE n t v (mkAppN b (args.map (·.liftLooseBVars 0 1))) nd) fuel
      unless head.isConst || head.isFVar do
        refuse m!"an application of neither a constant nor a local: `{e}`"
      let model ← modelledConsumer head
      -- the arguments, and the sites among them
      let mut refs : Array (Option Ref) := #[]
      let mut sups : Array (Nat × Option (List Nat)) := #[]
      for h : i in [:args.size] do
        let a := args[i]
        if ← isSupplyArg head args i a then
          sups := sups.push (i, ← sitePath? fuel a)
          refs := refs.push none
          continue
        let r ← if model && a.consumeMData.isLambda then
            goAlt cx (pl ++ [i]) a.consumeMData fuel
          else go cx (pl ++ [i]) a fuel
        refs := refs.push r.1
      -- what the application's own function is, and where its arguments past its group start
      let mut base : Option (Option Ref × Option String × Nat) := none
      match head with
      | .fvar x =>
        if let some (r, c) := cx.refs[x]? then base := some (r, c, 0)
      | .const c _ =>
        if let some lf ← liftedFunOf c then
          if let some g ← groupEnd c lf then
            if g ≤ args.size then
              if ← isFn (mkAppN head (args.extract 0 g)) then
                let D := bodyDeclOf (← getEnv) c.getPrefix
                modify fun o => { o with
                  sites := o.sites.push ⟨pl, D.toString, (refs.extract 0 g).toList⟩
                  callees := if o.callees.contains D then o.callees else o.callees.push D }
                base := some (if cx.once then some ⟨.ret pl, 0⟩ else none, some (calleeName c), g)
        else if c == ``Cleap.choice2 && args.size ≥ 5 then
          -- a choice between functions is one function: its identifier is drawn once
          if ← isFn (mkAppN head (args.extract 0 5)) then base := some ((made cx).1, none, 5)
      | _ => pure ()
      let some (r, c, start) := base | do
        -- an under-applied call is a new function with its arguments captured
        if (← isFn e) && head.isConst && !(← isMatcherConst head) then return made cx
        return (none, none)
      let mut j := (r.map (·.arrow)).getD 0
      for (i, p?) in sups do
        if i < start then continue
        let some p := p? | refuse m!"a supply that is not a literal site is handed to a function \
          value: `{args[i]!}`"
        modify fun o => { o with uses := o.uses.push ⟨p, c, r.map ({ · with arrow := j })⟩ }
        j := j + 1
      unless ← isFn e do return (none, none)
      -- it stops between an arrow's supply and its value: a new function, which captured the supply
      if ← endsMidArrow e then return made cx
      return (r.map ({ · with arrow := j }), c)
    | _ => return (none, none)
where
  /-- Whether the head is a matcher. -/
  isMatcherConst (h : Expr) : MetaM Bool := do
    let .const n _ := h | return false
    isMatcher n
  /-- An alternative of a matcher or a choice: run at most once in an invocation. -/
  goAlt (cx : Cx) (pl : Place) (a : Expr) : Nat → ReadM (Option Ref × Option String)
    | 0 => do refuse m!"it nests deeper than {depthLimit} terms (an analysis limit)"
    | fuel + 1 => match a with
      | .lam n t b bi => withLocalDecl n bi t fun x => goAlt cx (pl ++ [0]) (b.instantiate1 x) fuel
      | a => go cx pl a fuel

/-- **The calls of one body**: its data, the sites it hands to function values, and the units it
calls. A parameter is named by its position among the declaration's binders, where a call puts its
arguments. -/
def readUnit (D : Name) : MetaM (UnitD × Array UseAt × Array Name) := withoutModifyingEnv do
  let some eqDef ← getUnfoldEqnFor? D (nonRec := true) | refuse m!"`{D}` has no unfolding equation"
  forallTelescope (← inferType (mkConst eqDef)) fun xs b => do
    let some (_, l, r) := b.eq? | refuse m!"`{eqDef}` is not an equation"
    unless l.getAppArgs == xs do refuse m!"`{eqDef}`'s left side is not `{D}` applied to its binders"
    let isSup (x : Expr) : MetaM Bool := return (← inferType x).isConstOf ``KicsLean.Supply
    -- a second supply starts a lambda the body returns, folded into the equation's binders
    let first := (← xs.findIdxM? isSup).getD xs.size
    let g ← match ← liftedFunOf D with
      | some lf => pure ((← groupEnd D lf).getD xs.size)
      | none => pure (((← (xs.extract (first + 1) xs.size).findIdxM? isSup).map (· + first + 1)).getD xs.size)
    let r ← mkLambdaFVars (xs.extract g xs.size) r
    let mut refs := {}
    for i in [:g] do
      if let some x := xs[i]? then
        if (← whnf (← inferType x)).isForall then
          refs := refs.insert x.fvarId! (some ⟨.param i, 0⟩, none)
    let ((res, _), out) ← (go { refs } [] (zetaSupplies r) depthLimit).run {}
    -- a call of a recursive unit gives its arguments to the unit's fuel levels, not to this level, so
    -- a parameter's position here is no argument's position there: what it returns is not named
    let res := if D.getString! == "G" then none else res
    return ({ sites := out.sites.toList, result := res }, out.uses, out.callees)

/-- **The units a body's returned functions may come from**: the body's, its callees', and theirs. -/
def readProg (D : Name) (depth : Nat := 32) : MetaM (Prog × Array UseAt) := do
  let (u, uses, cs) ← readUnit D
  let mut P := [(D.toString, u)]
  let mut todo := cs.toList
  for _ in [:depth] do
    let next := todo.filter fun c => (P.find? (·.1 == c.toString)).isNone
    if next.isEmpty then return (P, uses)
    todo := []
    for c in next do
      if (P.find? (·.1 == c.toString)).isSome then continue
      let (u, _, cs) ← readUnit c
      P := P ++ [(c.toString, u)]
      todo := todo ++ cs.toList
  refuse m!"more than {depth} calls deep (an analysis limit)"

/-- **Forgetting the places gives the validator's reading**: the sites handed to what calls return,
by path, callee and arrow. The reason when the two differ. -/
def sameUses (D : Name) (uses : Array UseAt) : MetaM (Option MessageData) := do
  let mine := (uses.filterMap fun u => u.callee.map fun c => (u.path, c)).toList
  let theirs := (← Cleap.Meta.PairGen.readOccs D).filterMap fun o => match o.kind with
    | .delegate (.value ⟨.ret c, _⟩) => some (o.path, c)
    | _ => none
  if mine.isPerm theirs then return none
  return some m!"the calls read are {mine}, and the validator's {theirs}"

/-- The last two parts of a unit's name. -/
def short (u : String) : String :=
  let ps := u.splitOn "."
  ".".intercalate (ps.drop (ps.length - 2))

/-- A value, for the tests: where it was made, by which calls, and the arrows consumed. -/
def valText (v : Val) : String :=
  let o := match v.origin with
    | .input k => s!"argument {k}"
    | .made inv u p => s!"made at {p} of `{short u}`" ++
        String.join (inv.map fun (c : CallId) => s!", called at {c.place}")
  s!"{o}, arrow {v.arrow}"

/-- The identities of the function values that a body hands sites to. -/
def identities (D : Name) : MetaM (Array (List Nat × Option Val)) := do
  let (P, uses) ← readProg D
  if let some why ← sameUses D uses then refuse why
  -- the first invocation's arguments, by position
  let n := (← getConstInfo D).type.getForallBinderNames.length
  let ρ : Env := (List.range n).map fun k => some ⟨.input k, 0⟩
  return uses.map fun u => (u.path, u.ref.bind (eval P (2 * P.length + 32) [] D.toString ρ))

/-- `#call_identities D`: each site the body of `D` hands to a function value, and the function's
identity. Emits nothing. -/
elab "#call_identities " g:ident : command => Lean.Elab.Command.liftTermElabM do
  let ls := (← identities g.getId).toList.map fun (p, v) => s!"{p}: {(v.map valText).getD "unknown"}"
  logInfo ("\n".intercalate ls)

end Cleap.Bridge.V22CallRead
