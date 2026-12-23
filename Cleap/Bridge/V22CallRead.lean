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
  zetaSupplies CallUse callsOfRun findRecord recordOfRun lamNumber fnText)

/-- A site handed to a function value: its scope (the unit's own supply, or that of the `k`-th lifted
lambda in reading order), its path below that supply, the callee where the value is a call's result
(the validator's name for it), and the value. -/
structure UseAt where
  scope : Option Nat
  path : List Nat
  callee : Option String
  ref : Option Ref
  deriving Inhabited, BEq, Repr

/-- What is read from a body. -/
structure Out where
  sites : Array Site := #[]
  uses : Array UseAt := #[]
  callees : Array Name := #[]
  /-- The places of the lifted lambdas met, in reading order, as the validator numbers them. -/
  lams : Array Place := #[]

/-- The reader's context: the function each local stands for, with the validator's name for it; the
supplies in scope, with their scopes; and whether the term runs at most once in an invocation of the
unit. -/
structure Cx where
  scopes : List (FVarId × Option Nat) := []
  refs : Lean.PersistentHashMap FVarId (Option Ref × Option String) := {}
  once : Bool := true

abbrev ReadM := StateT Out MetaM

/-- A refusal of the reader. -/
def refuse {α : Type} (msg : MessageData) : MetaM α :=
  throwError m!"the calls of the body cannot be read: {msg}"

/-- The nesting the reader follows. Past it the reader refuses: a limit of the analysis. -/
def depthLimit : Nat := 400

/-- The path of a supply below the supply it is built from, by literal sites, and that supply. -/
def sitePath? : Nat → Expr → MetaM (Option (FVarId × List Nat))
  | 0, _ => return none
  | n + 1, e => do
    let e := e.consumeMData
    if let .fvar x := e then return some (x, [])
    unless e.isAppOfArity ``Cleap.Supply.site 2 do return none
    let some (x, p) ← sitePath? n e.appArg! | return none
    let some d := (← whnf e.appFn!.appArg!).rawNatLit? | return none
    return some (x, d :: p)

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
    | .fvar x => return (cx.refs.find? x).getD (none, none)
    | .letE n t v b _ =>
      let r ← go cx (pl ++ [0]) v fuel
      withLetDecl n t v fun x =>
        go { cx with refs := cx.refs.insert x.fvarId! r } (pl ++ [1]) (b.instantiate1 x) fuel
    | .lam n t b bi =>
      if t.isConstOf ``KicsLean.Supply then
        -- a lifted lambda, with a scope of its own
        let k := (← get).lams.size
        modify fun o => { o with lams := o.lams.push pl }
        goGroup { cx with once := false } k pl e fuel
        return made cx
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
      let mut sups : Array (Nat × Option (FVarId × List Nat)) := #[]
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
        if let some (r, c) := cx.refs.find? x then base := some (r, c, 0)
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
        let some (x, p) := p? | refuse m!"a supply that is not a literal site is handed to a function \
          value: `{args[i]!}`"
        let some (_, scope) := cx.scopes.find? (·.1 == x) | refuse m!"a supply that is not built from \
          that of its scope is handed to a function value: `{args[i]!}`"
        modify fun o => { o with uses := o.uses.push ⟨scope, p, c, r.map ({ · with arrow := j })⟩ }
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
      | .lam n t b bi =>
        -- an alternative may be a lifted lambda, which is a value and not the alternative's binder
        if t.isConstOf ``KicsLean.Supply then go cx pl a fuel
        else withLocalDecl n bi t fun x => goAlt cx (pl ++ [0]) (b.instantiate1 x) fuel
      | a => go cx pl a fuel
  /-- The group of a lifted lambda, `fun (s₁ : Supply) x₁ => … fun (sₙ : Supply) xₙ => body`, numbered
  `k`: the body's scope is the last supply's. The others are no scope, as for the validator. -/
  goGroup (cx : Cx) (k : Nat) (pl : Place) (e : Expr) : Nat → ReadM Unit
    | 0 => do refuse m!"it nests deeper than {depthLimit} terms (an analysis limit)"
    | fuel + 1 => do
      let .lam n t b bi := e | discard <| go cx pl e fuel
      withLocalDecl n bi t fun s => do
        let cx' := { cx with scopes := (s.fvarId!, some k) :: cx.scopes }
        let b := b.instantiate1 s
        let .lam m u c ci := b | discard <| go cx' (pl ++ [0]) b fuel
        withLocalDecl m ci u fun x => do
          let c := c.instantiate1 x
          match c with
          | .lam _ v _ _ =>
            if v.isConstOf ``KicsLean.Supply then goGroup cx k (pl ++ [0, 0]) c fuel
            else discard <| go cx' (pl ++ [0, 0]) c fuel
          | _ => discard <| go cx' (pl ++ [0, 0]) c fuel

/-- What is read of one body: its data, the sites it hands to function values, the units it calls, and the
places of its lifted lambdas. -/
structure UnitRead where
  data : UnitD
  uses : Array UseAt
  callees : Array Name
  lams : Array Place

/-- **The calls of one body.** A parameter is named by its position among the declaration's binders, where a call puts its
arguments. -/
def readUnit (D : Name) : MetaM UnitRead := withoutModifyingEnv do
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
    let scopes := match xs[first]? with
      | some s => [(s.fvarId!, none)]
      | none => []
    let ((res, _), out) ← (go { refs, scopes } [] (zetaSupplies r) depthLimit).run {}
    -- a call of a recursive unit gives its arguments to the unit's fuel levels, not to this level, so
    -- a parameter's position here is no argument's position there: what it returns is not named
    let res := if D.getString! == "G" then none else res
    return ⟨{ sites := out.sites.toList, result := res }, out.uses, out.callees, out.lams⟩

/-- **The units a body's returned functions may come from**: the body's, its callees', and theirs; and
what is read of the body itself. -/
def readProg (D : Name) (depth : Nat := 32) : MetaM (Prog × UnitRead) := do
  let own ← readUnit D
  let mut P := [(D.toString, own.data)]
  let mut todo := own.callees.toList
  for _ in [:depth] do
    let next := todo.filter fun c => (P.find? (·.1 == c.toString)).isNone
    if next.isEmpty then return (P, own)
    todo := []
    for c in next do
      if (P.find? (·.1 == c.toString)).isSome then continue
      let u ← readUnit c
      P := P ++ [(c.toString, u.data)]
      todo := todo ++ u.callees.toList
  refuse m!"more than {depth} calls deep (an analysis limit)"

/-- **Forgetting the places gives the validator's reading**: the sites handed to what calls return,
by scope, path and callee. The reason when the two differ. -/
def sameUses (D : Name) (uses : Array UseAt) : MetaM (Option MessageData) := do
  let mine := (uses.filterMap fun u => u.callee.map fun c => (u.scope, u.path, c)).toList
  let theirs := (← Cleap.Meta.PairGen.readOccs D).filterMap fun o => match o.kind with
    | .delegate (.value ⟨.ret c, _⟩) => some (o.scope, o.path, c)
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
  let (P, own) ← readProg D
  if let some why ← sameUses D own.uses then refuse why
  -- the first invocation's arguments, by position
  let n := (← getConstInfo D).type.getForallBinderNames.length
  let ρ : Env := (List.range n).map fun k => some ⟨.input k, 0⟩
  return own.uses.map fun u => (u.path, u.ref.bind (eval P (2 * P.length + 32) [] D.toString ρ))

/-! ## The uses, named as the lifter's record names them (step V24.2)

The record and the reading are made into lists of one type, `NamedUse`, and compared as multisets
(`agree`). A use one side has once and the other twice is a difference, and so is one with another scope:
paths are relative to the supply of their scope. -/

/-- A returned function, as both the record and the reading name it. -/
inductive NamedFn where
  /-- What the call at a place of the body returned, `arrow` arrows later. -/
  | call (p : Place) (arrow : Nat)
  /-- The unit's parameter, by position. -/
  | param (i arrow : Nat)
  /-- A lifted lambda of the unit, by the record's number. -/
  | lam (k arrow : Nat)
  /-- Not a function that both can name. The two sides are given different texts, so it never agrees. -/
  | other (what : String)
  deriving DecidableEq, Repr

/-- A site handed to a function that a call returned: its scope, its path there, and the function. -/
structure NamedUse where
  scope : Option Nat
  path : List Nat
  fn : NamedFn
  deriving DecidableEq, Repr

/-- **One-to-one agreement (S5)**: each use is recorded as often as it is read. -/
def agree {α : Type} [DecidableEq α] (recorded read : List α) : Bool :=
  (recorded ++ read).all fun u => recorded.count u == read.count u

/-- H1. -/
theorem agree_iff {α : Type} [DecidableEq α] {xs ys : List α} :
    agree xs ys = true ↔ ∀ u, xs.count u = ys.count u := by
  unfold agree
  rw [List.all_eq_true]
  constructor
  · intro h u
    by_cases hu : u ∈ xs ++ ys
    · exact eq_of_beq (h u hu)
    · rw [List.mem_append, not_or] at hu
      rw [List.count_eq_zero_of_not_mem hu.1, List.count_eq_zero_of_not_mem hu.2]
  · intro h u _
    exact beq_iff_eq.mpr (h u)

/-- The uses that one side has more often than the other: the record's first. -/
def surplus (recorded read : List NamedUse) : List NamedUse × List NamedUse :=
  (read.foldl List.erase recorded, recorded.foldl List.erase read)

/-- The record's uses of returned functions, for body `D` with binders `names`. -/
def recordedUses (D : Name) (names : List Name) (calls : Array CallUse) : List NamedUse :=
  calls.toList.map fun u =>
    let other : NamedFn := .other s!"the record: {fnText u.fn.base}"
    { scope := u.scope, path := u.path, fn := match u.fn.base with
      | .ret _ (.at D' p) => if D' == D then .call p u.fn.arrow else other
      | .param x => match names.findIdx? (·.toString == x) with
        | some i => .param i u.fn.arrow
        | none => other
      | .lam k => .lam k u.fn.arrow
      | _ => other }

/-- **The uses of returned functions read from `D`**, which has `arity` binders, named as the record does. `number` gives the
record's number of the reader's `k`-th lambda. A value that a callee made is named by the call in `D`
that led to it. One written in `D` as an argument of a call has no name but that call's; one bound before
it is its lambda. -/
def readUses (D : Name) (arity : Nat) (number : Nat → Nat) (P : Prog) (own : UnitRead) : List NamedUse :=
  let ρ : Env := (List.range arity).map fun k => some ⟨.input k, 0⟩
  let value := eval P (2 * P.length + 32) [] D.toString ρ
  own.uses.toList.filterMap fun u => u.callee.map fun c =>
    let other : NamedFn := .other s!"the body: what `{c}` returns"
    -- the result of the call at `p`, after the arrows that `v` has consumed since
    let call (p : Place) (v : Val) : NamedFn :=
      match value ⟨.ret p, 0⟩ with
      | some w => if w.origin = v.origin && w.arrow ≤ v.arrow then .call p (v.arrow - w.arrow) else other
      | none => other
    let fn : NamedFn := match u.ref with
      | none => other
      | some r => match value r, r.base with
        | none, .ret p => .call p r.arrow
        | none, _ => other
        | some v, _ => match v.origin with
          | .input i => .param i v.arrow
          | .made inv _ p => match inv.getLast? with
            | some c => call c.place v
            | none => match own.data.sites.find? fun c => p.dropLast == c.place && !p.isEmpty with
              | some c => call c.place v
              | none => match own.lams.findIdx? (· == p) with
                | some k => .lam (number k) v.arrow
                | none => other
    { scope := u.scope.map number, path := u.path, fn }

/-- **The record of `D` against the reading of its body**: how many uses the two have, which are the same;
or the uses that one has more often. `none` when `D` has no record. `change` alters the record, in tests. -/
def compareUses (D : Name) (change : List NamedUse → List NamedUse := id) :
    MetaM (Option (Except (List NamedUse × List NamedUse) Nat)) := do
  let .ok (k, rec) ← findRecord D | return none
  let .ok r := recordOfRun k.unit rec | return none
  let names := (← getConstInfo D).type.getForallBinderNames
  let recorded := change (recordedUses D names (callsOfRun k.unit rec))
  let (P, own) ← readProg D
  let read := readUses D names.length (lamNumber r) P own
  return some (if agree recorded read then .ok recorded.length else .error (surplus recorded read))

/-- `#call_identities D`: each site the body of `D` hands to a function value, and the function's
identity. Emits nothing. -/
elab "#call_identities " g:ident : command => Lean.Elab.Command.liftTermElabM do
  let ls := (← identities g.getId).toList.map fun (p, v) => s!"{p}: {(v.map valText).getD "unknown"}"
  logInfo ("\n".intercalate ls)

end Cleap.Bridge.V22CallRead
