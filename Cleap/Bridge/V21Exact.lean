import Lean

/-!
# Cleap.Bridge.V21Exact: a class's equations, term for term (step V21.2, W4)

A class such as `IsCaseBoolG` states the defining equations of a generated function, and `rfl` proves
them. That fixes the function's values. It does not fix how often the function runs what it is given:
`let _r := c (); c ()` equals `c ()` by `rfl`, and runs `c` twice. What refusal G3 protects is a
statement about runs, so for the functions a step goes through the equations must hold as written.

`exactly S G calls` checks that: each equation `lhs = rhs` of the class `S`, with `lhs` unfolded once
and its match reduced, is `rhs` term for term, wherever the term mentions a call or a function it was
given. Elsewhere (a fuel, a type, an instance) definitional equality is enough. Nothing may be
computed outside the arms: the body is a match on variables, applied to nothing more.
-/

namespace Cleap.Bridge.V21Exact

open Lean Meta

/-- Whether a term mentions one of the constants or variables. -/
def mentionsAny (watch : Array Expr) (e : Expr) : Bool :=
  (e.find? watch.contains).isSome

/-- Whether two terms are the same, term for term wherever one mentions something watched. A binding
or a redex is a difference: it is not reduced, and a function applied to something watched is the
same constant or variable. The types of binders are not run, and not compared.
Terms nested deeper than the limit count as different. -/
def sameRuns (watch : Array Expr) : Nat → Expr → Expr → MetaM Bool
  | 0, _, _ => return false
  | n + 1, a, b => do
    let a := a.consumeMData
    let b := b.consumeMData
    if a == b then return true
    if !mentionsAny watch a && !mentionsAny watch b then return ← isDefEq a b
    match a, b with
    | .app .., .app .. =>
      -- the function is the same one: one with the same values may run its argument otherwise
      let f := a.getAppFn
      unless (f.isConst || f.isFVar) && f == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do
        return false
      (a.getAppArgs.zip b.getAppArgs).allM fun (x, y) => do
        -- and so are its instances, which hold functions
        if (← isClass? (← inferType x)).isSome then return x == y
        sameRuns watch n x y
    | .lam v t c _, .lam _ _ d _ =>
      withLocalDeclD v t fun x => sameRuns watch n (c.instantiate1 x) (d.instantiate1 x)
    | _, _ => return false

/-- One unfolding of a level's application, its match on a constructor reduced: the arm. The error is
the reason there is none. -/
def armOf (e : Expr) : MetaM (Except MessageData Expr) := do
  let .const G _ := e.getAppFn | return .error m!"`{e}` is not a level's application"
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) | return .error m!"`{G}` has no unfolding equation"
  let args := e.getAppArgs
  let ty ← inferType (mkConst eqDef e.getAppFn.constLevels!)
  -- a fuel level's equation is stated of the fuel alone
  let ok ← forallTelescope ty fun xs b => do
    let some (_, _, r) := b.eq? | return none
    let some m ← matchMatcherApp? r | return none
    unless m.remaining.isEmpty && m.discrs.all (·.isFVar) && xs.size ≤ args.size do return none
    return some (xs.size, ← mkLambdaFVars xs r)
  let some (n, r) := ok |
    return .error m!"the body of `{G}` is not a match on its variables, and nothing else"
  let r := mkAppN (r.beta (args.extract 0 n)) (args.extract n args.size)
  let .reduced arm ← reduceMatcher? r | return .error m!"the match of `{G}` does not reduce at `{e}`"
  return .ok arm

/-- **The equations of a class, term for term.** `cls` is the class `S` applied to its functions
(and perhaps not to its last parameters); `calls` are the levels whose calls are compared as written,
beside every function an equation quantifies over; `skip` names the equations left to the caller. The
reason when one doesn't hold so. The unfolding lemmas it makes Lean generate are not kept. -/
def exactly (cls : Expr) (calls : Array Name) (skip : List Name := []) :
    MetaM (Option MessageData) := withoutModifyingEnv do
  let .const S us := cls.getAppFn | return some m!"`{cls}` is not a class"
  let some info := getStructureInfo? (← getEnv) S | return some m!"`{S}` is not a class of equations"
  let ctor := getStructureCtor (← getEnv) S
  forallTelescope (← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams us)
      cls.getAppArgs) fun xs _ => do
    let fields := xs.extract (xs.size - info.fieldNames.size) xs.size
    for (name, x) in info.fieldNames.zip fields do
      if skip.contains name then continue
      let bad ← forallTelescope (← inferType x) fun ys b => do
        let some (_, lhs, rhs) := b.eq? | return some m!"`{name}` is not an equation"
        let funs ← ys.filterM fun y => return (← whnf (← inferType y)).isForall
        let watch := calls.map (mkConst ·) ++ funs
        match ← armOf lhs.headBeta with
        | .error why => return some why
        | .ok arm =>
          if ← sameRuns watch 200 arm rhs.headBeta then return none
          return some (← addMessageContextFull m!"`{lhs}` is `{arm}`, not `{rhs}` as written")
      if let some why := bad then return some why
    return none

end Cleap.Bridge.V21Exact
