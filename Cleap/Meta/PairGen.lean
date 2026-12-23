import Cleap.Meta.PairTarget
import Cleap.Bridge.A6Refine
import Cleap.Bridge.CaseRec
import Cleap.Bridge.A7Rules
import Cleap.Bridge.A8Unused
import Cleap.Bridge.PairRouteAt
import Cleap.Bridge.NoAtomRules
import Cleap.Bridge.CoverJoint
import Cleap.Meta.Messages
library_module bridge

/-!
# Cleap.Meta.PairGen: the generated pairing of a number query (step V4)

Metaprogram module (exempt from the text check by name). doc/TASK-V4.md; Fable's architecture
ruling for V4.

`#logic_pairing q` emits, for a number query `q` whose source term (`source% q`) is in the table
below:

* `q.T`, `q.toRef_eq` (`Cleap.Meta.PairTarget`): the runs' reference form;
* `q.cmpF : CmpF q.ctx [] .nil (source% q) fun n => (q.L n root).toRef` (completeness, fuel
  chosen after the derivation);
* `q.snd : ∀ n σ, Coherent σ → Snd σ .nil (source% q) (q.L n root).toRef` (soundness).

Both proofs are built as terms, bottom up, by applying the rules of `PairComplete*`,
`PairSound`, `PairLetF`, `PairRec`, `S5Guard` and `PairGenRules` with explicit families (`A`,
`B`, `tz`, `st`, roots and supplies from the translation), goal-directed: each rule's conclusion
is unified with the goal, and its premises become the next goals.

| Source | Completeness (`CmpF`) | Soundness (`Snd`) |
| --- | --- | --- |
| `var`, `nzero`, `free`, `failed` | `Cmp.toF` of `Cmp.var`/`nzero`/`free`/`failed` | `Snd.var`/`nzero`/`free`/`failed` |
| `succ e` | `PairRecGen.CmpF.succ` | `Snd.succ` |
| `choice a b` | `PairRoute.CmpF.choice` | `Snd.choice` |
| `guard (atom …) e` | `PairRoute.CmpF.atom` | `Snd.atom` |
| `let_ e₁ e₂`, `e₁`'s target fuel-free | `PairGenRules.CmpF.letC` | `Snd.let_` |
| `let_ e₁ e₂` | `PairLetF.CmpF.letF`, `LetCmp.of_mono` | `Snd.let_` |
| `let_ e₁ e₂`, `e₂` reads nothing of an `e₁` that allocates | `PairLetF.CmpF.letDrop`, `A7Rules.Demandless.of_unneeded` (step A8) | `A8Unused.Snd.letUnread` |
| `recNat s z f` | `PairRec.CmpF.recNat` (`s` complete at one fuel) | `Snd.recNat` |
| `rec2 s z o f`, a recursion that steps by two | `A8RecTwo.CmpF.rec2`, as `recNat` (step A8) | `A8RecTwo.Snd.rec2` |
| `caseNat s z f`, no recursion inside | `Cmp.toF` at fuel 1 of `Cmp.case` | `Snd.case` |
| `caseNat s z f`, recursion in a branch, `s`'s target fuel-free | `CaseRec.CmpF.caseF` (step V6.4) | `Snd.case` |
| `caseNat s z f`, `s`'s target depends on the fuel | `CaseRec.CmpF.caseRec`, each premise generated (step V7.1) | `Snd.case` |
| `caseNat s z f`, `f` does not read the predecessor, no recursion inside | `A7Rules.Cmp.caseSkip` (step A7) | `A7Rules.Snd.caseSkip` |
| `caseNat s z f` with `f` a case on the predecessor, one match in the program | `A7Rules.Cmp.caseThree`, `CmpF.caseThree` (step A7) | `A7Rules.Snd.caseThree` |

Inside `Cmp` (a scrutinee, a case): `Cmp.var`, `nzero`, `failed`, `succ`, `free`, `choice`,
`atom`, `PairRoute.Cmp.letVar`, `PairGenRules.Cmp.letC`, `PairGenRules.Cmp.letDrop`, `PairGenRules.Cmp.caseC`.

**Side goals** (the table of Fable's ruling): a root's typing by `rfl`; freshness and membership
on literal root lists by `decide`; supports built structurally (`Supp` constructors,
`Supp.recL`, `Supp.caseL`, `PairGenRules.Supp.choice2`, the environment's support,
`Supp.mono_append`); monotonicity at the reference level (`Approx.refl`, hypotheses,
`Approx.succ`, `PairGenRules.recL_mono_all`, `CaseRec.caseL_mono_all`, `choice2_mono`); an atom's operands by `rfl`. A goal
outside the table is a refusal naming it.

Refused (each with a message): strict equality `=:=`, a checked conditional, a guard whose
condition is not an atom, a recursion in `Cmp` position, a premise of `CmpF.caseRec` that can't be discharged (named, with the subterm), a root that the program does not fix, and a program that does not match its source
(the differ's report).
-/

namespace Cleap.Meta.PairGen

open Lean Meta

/-! ## Applying a rule -/

/-- The rules applied, in order (the record of a generated proof). -/
abbrev RuleLog := IO.Ref (Array Name)

/-- Applies the theorem `c` to the goal `g`, with the arguments named in `named` (binder
names of `c`'s statement); the conclusion is unified with the goal. Returns the remaining
arguments that are proofs, by binder name, in order. -/
def applyRule (log : RuleLog) (g : MVarId) (c : Name) (named : List (Name × Expr)) :
    MetaM (Array (Name × MVarId)) := g.withContext do
  let e ← mkConstWithFreshMVarLevels c
  let ty ← inferType e
  let names ← forallTelescope ty fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
  let (mvs, bis, concl) ← forallMetaTelescope ty
  for (n, v) in named do
    let some i := names.idxOf? n | refuse m!"internal: `{c}` has no argument `{n}`"
    unless ← isDefEq mvs[i]! v do
      refuse m!"internal: `{v}` does not fit `{c}`'s argument `{n}` : {← inferType mvs[i]!}"
  -- Instance arguments whose type is known are synthesized, before and after the conclusion is
  -- unified (an instance that occurs only in a premise, such as `MonoTarget`, is otherwise
  -- left undetermined).
  let synthInsts : MetaM Unit := do
    for i in [0:mvs.size] do
      let m := mvs[i]!.mvarId!
      if bis[i]!.isInstImplicit && !(← m.isAssigned) then
        let t ← instantiateMVars (← m.getType)
        unless t.hasExprMVar do
          let some inst ← synthInstance? t
            | refuse m!"internal: no instance{indentExpr t}\nfor `{c}`"
          unless ← isDefEq mvs[i]! inst do
            refuse m!"internal: the instance{indentExpr t}\ndoes not fit `{c}`"
  synthInsts
  let goal ← instantiateMVars (← g.getType)
  unless ← isDefEq concl goal do
    refuse m!"internal: `{c}` does not conclude the goal{indentExpr goal}\nits conclusion is\
      {indentExpr (← instantiateMVars concl)}"
  synthInsts
  g.assign (mkAppN e mvs)
  log.modify (·.push c)
  let mut out := #[]
  for i in [0:mvs.size] do
    let m := mvs[i]!.mvarId!
    unless ← m.isAssigned do
      if ← isProp (← m.getType) then out := out.push (names[i]!, m)
      else
        refuse m!"internal: `{c}`'s argument `{names[i]!}` is not determined by the goal"
  return out

/-- The goal of the argument `n`. -/
def argGoal (gs : Array (Name × MVarId)) (n : Name) : MetaM MVarId := do
  match gs.find? (·.1 == n) with
  | some (_, g) => return g
  | none => refuse m!"internal: no premise `{n}`"

/-! ## Side goals -/

/-- Closes a decidable proposition about literal lists by `decide`, after evaluating it. -/
def solveDecide (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let d ← mkDecide ty
  let r ← withAtLeastTransparency .default <| whnf d
  unless r.isConstOf ``true do
    refuse m!"a side condition on roots does not hold:{indentExpr ty}"
  g.assign (← mkDecideProof ty)

/-- Closes an equation by `rfl`. -/
def solveRfl (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, l, r) := ty.eq? | refuse m!"internal: not an equation{indentExpr ty}"
  unless ← isDefEq l r do refuse m!"a side condition is not `rfl`:{indentExpr ty}"
  g.assign (← mkEqRefl l)

/-- The entries of a target environment (`TEnv`), innermost first. -/
partial def tenvEntries (τ : Expr) : MetaM (List Expr) := do
  let τ ← whnf τ
  match τ.getAppFn.constName? with
  | some ``Cleap.Bridge.PairComplete.TEnv.nil => return []
  | some ``Cleap.Bridge.PairComplete.TEnv.cons =>
    return τ.appFn!.appArg!.headBeta :: (← tenvEntries τ.appArg!)
  | _ => refuse m!"internal: a target environment that is not a literal:{indentExpr τ}"

/-- The proof of `Supp R t` from a hypothesis `h : SuppEnv R τ` when `t` is an entry of `τ`. -/
def suppFromEnv (h : Expr) (t : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType h)
  unless ty.isAppOf ``Cleap.Bridge.PairComplete.SuppEnv do return none
  let es ← tenvEntries ty.appArg!
  let mut cur := h
  for e in es do
    if ← isDefEq e t then return some (← mkAppM ``And.left #[cur])
    cur ← mkAppM ``And.right #[cur]
  return none

mutual

/-- **Supports**, structurally. -/
partial def solveSupp (log : RuleLog) (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ty ← whnfR ty
  unless ty.isAppOfArity ``Cleap.Bridge.PairComplete.Supp 2 do
    refuse m!"internal: not a support goal{indentExpr ty}"
  let R := ty.appFn!.appArg!
  let t := ty.appArg!.headBeta
  -- A hypothesis, at `R` or below it (`Supp.mono_append`), or an entry of a supported environment.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dty ← instantiateMVars d.type
    if dty.isAppOfArity ``Cleap.Bridge.PairComplete.Supp 2 then
      if ← isDefEq dty.appArg! t then
        if ← isDefEq dty.appFn!.appArg! R then g.assign d.toExpr; return
        let X ← mkFreshExprMVar (some (mkApp (mkConst ``List [0])
          (mkApp (mkConst ``List [0]) (mkConst ``Nat))))
        if ← isDefEq R (← mkAppM ``HAppend.hAppend #[X, dty.appFn!.appArg!]) then
          g.assign (← mkAppM ``Cleap.Bridge.PairComplete.Supp.mono_append #[X, d.toExpr])
          return
    if dty.isAppOf ``Cleap.Bridge.PairComplete.SuppEnv then
      if let some pf ← suppFromEnv d.toExpr t then
        let pty ← inferType pf
        let R' := (← whnfR pty).appFn!.appArg!
        if ← isDefEq R' R then g.assign pf; return
        let X ← mkFreshExprMVar (some (mkApp (mkConst ``List [0])
          (mkApp (mkConst ``List [0]) (mkConst ``Nat))))
        if ← isDefEq R (← mkAppM ``HAppend.hAppend #[X, R']) then
          g.assign (← mkAppM ``Cleap.Bridge.PairComplete.Supp.mono_append #[X, pf])
          return
  let t' ← whnfR t
  let rule ← match t'.getAppFn.constName? with
    | some ``KicsLean.N.L.zero => pure ``Cleap.Bridge.PairComplete.Supp.zero
    | some ``KicsLean.N.L.succ => pure ``Cleap.Bridge.PairComplete.Supp.succ
    | some ``KicsLean.N.L.fail => pure ``Cleap.Bridge.PairComplete.Supp.fail
    | some ``KicsLean.N.L.cut => pure ``Cleap.Bridge.PairComplete.Supp.cut
    | some ``KicsLean.N.L.hole => pure ``Cleap.Bridge.PairComplete.Supp.hole
    | some ``Cleap.choice2 => pure ``Cleap.Bridge.PairGenRules.Supp.choice2
    | some ``Cleap.Bridge.PairRec.recL => pure ``Cleap.Bridge.PairRec.Supp.recL
    | some ``Cleap.Bridge.A8RecTwo.rec2L => pure ``Cleap.Bridge.A8RecTwo.Supp.rec2L
    | some ``Cleap.Bridge.PVal.caseL => pure ``Cleap.Bridge.PairComplete.Supp.caseL
    | some ``Cleap.Bridge.A7Case.caseV => pure ``Cleap.Bridge.A7Rules.Supp.caseV
    | some ``KicsLean.ensure.L =>
      if (← whnfR t'.getAppArgs[t'.getAppNumArgs - 2]!).isAppOf ``KicsLean.linAtom then
        pure ``Cleap.Bridge.PairGenRules.Supp.ensureL_linAtom
      else refuse m!"a support side goal outside V4's table (a guard that is not an atom):{indentExpr ty}"
    | _ => refuse m!"a support side goal outside V4's table:{indentExpr ty}"
  let g' ← g.replaceTargetDefEq (mkAppN ty.appFn!.appFn! #[R, t'])
  for (_, sg) in ← applyRule log g' rule [] do solveSide log sg

/-- **Monotonicity at the reference level**: `Approx a b`. -/
partial def solveApprox (log : RuleLog) (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``KicsLean.N.L.Approx 2 do
    refuse m!"internal: not an approximation goal{indentExpr ty}"
  let a := ty.appFn!.appArg!.headBeta
  let b := ty.appArg!.headBeta
  let g ← g.replaceTargetDefEq (mkApp2 (mkConst ``KicsLean.N.L.Approx) a b)
  if ← withReducible (isDefEq a b) then
    g.assign (mkApp (mkConst ``KicsLean.N.L.Approx.refl) a); return
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← withReducible (isDefEq d.type (← g.getType)) then g.assign d.toExpr; return
  let a' ← whnfR a
  let rule ← match a'.getAppFn.constName? with
    | some ``KicsLean.N.L.succ => pure ``KicsLean.N.L.Approx.succ
    | some ``Cleap.Bridge.PairRec.recL => pure ``Cleap.Bridge.PairGenRules.recL_mono_all
    | some ``Cleap.Bridge.A8RecTwo.rec2L => pure ``Cleap.Bridge.A8RecTwo.rec2L_mono_all
    | some ``Cleap.Bridge.PVal.caseL => pure ``Cleap.Bridge.CaseRec.caseL_mono_all
    | some ``Cleap.Bridge.A7Case.caseV => pure ``Cleap.Bridge.A7Rules.caseV_mono_all
    | some ``Cleap.choice2 => pure ``Cleap.choice2_mono
    | some ``KicsLean.ensure.L =>
      if (← whnfR a'.getAppArgs[a'.getAppNumArgs - 2]!).isAppOf ``KicsLean.linAtom then
        pure ``Cleap.Bridge.PairGenRules.ensureL_linAtom_mono
      else refuse m!"a monotonicity side goal outside V4's table (a guard that is not an atom):{indentExpr ty}"
    | _ => refuse m!"a monotonicity side goal outside V4's table:{indentExpr ty}"
  -- The value type is named so that `choice2_mono`'s instances can be synthesized.
  let aTy ← inferType a
  let named := if rule == ``Cleap.choice2_mono then [(`α, aTy)] else []
  for (_, sg) in ← applyRule log g rule named do solveSide log sg

/-- **A side goal**, by its form, after introducing its binders. -/
partial def solveSide (log : RuleLog) (g : MVarId) : MetaM Unit := do
  let (_, g) ← g.intros
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  match ty.getAppFn.constName? with
  | some ``Cleap.Bridge.PairComplete.Supp => solveSupp log g
  | some ``KicsLean.N.L.Approx => solveApprox log g
  | some ``Eq => solveRfl g
  | some ``Not | some ``Membership.mem => solveDecide g
  | some ``LE.le =>
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isDefEq d.type ty then g.assign d.toExpr; return
    let a := ty.getAppArgs[2]!
    let pf ← mkAppM ``Nat.le_refl #[a]
    unless ← isDefEq (← inferType pf) ty do refuse m!"a fuel comparison outside V4's table:{indentExpr ty}"
    g.assign pf
  | some ``Cleap.Bridge.PairCompleteF.Refines | some ``Cleap.Bridge.PairLetF.BodyMono
  | some ``Cleap.Bridge.PairRec.StepMono | some ``Cleap.Bridge.PairSound.OpRel =>
    let g ← g.replaceTargetDefEq (← whnfD ty)
    solveSide log g
  | some ``Cleap.Bridge.PairLetF.LetCmp =>
    for (_, sg) in ← applyRule log g ``Cleap.Bridge.PairLetF.LetCmp.of_mono [] do
      solveSide log sg
  | some ``And =>
    let [g₁, g₂] ← g.apply (mkConst ``And.intro) | refuse m!"internal: {ty}"
    solveSide log g₁; solveSide log g₂
  | some ``Cleap.Bridge.PairSound.OpsRel =>
    let rule := if (← whnf ty.appFn!.appArg!).isAppOf ``List.nil then
      ``Cleap.Bridge.PairSound.OpsRel.nil else ``Cleap.Bridge.PairSound.OpsRel.cons
    for (_, sg) in ← applyRule log g rule [] do solveSide log sg
  | some ``Cleap.Bridge.PairGenRules.OpsSupp =>
    let rule := if (← whnf ty.appArg!).isAppOf ``List.nil then
      ``Cleap.Bridge.PairGenRules.OpsSupp.nil else ``Cleap.Bridge.PairGenRules.OpsSupp.cons
    for (_, sg) in ← applyRule log g rule [] do solveSide log sg
  | some ``KicsLean.OpsLe =>
    let rule := if (← whnf ty.appFn!.appArg!).isAppOf ``List.nil then
      ``KicsLean.OpsLe.nil else ``KicsLean.OpsLe.cons
    for (_, sg) in ← applyRule log g rule [] do solveSide log sg
  | some ``KicsLean.ApproxOrder.le =>
    let ty' ← withReducibleAndInstances (whnf ty)
    if ty'.isAppOf ``KicsLean.ApproxOrder.le then
      refuse m!"an order side goal outside V4's table (not at the reference numbers):{indentExpr ty}"
    solveSide log (← g.replaceTargetDefEq ty')
  | _ =>
    -- `ApproxOrder.le` at the reference numbers unfolds to `Approx`.
    let ty' ← whnfR ty
    if ty'.isAppOf ``KicsLean.N.L.Approx then
      solveApprox log (← g.replaceTargetDefEq ty')
    else
      refuse m!"a side goal outside V4's table:{indentExpr ty}"

end

/-! ## The completeness emitter -/

/-- The roots and supplies the translation assigned. -/
structure Gen where
  /-- The term the proofs are built about, with the source term it stands for. -/
  pred : Predicted
  roots : Roots
  log : RuleLog

/-- The term the proofs are built about. -/
def Gen.src (gen : Gen) : Expr := gen.pred.term

/-- The roots of unknowns and choices allocated in the subterm at `path` (a `let`'s `X`). -/
def rootsUnder (gen : Gen) (src : Expr) (path : Path) : MetaM Expr := do
  -- Walk the subterm and collect, in source order.
  let rec walk (p : Path) (e : Expr) (fuel : Nat) : MetaM (Array Expr) := do
    match fuel with
    | 0 => return #[]
    | fuel + 1 =>
      let (c, args) ← viewTm e
      let mut acc := #[]
      if c == ``Cleap.Source.Tm.free || c == ``Cleap.Source.Tm.choice then
        if let some r := gen.roots.get? p then acc := acc.push (← instantiateMVars r)
      -- A `let` whose body is `nzero`, or reads nothing of it, drops its bound term, as `tgt` does:
      -- the roots there are never assigned and are not part of the target. Its body's roots are.
      let dropped ← if c == ``Cleap.Source.Tm.let_ then
          isNZero args[4]! <||> bindsUnread gen.roots p args[4]! else pure false
      let kids : List (Nat × Expr) := match c with
        | ``Cleap.Source.Tm.let_ => if dropped then [(1, args[4]!)] else [(0, args[3]!), (1, args[4]!)]
        | ``Cleap.Source.Tm.choice => [(0, args[2]!), (1, args[3]!)]
        | ``Cleap.Source.Tm.succ => [(0, args[1]!)]
        | ``Cleap.Source.Tm.guard => [(1, args[3]!)]
        | ``Cleap.Source.Tm.recNat => [(0, args[2]!), (1, args[3]!), (2, args[4]!)]
        | ``Cleap.Source.Tm.rec2 => [(0, args[2]!), (1, args[3]!), (2, args[4]!), (3, args[5]!)]
        | ``Cleap.Source.Tm.caseNat => [(0, args[2]!), (1, args[3]!), (2, args[4]!)]
        | _ => []
      for (i, k) in kids do acc := acc ++ (← walk (i :: p) k fuel)
      return acc
  let rs ← walk path src 10000
  mkListLit (mkApp (mkConst ``List [0]) (mkConst ``Nat)) rs.toList

/-- The families of the alternatives of a recursion that steps by two (step A8): at zero, at one, and
the step over the term `p` two below and the result `q` there. -/
def recTwoFamilies (gen : Gen) (path : Path) (eargs : Array Expr) (τ : List Expr) :
    MetaM (Expr × Expr × Expr) :=
  withLocalDeclD `j (mkConst ``Nat) fun j => do
    let tz ← mkLambdaFVars #[j] (← tgt gen.roots false (1 :: path) eargs[3]! τ j)
    let to ← mkLambdaFVars #[j] (← tgt gen.roots false (2 :: path) eargs[4]! τ j)
    let st ← withLocalDeclD `p refTy fun p => withLocalDeclD `q refTy fun q => do
      mkLambdaFVars #[j, p, q] (← tgt gen.roots false (3 :: path) eargs[5]! (q :: p :: τ) j)
    pure (tz, to, st)

/-- The root at a source position. -/
def rootAt (gen : Gen) (path : Path) : MetaM Expr := do
  match gen.roots.get? path with
  | some r => instantiateMVars r
  | none => refuse m!"internal: no root at {toString path}"

/-- The freshness of the root at `path` (`p ∉ R`, `c ∉ R`): by `decide`; when it fails, the
message names the two allocations that share the root. -/
def solveFresh (gen : Gen) (path : Path) (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ok ← withAtLeastTransparency .default <| whnf (← mkDecide ty)
  if ok.isConstOf ``true then g.assign (← mkDecideProof ty); return
  let r ← rootAt gen path
  let mut other : MessageData := m!"an enclosing allocation"
  for (p, v) in gen.roots.toList do
    if p != path && (← isDefEq (← instantiateMVars v) r) then
      other := m!"the allocation at {← gen.pred.show p}"
  let here := m!"the allocation at {← gen.pred.show path}"
  refuse m!"two allocations share one site (root{indentExpr r}): {here}\nand {other}\n\
    (the disjointness goal{indentExpr ty}\nfails)"

/-- Whether the target of `e` under `τ` depends on the fuel. -/
def fuelFree (gen : Gen) (path : Path) (e : Expr) (τ : List Expr) : MetaM (Option Expr) :=
  withLocalDeclD `j (mkConst ``Nat) fun j => do
    let t ← instantiateMVars (← tgt gen.roots false path e τ j)
    return if t.containsFVar j.fvarId! then none else some t

/-- Whether the successor branch `f` of a case does not read its predecessor (step A7, Z1). -/
def ignoresPred (f : Expr) : MetaM Bool := do
  let r ← withTransparency .all (whnf (← mkAppM ``Cleap.Source.Tm.readsIdx #[f, mkNatLit 0]))
  return r.isConstOf ``false

/-- `Demandless f` for a branch that does not read its variable. -/
def solveUnread (log : RuleLog) (g : MVarId) : MetaM Unit := do
  let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Demandless.of_unread []
  let g ← argGoal gs `h
  g.withContext do g.assign (← mkEqRefl (mkConst ``false))

/-- `Demandless f` for the body of a `let` that does not need the variable (step A8). -/
def solveUnneeded (log : RuleLog) (g : MVarId) : MetaM Unit := do
  let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Demandless.of_unneeded []
  let g ← argGoal gs `h
  g.withContext do g.assign (← mkEqRefl (mkConst ``false))

/-- `Needs x f` for the successor branch of a match of three alternatives: a case on `x` below
`let`s (`innerCase?`). -/
partial def solveNeeds (log : RuleLog) (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if (← viewTm ty.appArg!).1 == ``Cleap.Source.Tm.let_ then
    solveNeeds log (← argGoal (← applyRule log g ``Cleap.Bridge.A7Rules.Needs.let_ []) `h)
  else discard <| applyRule log g ``Cleap.Bridge.A7Rules.Needs.case []

/-- The fuel at which a case with no recursion inside is complete: one level for each hole a matcher
narrows, so two when the program has a match of three alternatives. -/
def Gen.caseFuel (gen : Gen) : Nat := if gen.roots.three.isEmpty then 1 else 2

/-- The arguments of a `CmpF`, `Cmp` or `Snd` goal. -/
def goalArgs (g : MVarId) (c : Name) (k : Nat) : MetaM (Array Expr) := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity c k do refuse m!"internal: expected a `{c}` goal:{indentExpr ty}"
  return ty.getAppArgs

mutual

/-- **Completeness at one fuel** (`Cmp S R τ e t`, at the literal fuel `m`). -/
partial def emitCmp (gen : Gen) (path : Path) (m : Nat) (g : MVarId) : MetaM Unit := g.withContext do
  let args ← goalArgs g ``Cleap.Bridge.PairComplete.Cmp 6
  let τ ← tenvEntries args[3]!
  let (c, eargs) ← viewTm args[4]!
  let log := gen.log
  match c with
  | ``Cleap.Source.Tm.var =>
    let _ ← applyRule log g ``Cleap.Bridge.PairComplete.Cmp.var [(`x, eargs[2]!)]
  | ``Cleap.Source.Tm.nzero => let _ ← applyRule log g ``Cleap.Bridge.PairComplete.Cmp.nzero []
  | ``Cleap.Source.Tm.failed => let _ ← applyRule log g ``Cleap.Bridge.PairComplete.Cmp.failed []
  | ``Cleap.Source.Tm.succ =>
    let gs ← applyRule log g ``Cleap.Bridge.PairComplete.Cmp.succ []
    emitCmp gen (0 :: path) m (← argGoal gs `he)
  | ``Cleap.Source.Tm.free =>
    let gs ← applyRule log g ``Cleap.Bridge.PairComplete.Cmp.free [(`p, ← rootAt gen path)]
    solveSide log (← argGoal gs `hS); solveFresh gen path (← argGoal gs `hp)
  | ``Cleap.Source.Tm.choice =>
    let a ← tgt gen.roots false (0 :: path) eargs[2]! τ (mkNatLit m)
    let b ← tgt gen.roots false (1 :: path) eargs[3]! τ (mkNatLit m)
    let gs ← applyRule log g ``Cleap.Bridge.PairComplete.Cmp.choice
      [(`c, ← rootAt gen path), (`a, mkLambda `_u .default (mkConst ``Unit) a),
       (`b, mkLambda `_u .default (mkConst ``Unit) b)]
    solveSide log (← argGoal gs `hS); solveFresh gen path (← argGoal gs `hc)
    emitCmp gen (0 :: path) m (← argGoal gs `h₁)
    emitCmp gen (1 :: path) m (← argGoal gs `h₂)
  | ``Cleap.Source.Tm.guard =>
    let gs ← applyRule log g ``Cleap.Bridge.PairComplete.Cmp.atom
      [(`n, mkNatLit m), (`s, ← rootAt gen path)]
    emitCmp gen (1 :: path) m (← argGoal gs `he)
  | ``Cleap.Source.Tm.let_ =>
    let (c₁, a₁) ← viewTm eargs[3]!
    if ← isNZero eargs[4]! then
      -- As `tgt`, `emitCmpF` and `emitSnd`: the bound term is never translated.
      let gs ← applyRule log g ``Cleap.Bridge.PairGenRules.Cmp.letDrop []
      let _ ← applyRule log (← argGoal gs `hd) ``Cleap.Bridge.PairLetF.Demandless.nzero []
      emitCmp gen (1 :: path) m (← argGoal gs `h₂)
    else if ← bindsUnread gen.roots path eargs[4]! then
      let gs ← applyRule log g ``Cleap.Bridge.PairGenRules.Cmp.letDrop []
      solveUnneeded log (← argGoal gs `hd)
      emitCmp gen (1 :: path) m (← argGoal gs `h₂)
    else if c₁ == ``Cleap.Source.Tm.var then
      let gs ← applyRule log g ``Cleap.Bridge.PairRoute.Cmp.letVar [(`x, a₁[2]!)]
      emitCmp gen (1 :: path) m (← argGoal gs `h₂)
    else
      let t₁ ← tgt gen.roots false (0 :: path) eargs[3]! τ (mkNatLit m)
      let gs ← applyRule log g ``Cleap.Bridge.PairGenRules.Cmp.letC
        [(`X, ← rootsUnder gen eargs[3]! (0 :: path)), (`t₁, t₁)]
      emitCmp gen (0 :: path) m (← argGoal gs `h₁)
      solveSide log (← argGoal gs `hs)
      emitCmp gen (1 :: path) m (← argGoal gs `h₂)
  | ``Cleap.Source.Tm.caseNat =>
    unless m ≥ gen.caseFuel do refuse m!"internal: a case at fuel {m}"
    if gen.roots.isInner path then
      match ← knownAt path eargs[2]! τ with
      | none =>
        let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Cmp.knownZero []
        solveRfl (← argGoal gs `hx)
        return ← emitCmp gen (1 :: path) m (← argGoal gs `ha)
      | some w =>
        let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Cmp.knownSucc [(`w, w)]
        solveRfl (← argGoal gs `hx)
        return ← emitCmp gen (2 :: path) m (← argGoal gs `hb)
    let X ← rootsUnder gen eargs[2]! (0 :: path)
    if gen.roots.isThree path then
      let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Cmp.caseThree [(`X, X), (`n, mkNatLit (m - 2))]
      emitCmp gen (0 :: path) m (← argGoal gs `hs)
      solveSide log (← argGoal gs `hts)
      emitCmp gen (1 :: path) m (← argGoal gs `hz)
      solveNeeds log (← argGoal gs `hd)
      emitCmp gen (2 :: path) m (← argGoal gs `ha)
      return ← emitCmp gen (2 :: path) m (← (← argGoal gs `hb).intro1).2
    if ← ignoresPred eargs[4]! then
      let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Cmp.caseSkip [(`X, X), (`n, mkNatLit (m - 1))]
      emitCmp gen (0 :: path) m (← argGoal gs `hs)
      solveSide log (← argGoal gs `hts)
      emitCmp gen (1 :: path) m (← argGoal gs `hz)
      solveUnread log (← argGoal gs `hd)
      return ← emitCmp gen (2 :: path) m (← argGoal gs `hf)
    let gs ← applyRule log g ``Cleap.Bridge.PairGenRules.Cmp.caseC
      [(`X, X), (`n, mkNatLit (m - 1))]
    emitCmp gen (0 :: path) m (← argGoal gs `hs)
    solveSide log (← argGoal gs `hts)
    emitCmp gen (1 :: path) m (← argGoal gs `hz)
    let (_, hf) ← (← argGoal gs `hf).intro1
    emitCmp gen (2 :: path) m hf
  | ``Cleap.Source.Tm.recNat | ``Cleap.Source.Tm.rec2 =>
    refuse m!"a recursion at {← gen.pred.at_ path} where completeness is at one fuel (inside a case or as a \
      recursion's scrutinee): V4 has no `CmpF.case`"
  | _ => refuse m!"the source construct `{c}` at {toString path} in `Cmp` position: not in V4's table"

/-- **Completeness with fuel** (`CmpF S R τ e T`). -/
partial def emitCmpF (gen : Gen) (path : Path) (g : MVarId) : MetaM Unit := g.withContext do
  let args ← goalArgs g ``Cleap.Bridge.PairCompleteF.CmpF 6
  let τ ← tenvEntries args[3]!
  let e := args[4]!
  let (c, eargs) ← viewTm e
  let log := gen.log
  match c with
  | ``Cleap.Source.Tm.var | ``Cleap.Source.Tm.nzero | ``Cleap.Source.Tm.free
  | ``Cleap.Source.Tm.failed =>
    let gs ← applyRule log g ``Cleap.Bridge.PairCompleteF.Cmp.toF [(`n, mkNatLit 0)]
    emitCmp gen path 0 (← argGoal gs `h)
  | ``Cleap.Source.Tm.succ =>
    let gs ← applyRule log g ``Cleap.Bridge.PairRecGen.CmpF.succ []
    emitCmpF gen (0 :: path) (← argGoal gs `h)
  | ``Cleap.Source.Tm.choice =>
    let gs ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      let a ← mkLambdaFVars #[n] (← tgt gen.roots false (0 :: path) eargs[2]! τ n)
      let b ← mkLambdaFVars #[n] (← tgt gen.roots false (1 :: path) eargs[3]! τ n)
      pure (a, b)
    let gs ← applyRule log g ``Cleap.Bridge.PairRoute.CmpF.choice
      [(`c, ← rootAt gen path), (`A, gs.1), (`B, gs.2)]
    solveSide log (← argGoal gs `hS); solveFresh gen path (← argGoal gs `hc)
    emitCmpF gen (0 :: path) (← argGoal gs `h₁)
    emitCmpF gen (1 :: path) (← argGoal gs `h₂)
  | ``Cleap.Source.Tm.guard =>
    let gs ← applyRule log g ``Cleap.Bridge.PairRoute.CmpF.atom [(`s, ← rootAt gen path)]
    emitCmpF gen (1 :: path) (← argGoal gs `he)
  | ``Cleap.Source.Tm.let_ =>
    let e₁ := eargs[3]!
    if ← isNZero eargs[4]! then
      let gs ← applyRule log g ``Cleap.Bridge.PairLetF.CmpF.letDrop []
      let _ ← applyRule log (← argGoal gs `hd) ``Cleap.Bridge.PairLetF.Demandless.nzero []
      emitCmpF gen (1 :: path) (← argGoal gs `h₂)
      return
    if ← bindsUnread gen.roots path eargs[4]! then
      let gs ← applyRule log g ``Cleap.Bridge.PairLetF.CmpF.letDrop []
      solveUnneeded log (← argGoal gs `hd)
      return ← emitCmpF gen (1 :: path) (← argGoal gs `h₂)
    let X ← rootsUnder gen e₁ (0 :: path)
    match ← fuelFree gen (0 :: path) e₁ τ with
    | some t₁ =>
      let gs ← applyRule log g ``Cleap.Bridge.PairGenRules.CmpF.letC [(`X, X), (`t₁, t₁)]
      emitCmpF gen (0 :: path) (← argGoal gs `h₁)
      solveSide log (← argGoal gs `hs)
      emitCmpF gen (1 :: path) (← argGoal gs `h₂)
    | none =>
      let (A, B) ← withLocalDeclD `j (mkConst ``Nat) fun j => do
        let A ← mkLambdaFVars #[j] (← tgt gen.roots false (0 :: path) e₁ τ j)
        let B ← withLocalDeclD `x refTy fun x => do
          mkLambdaFVars #[j, x] (← tgt gen.roots false (1 :: path) eargs[4]! (x :: τ) j)
        pure (A, B)
      let gs ← applyRule log g ``Cleap.Bridge.PairLetF.CmpF.letF [(`X, X), (`A, A), (`B, B)]
      emitCmpF gen (0 :: path) (← argGoal gs `h₁)
      solveSide log (← argGoal gs `hs)
      let (_, h₂) ← (← argGoal gs `h₂).intro1
      emitCmpF gen (1 :: path) h₂
      solveSide log (← argGoal gs `hc)
  | ``Cleap.Source.Tm.recNat =>
    let s := eargs[2]!
    let some ts ← fuelFree gen (0 :: path) s τ |
      refuse m!"a recursion at {← gen.pred.at_ path} whose scrutinee's target depends on the fuel"
    let (tz, st) ← withLocalDeclD `j (mkConst ``Nat) fun j => do
      let tz ← mkLambdaFVars #[j] (← tgt gen.roots false (1 :: path) eargs[3]! τ j)
      let st ← withLocalDeclD `p refTy fun p => withLocalDeclD `q refTy fun q => do
        mkLambdaFVars #[j, p, q] (← tgt gen.roots false (2 :: path) eargs[4]! (q :: p :: τ) j)
      pure (tz, st)
    let gs ← applyRule log g ``Cleap.Bridge.PairRec.CmpF.recNat
      [(`X, ← rootsUnder gen s (0 :: path)), (`ts, ts), (`tz, tz), (`st, st)]
    emitCmp gen (0 :: path) 0 (← argGoal gs `hs)
    solveSide log (← argGoal gs `hts)
    emitCmpF gen (1 :: path) (← argGoal gs `hz)
    solveSide log (← argGoal gs `hzm)
    solveSide log (← argGoal gs `hzs)
    let (_, hf) ← (← argGoal gs `hf).introN 2
    emitCmpF gen (2 :: path) hf
    solveSide log (← argGoal gs `hfs)
    solveSide log (← argGoal gs `hfm)
  | ``Cleap.Source.Tm.rec2 =>
    let s := eargs[2]!
    let some ts ← fuelFree gen (0 :: path) s τ |
      refuse m!"a recursion at {← gen.pred.at_ path} whose scrutinee's target depends on the fuel"
    let (tz, to, st) ← recTwoFamilies gen path eargs τ
    let gs ← applyRule log g ``Cleap.Bridge.A8RecTwo.CmpF.rec2
      [(`X, ← rootsUnder gen s (0 :: path)), (`ts, ts), (`tz, tz), (`to, to), (`st, st)]
    emitCmp gen (0 :: path) 0 (← argGoal gs `hs)
    solveSide log (← argGoal gs `hts)
    for (h, hm, hs, i) in [(`hz, `hzm, `hzs, 1), (`ho, `hom, `hos, 2)] do
      emitCmpF gen (i :: path) (← argGoal gs h)
      solveSide log (← argGoal gs hm)
      solveSide log (← argGoal gs hs)
    let (_, hf) ← (← argGoal gs `hf).introN 2
    emitCmpF gen (3 :: path) hf
    solveSide log (← argGoal gs `hfs)
    solveSide log (← argGoal gs `hfm)
  | ``Cleap.Source.Tm.caseNat =>
    if gen.roots.isInner path then
      match ← knownAt path eargs[2]! τ with
      | none =>
        let gs ← applyRule log g ``Cleap.Bridge.A7Rules.CmpF.knownZero []
        solveRfl (← argGoal gs `hx)
        return ← emitCmpF gen (1 :: path) (← argGoal gs `ha)
      | some w =>
        let gs ← applyRule log g ``Cleap.Bridge.A7Rules.CmpF.knownSucc [(`w, w)]
        solveRfl (← argGoal gs `hx)
        return ← emitCmpF gen (2 :: path) (← argGoal gs `hb)
    if ← hasRec e then
      if gen.roots.isThree path then return ← emitThreeF gen path τ eargs g
      if ← ignoresPred eargs[4]! then return ← emitSkipF gen path τ eargs g
      -- A case whose branches or scrutinee recur: the branches are paired over families. The
      -- dispatch (step V7, W1) is on whether the scrutinee's family depends on the fuel.
      let s := eargs[2]!
      let (tz, tf) ← withLocalDeclD `j (mkConst ``Nat) fun j => do
        let tz ← mkLambdaFVars #[j] (← tgt gen.roots false (1 :: path) eargs[3]! τ j)
        let tf ← withLocalDeclD `p refTy fun p => do
          mkLambdaFVars #[j, p] (← tgt gen.roots false (2 :: path) eargs[4]! (p :: τ) j)
        pure (tz, tf)
      let X ← rootsUnder gen s (0 :: path)
      match ← fuelFree gen (0 :: path) s τ with
      | none =>
        -- Step V7.1 (W1, W2): the scrutinee's family depends on the fuel: stage two,
        -- `CaseRec.CmpF.caseRec`, with each premise generated and named on failure (W3).
        let TS ← withLocalDeclD `j (mkConst ``Nat) fun j => do
          mkLambdaFVars #[j] (← tgt gen.roots false (0 :: path) s τ j)
        let gs ← applyRule log g ``Cleap.Bridge.CaseRec.CmpF.caseRec
          [(`X, X), (`TS, TS), (`TZ, tz), (`TF, tf)]
        let premise (h : Name) (what : String) (act : MVarId → MetaM Unit) : MetaM Unit := do
          let pg ← argGoal gs h
          try act pg catch ex =>
            refuse m!"a case at {← gen.pred.at_ path} whose scrutinee recurs:{indentExpr s}\n\
              the premise `{h}` of `CmpF.caseRec` ({what}) can't be discharged: {ex.toMessageData}"
        premise `hs "completeness of the scrutinee's family" (emitCmpF gen (0 :: path))
        premise `hsm "refinement of the scrutinee's family" (solveSide log)
        premise `hts "uniform support of the scrutinee's family" (solveSide log)
        premise `hz "completeness of the zero branch" (emitCmpF gen (1 :: path))
        premise `hzm "refinement of the zero branch" (solveSide log)
        premise `hf "completeness of the successor branch at each predecessor" fun hf => do
          let (_, hf) ← hf.intro1
          emitCmpF gen (2 :: path) hf
        premise `hfm "monotonicity of the successor branch in fuel and predecessor"
          (solveSide log)
        return
      | some ts =>
      -- W1: the scrutinee's family doesn't depend on the fuel: stage one, `CmpF.caseF`, which
      -- asks less of the successor branch.
      let gs ← applyRule log g ``Cleap.Bridge.CaseRec.CmpF.caseF
        [(`X, X), (`ts, ts), (`TZ, tz), (`TF, tf)]
      emitCmp gen (0 :: path) 0 (← argGoal gs `hs)
      solveSide log (← argGoal gs `hts)
      emitCmpF gen (1 :: path) (← argGoal gs `hz)
      solveSide log (← argGoal gs `hzm)
      let (_, hf) ← (← argGoal gs `hf).intro1
      emitCmpF gen (2 :: path) hf
      solveSide log (← argGoal gs `hfm)
      return
    let gs ← applyRule log g ``Cleap.Bridge.PairCompleteF.Cmp.toF [(`n, mkNatLit gen.caseFuel)]
    emitCmp gen path gen.caseFuel (← argGoal gs `h)
  | _ => refuse m!"the source construct `{c}` at {toString path}: not in V4's table"

/-- **A case that ignores its predecessor, with a recursion inside** (step A7, H1). -/
partial def emitSkipF (gen : Gen) (path : Path) (τ : List Expr) (eargs : Array Expr) (g : MVarId) :
    MetaM Unit := g.withContext do
  let log := gen.log
  let fam (f : Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD `j (mkConst ``Nat) fun j => do mkLambdaFVars #[j] (← f j)
  let TS ← fam (tgt gen.roots false (0 :: path) eargs[2]! τ ·)
  let TZ ← fam (tgt gen.roots false (1 :: path) eargs[3]! τ ·)
  let TF ← fam (tgt gen.roots false (2 :: path) eargs[4]! (mkConst ``KicsLean.N.L.cut :: τ) ·)
  let gs ← applyRule log g ``Cleap.Bridge.A7Rules.CmpF.caseSkip
    [(`X, ← rootsUnder gen eargs[2]! (0 :: path)), (`TS, TS), (`TZ, TZ), (`TF, TF)]
  emitCmpF gen (0 :: path) (← argGoal gs `hs)
  emitCmpF gen (1 :: path) (← argGoal gs `hz)
  solveUnread log (← argGoal gs `hd)
  emitCmpF gen (2 :: path) (← argGoal gs `hf)
  for h in [`hsm, `hts, `hzm, `hfm] do solveSide log (← argGoal gs h)

/-- **A match of three alternatives with a recursion inside** (step A7, H3): `CmpF.caseThree`, over
the families of the scrutinee, the zero branch and the two known predecessors. -/
partial def emitThreeF (gen : Gen) (path : Path) (τ : List Expr) (eargs : Array Expr) (g : MVarId) :
    MetaM Unit := g.withContext do
  let log := gen.log
  let fam (f : Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD `j (mkConst ``Nat) fun j => do mkLambdaFVars #[j] (← f j)
  let TS ← fam (tgt gen.roots false (0 :: path) eargs[2]! τ ·)
  let TZ ← fam (tgt gen.roots false (1 :: path) eargs[3]! τ ·)
  let TA ← fam (tgt gen.roots false (2 :: path) eargs[4]! (mkConst ``KicsLean.N.L.zero :: τ) ·)
  let TB ← fam fun j => withLocalDeclD `w refTy fun w => do
    mkLambdaFVars #[w] (← tgt gen.roots false (2 :: path) eargs[4]! (mkApp (mkConst ``KicsLean.N.L.succ) w :: τ) j)
  let gs ← applyRule log g ``Cleap.Bridge.A7Rules.CmpF.caseThree
    [(`X, ← rootsUnder gen eargs[2]! (0 :: path)), (`TS, TS), (`TZ, TZ), (`TA, TA), (`TB, TB)]
  emitCmpF gen (0 :: path) (← argGoal gs `hs)
  emitCmpF gen (1 :: path) (← argGoal gs `hz)
  solveNeeds log (← argGoal gs `hd)
  emitCmpF gen (2 :: path) (← argGoal gs `ha)
  emitCmpF gen (2 :: path) (← (← argGoal gs `hb).intro1).2
  for h in [`hsm, `hts, `hzm, `ham, `hbm] do solveSide log (← argGoal gs h)

end

/-! ## The soundness emitter -/

/-- **Soundness at a fuel** (`Snd σ ρ e t`, the environment's bound terms `τ`, fuel `n`). No side
goals beyond `rfl` and an atom's operands. -/
partial def emitSnd (gen : Gen) (hσ : Expr) (path : Path) (τ : List Expr) (n : Expr)
    (g : MVarId) : MetaM Unit := g.withContext do
  let args ← goalArgs g ``Cleap.Bridge.PairSound.Snd 5
  let (c, eargs) ← viewTm args[3]!
  let log := gen.log
  match c with
  | ``Cleap.Source.Tm.var =>
    let gs ← applyRule log g ``Cleap.Bridge.PairSound.Snd.var []
    solveRfl (← argGoal gs `h)
  | ``Cleap.Source.Tm.nzero => let _ ← applyRule log g ``Cleap.Bridge.PairSound.Snd.nzero []
  | ``Cleap.Source.Tm.failed => let _ ← applyRule log g ``Cleap.Bridge.PairSound.Snd.failed []
  | ``Cleap.Source.Tm.free => let _ ← applyRule log g ``Cleap.Bridge.PairSound.Snd.free []
  | ``Cleap.Source.Tm.succ =>
    let gs ← applyRule log g ``Cleap.Bridge.PairSound.Snd.succ []
    emitSnd gen hσ (0 :: path) τ n (← argGoal gs `h)
  | ``Cleap.Source.Tm.choice =>
    let gs ← applyRule log g ``Cleap.Bridge.PairSound.Snd.choice []
    emitSnd gen hσ (0 :: path) τ n (← argGoal gs `h₁)
    emitSnd gen hσ (1 :: path) τ n (← argGoal gs `h₂)
  | ``Cleap.Source.Tm.guard =>
    let gs ← applyRule log g ``Cleap.Bridge.PairSound.Snd.atom []
    solveSide log (← argGoal gs `h)
    emitSnd gen hσ (1 :: path) τ n (← argGoal gs `he)
  | ``Cleap.Source.Tm.let_ =>
    if ← isNZero eargs[4]! then
      let gs ← applyRule log g ``Cleap.Bridge.PairLetF.Snd.letDrop []
      emitSnd gen hσ (1 :: path) (mkConst ``KicsLean.N.L.cut :: τ) n (← argGoal gs `h₂)
      return
    if ← bindsUnread gen.roots path eargs[4]! then
      let gs ← applyRule log g ``Cleap.Bridge.A8Unused.Snd.letUnread []
      return ← emitSnd gen hσ (1 :: path) (mkConst ``KicsLean.N.L.cut :: τ) n (← argGoal gs `h₂)
    let t₁ ← tgt gen.roots false (0 :: path) eargs[3]! τ n
    let gs ← applyRule log g ``Cleap.Bridge.PairSound.Snd.let_ [(`t₁, t₁)]
    emitSnd gen hσ (0 :: path) τ n (← argGoal gs `h₁)
    emitSnd gen hσ (1 :: path) (t₁ :: τ) n (← argGoal gs `h₂)
  | ``Cleap.Source.Tm.recNat =>
    let ts ← tgt gen.roots false (0 :: path) eargs[2]! τ n
    let (tz, st) ← withLocalDeclD `j (mkConst ``Nat) fun j => do
      let tz ← mkLambdaFVars #[j] (← tgt gen.roots false (1 :: path) eargs[3]! τ j)
      let st ← withLocalDeclD `p refTy fun p => withLocalDeclD `q refTy fun q => do
        mkLambdaFVars #[j, p, q] (← tgt gen.roots false (2 :: path) eargs[4]! (q :: p :: τ) j)
      pure (tz, st)
    let gs ← applyRule log g ``Cleap.Bridge.PairRec.Snd.recNat
      [(`hσ, hσ), (`n, n), (`ts, ts), (`tz, tz), (`st, st)]
    emitSnd gen hσ (0 :: path) τ n (← argGoal gs `hs)
    let (js, hz) ← (← argGoal gs `hz).intro1
    hz.withContext do emitSnd gen hσ (1 :: path) τ (mkFVar js) hz
    let (vs, hf) ← (← argGoal gs `hf).introN 3
    hf.withContext do
      emitSnd gen hσ (2 :: path) (mkFVar vs[2]! :: mkFVar vs[1]! :: τ) (mkFVar vs[0]!) hf
  | ``Cleap.Source.Tm.rec2 =>
    let ts ← tgt gen.roots false (0 :: path) eargs[2]! τ n
    let (tz, to, st) ← recTwoFamilies gen path eargs τ
    let gs ← applyRule log g ``Cleap.Bridge.A8RecTwo.Snd.rec2
      [(`hσ, hσ), (`n, n), (`ts, ts), (`tz, tz), (`to, to), (`st, st)]
    emitSnd gen hσ (0 :: path) τ n (← argGoal gs `hs)
    for (h, i) in [(`hz, 1), (`ho, 2)] do
      let (js, hg) ← (← argGoal gs h).intro1
      hg.withContext do emitSnd gen hσ (i :: path) τ (mkFVar js) hg
    let (vs, hf) ← (← argGoal gs `hf).introN 3
    hf.withContext do
      emitSnd gen hσ (3 :: path) (mkFVar vs[2]! :: mkFVar vs[1]! :: τ) (mkFVar vs[0]!) hf
  | ``Cleap.Source.Tm.caseNat =>
    if gen.roots.isInner path then
      match ← knownAt path eargs[2]! τ with
      | none =>
        let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Snd.knownZero []
        solveRfl (← argGoal gs `hx)
        return ← emitSnd gen hσ (1 :: path) τ n (← argGoal gs `ha)
      | some w =>
        let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Snd.knownSucc [(`w, w)]
        solveRfl (← argGoal gs `hx)
        return ← emitSnd gen hσ (2 :: path) (w :: τ) n (← argGoal gs `hb)
    if gen.roots.isThree path then
      let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Snd.caseThree [(`hσ, hσ)]
      emitSnd gen hσ (0 :: path) τ n (← argGoal gs `hs)
      emitSnd gen hσ (1 :: path) τ n (← argGoal gs `hz)
      emitSnd gen hσ (2 :: path) (mkConst ``KicsLean.N.L.zero :: τ) n (← argGoal gs `ha)
      let (w, hb) ← (← argGoal gs `hb).intro1
      return ← hb.withContext do
        emitSnd gen hσ (2 :: path) (mkApp (mkConst ``KicsLean.N.L.succ) (mkFVar w) :: τ) n hb
    if ← ignoresPred eargs[4]! then
      let gs ← applyRule log g ``Cleap.Bridge.A7Rules.Snd.caseSkip [(`hσ, hσ)]
      emitSnd gen hσ (0 :: path) τ n (← argGoal gs `hs)
      emitSnd gen hσ (1 :: path) τ n (← argGoal gs `hz)
      return ← emitSnd gen hσ (2 :: path) (mkConst ``KicsLean.N.L.cut :: τ) n (← argGoal gs `hf)
    let gs ← applyRule log g ``Cleap.Bridge.PairSound.Snd.case [(`hσ, hσ)]
    emitSnd gen hσ (0 :: path) τ n (← argGoal gs `hs)
    emitSnd gen hσ (1 :: path) τ n (← argGoal gs `hz)
    let (p, hf) ← (← argGoal gs `hf).intro1
    hf.withContext do emitSnd gen hσ (2 :: path) (mkFVar p :: τ) n hf
  | _ => refuse m!"the source construct `{c}` at {toString path}: not in V4's table"

/-! ## The command -/

/-- Which halves a request emits (J1). -/
inductive Half where
  | both | snd | cmpF
  deriving BEq, Inhabited

/-- **Step G10.4 (Y7), a reader of a source term's type**: `Tm Γ a` gives `some a`; anything else
`none` (no `appArg!` on a type that is not an application). -/
def tmResultTy? (ty : Expr) : Option Expr :=
  if ty.isAppOfArity ``Cleap.Source.Tm 2 then ty.getAppArgs[1]? else none

/-- The number check and the shared target (J2): emitted by the first request, rechecked against
the present declaration by a later one. A failure here blocks both halves (J8). -/
def prepare (q : Name) (src : Expr) : MetaM Target := do
  let ty ← whnf (← inferType src)
  -- Step G10.4 (Y7): the result type read as data (`tmResultTy?`), then compared.
  let isNat ← match tmResultTy? ty with
    | some a => pure ((← whnf a).isConstOf ``Cleap.Source.Ty.nat)
    | none => pure false
  unless isNat do
    refuse m!"the query's result is not a number (its source term has type{indentExpr ty}\n): a \
      Boolean result or a pair is outside V4's fragment"
  emitTarget q src

/-- **The assembler's step from the predicted term to the source term** (step A6, Z2): a proof of
soundness about the refined term, as one about the original; the proof itself when the term was
not refined. Only this and `carryCmpF` cross the refinement. -/
def Predicted.carrySnd (pr : Predicted) (h : Expr) : MetaM Expr := do
  unless pr.refined do return h
  mkAppOptM ``Cleap.Bridge.A6Refine.Snd.of_refineAll
    #[none, none, none, some pr.orig, none, some h]

/-- `carrySnd` for completeness. -/
def Predicted.carryCmpF (pr : Predicted) (h : Expr) : MetaM Expr := do
  unless pr.refined do return h
  mkAppOptM ``Cleap.Bridge.A6Refine.CmpF.of_refineAll
    #[none, none, none, none, some pr.orig, none, some h]

/-- **Completeness**, `q.cmpF : CmpF q.ctx [] .nil (source% q) fun n => (q.L n root).toRef`. -/
def emitCmpFHalf (q : Name) (target : Target) : MetaM (Name × Array Name) := do
  let nilCtx := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Source.Ty)
  let tnil := mkConst ``Cleap.Bridge.PairComplete.TEnv.nil
  let rnil := mkApp (mkConst ``List.nil [0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
  let S := mkConst (q ++ `ctx)
  let logC : RuleLog ← IO.mkRef #[]
  let gen : Gen := { pred := target.pred, roots := target.roots, log := logC }
  let cmpTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let run ← mkAppM ``Cleap.Std.N.L.toRef #[← runAt (q ++ `L) n]
    mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
      #[some nilCtx, some S, some rnil, some tnil, some target.pred.orig, some (← mkLambdaFVars #[n] run)]
  let core ← mkFreshExprMVar (some (← mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
      #[some nilCtx, some S, some rnil, some tnil, some target.pred.term, some (mkConst target.T)]))
  emitCmpF gen [] core.mvarId!
  let cmpVal ← mkAppOptM ``Cleap.Bridge.PairGenRules.CmpF.of_eq
    #[none, none, none, none, none, none, none, some (mkConst target.toRefEq), some (← target.pred.carryCmpF core)]
  let cmpName := q ++ `cmpF
  addGenTheorem cmpName cmpTy cmpVal
  return (cmpName, ← logC.get)

/-- **Soundness**, `q.snd : ∀ n σ, Coherent σ → Snd σ .nil (source% q) (q.L n root).toRef`. -/
def emitSndHalf (q : Name) (target : Target) : MetaM (Name × Array Name) := do
  let nilCtx := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Source.Ty)
  let logS : RuleLog ← IO.mkRef #[]
  let genS : Gen := { pred := target.pred, roots := target.roots, log := logS }
  let (sndTy, sndVal) ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ => do
    withLocalDeclD `hσ (← mkAppM ``KicsLean.Coherent #[σ]) fun hσ => do
      let run ← mkAppM ``Cleap.Std.N.L.toRef #[← runAt (q ++ `L) n]
      let envNil ← mkAppOptM ``Cleap.Source.Env.nil #[]
      let goalTy ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some nilCtx, some σ, some envNil, some target.pred.term, some (mkApp (mkConst target.T) n)]
      let core ← mkFreshExprMVar (some goalTy)
      emitSnd genS hσ [] [] n core.mvarId!
      let stmt ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some nilCtx, some σ, some envNil, some target.pred.orig, some run]
      let val ← mkAppOptM ``Cleap.Bridge.PairGenRules.Snd.of_eq
        #[none, none, none, none, none, none, some (mkApp (mkConst target.toRefEq) n),
          some (← target.pred.carrySnd core)]
      return (← mkForallFVars #[n, σ, hσ] stmt, ← mkLambdaFVars #[n, σ, hσ] val)
  let sndName := q ++ `snd
  addGenTheorem sndName sndTy sndVal
  return (sndName, ← logS.get)

/-- `#logic_pairing q`: both halves (all or nothing). `#logic_pairing_snd q`, `#logic_pairing_cmpF
q`: one half (J1). Each is atomic, and `from src` only checks. `#logic_pairing? q`: the
diagnostic, which emits nothing and reports which halves are available. -/
syntax (name := logicPairing) "#logic_pairing " ident (" from " ident)? : command
@[inherit_doc logicPairing]
syntax (name := logicPairingSnd) "#logic_pairing_snd " ident (" from " ident)? : command
@[inherit_doc logicPairing]
syntax (name := logicPairingCmpF) "#logic_pairing_cmpF " ident (" from " ident)? : command
@[inherit_doc logicPairing]
syntax (name := logicPairingQ) "#logic_pairing? " ident : command

/-- The query named by `id` (through its lift `id.L`). -/
def queryOf (id : Syntax) : MetaM Name := do
  let L ← Elab.realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  return L.getPrefix

/-- The rules of a log, with their counts, in order of first use. -/
def histogram (rules : Array Name) : MessageData := Id.run do
  let mut seen : Array (Name × Nat) := #[]
  for r in rules do
    match seen.findIdx? (·.1 == r) with
    | some i => seen := seen.modify i fun (n, k) => (n, k + 1)
    | none => seen := seen.push (r, 1)
  return MessageData.joinSep (seen.toList.map fun (n, k) => m!"{n} ×{k}") ", "

/-- The `.ctxR` tables a query's typing context reads, transitively. -/
partial def ctxTables (c : Name) (acc : Array Name) : MetaM (Array Name) := do
  if acc.contains c then return acc
  let used ← bodyUses c
  let mut acc := acc.push c
  for d in used do
    if d.getString! == "ctxR" then acc ← ctxTables d acc
  return acc

/-- **`q.natOnly : NatOnly q.ctx`**, which coverage needs beside the pairing: by unfolding the
context's tables (`.ctxR`, transitively) and splitting. A context with a root of another type is
refused by name (H6). -/
def emitNatOnly (q : Name) : Elab.TermElabM Unit := do
  let tables ← ctxTables (q ++ `ctxR) #[]
  let ids : Array Ident := (#[q ++ `ctx] ++ tables).map mkCIdent
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  let ty ← mkAppM ``Cleap.Bridge.PairComplete.NatOnly #[mkConst (q ++ `ctx)]
  let stx ← `(by
      intro p s h
      simp only [$lemmas,*] at h
      repeat' (first | (cases h; done) | (cases h; rfl) | split at h))
  let pf ← try
      Elab.Term.withoutErrToSorry do
        let e ← Elab.Term.elabTermEnsuringType stx ty
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
    catch _ =>
      refuse m!"the typing context `{q ++ `ctx}` is not number-only (or unfolding its tables \
        does not show it): outside V4's fragment"
  if pf.hasMVar || pf.hasSyntheticSorry then
    refuse m!"the typing context `{q ++ `ctx}` is not number-only: outside V4's fragment"
  addGenTheorem (q ++ `natOnly) ty pf

/-- The names a request emits; each must be new, except the shared target (J2). -/
def emittedNames (q : Name) : Half → List Name
  | .both => [q ++ `cmpF, q ++ `snd]
  | .snd => [q ++ `snd]
  | .cmpF => [q ++ `cmpF]

/-- Runs `act` and restores the environment and the messages afterwards, whatever happens. -/
def withRestore {α : Type} (act : Elab.Command.CommandElabM α) : Elab.Command.CommandElabM α :=
  Cleap.Meta.Atomic.dryRun act

/-- One request (J1): the shared target, then the requested halves. -/
def runRequest (half : Half) (q : Name) (srcQ : Name) : Elab.TermElabM MessageData := do
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith srcQ
  let target ← prepare q src
  let mut msg : MessageData := m!""
  if half != .snd then
    let (c, rs) ← emitCmpFHalf q target
    msg := msg ++ m!"{c}: {rs.size} rule applications: {histogram rs}\n"
  if half != .cmpF then
    let (c, rs) ← emitSndHalf q target
    msg := msg ++ m!"{c}: {rs.size} rule applications: {histogram rs}\n"
  return msg ++ m!"reference forms: {target.callees}"

/-- `#logic_pairing`, `#logic_pairing_snd`, `#logic_pairing_cmpF`. -/
def elabRequest (half : Half) : Elab.Command.CommandElab := fun stx => do
  let checkOnly := stx[2].getNumArgs == 2
  let q ← Elab.Command.liftTermElabM (queryOf stx[1])
  for n in emittedNames q half do
    if (← getEnv).contains n then
      throwError m!"#logic_pairing: `{n}` already exists; the generator does not overwrite or reuse it"
  let srcQ ← if checkOnly then Elab.Command.liftTermElabM (queryOf stx[2][1]) else pure q
  if checkOnly then
    -- `from` only checks: nothing it emits survives (J2).
    withRestore (discard <| Elab.Command.liftTermElabM (runRequest half q srcQ))
    logInfo m!"#logic_pairing (check only, nothing emitted): `{q ++ `L}` pairs with the source \
      term of `{srcQ}`"
  else
    -- Atomic (H5; doc/TASK-E8.md H1): a refusal restores the environment and the messages.
    Cleap.Meta.Atomic.atomically do
      let msg ← Elab.Command.liftTermElabM (runRequest half q srcQ)
      logInfo msg

@[command_elab logicPairing] def elabLogicPairing : Elab.Command.CommandElab := elabRequest .both
@[command_elab logicPairingSnd] def elabLogicPairingSnd : Elab.Command.CommandElab := elabRequest .snd
@[command_elab logicPairingCmpF] def elabLogicPairingCmpF : Elab.Command.CommandElab :=
  elabRequest .cmpF

/-- The first error of a run, as a message, or `none` if it succeeds. -/
def tryRun (act : Elab.Command.CommandElabM Unit) : Elab.Command.CommandElabM (Option MessageData) :=
  withRestore do
    try act; return none catch e => return some e.toMessageData

/-- Whether a source term contains strict equality (a unification) anywhere, kept or dropped. -/
def hasUnify (src : Expr) : Bool :=
  (src.find? fun e => e.isConstOf ``Cleap.Source.Tm.eq).isSome

/-- **The diagnostic** (J1, J8): emits nothing. A refusal of the shared translation is reported
once, as blocking both halves; otherwise each half's availability, with its first refusal. -/
@[command_elab logicPairingQ] def elabLogicPairingQ : Elab.Command.CommandElab := fun stx => do
  let q ← Elab.Command.liftTermElabM (queryOf stx[1])
  let tgtErr ← tryRun <| Elab.Command.liftTermElabM do
    let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
    discard <| prepare q src
  if let some e := tgtErr then
    logInfo m!"#logic_pairing? {q}: the shared translation is refused, which blocks both halves:\n{e}"
    return
  -- A half already emitted is reported as such, not requested again.
  let probe (h : Half) (n : Name) : Elab.Command.CommandElabM (Option (Option MessageData)) := do
    if (← getEnv).contains (q ++ n) then return none
    return some (← tryRun <| Elab.Command.liftTermElabM (discard <| runRequest h q q))
  let sndErr ← probe .snd `snd
  let cmpErr ← probe .cmpF `cmpF
  let line (h : String) : Option (Option MessageData) → MessageData
    | none => m!"\n  {h}: emitted"
    | some none => m!"\n  {h}: available"
    | some (some e) => m!"\n  {h}: refused: {e}"
  let src ← Elab.Command.liftTermElabM do pure (← Cleap.Bridge.Extract.ofDeclWith q).1
  let note := if hasUnify src then
      m!"\n  note: the source contains a unification that the pairing does not translate (an \
        ignored argument under the zero-body rule): an available half shows nothing about \
        support for unification"
    else m!""
  logInfo (m!"#logic_pairing? {q}:" ++ line "soundness (snd)" sndErr ++
    line "completeness (cmpF)" cmpErr ++ note)

/-! ## V5.4, B6: the claims, derived and registered (J3, J4, J6; Y1–Y5, Y8, Y9 of doc/TASK-B6.md)

`#logic_derive_claims q` builds each claim the present evidence supports as one application of its
bridge theorem to generated arguments, emits it under the query's namespace, and registers it
(origin: this command). Certification needs `q.good` and `q.typed`; source soundness also `q.snd`;
coverage `q.cmpF`, the five discovery families, and the schedule's registered evidence
(`@[logic_schedule_fact]`: resource growth and leaf progress, or resource growth alone with
`q.noAtom`), and it emits the `NatOnly` premise it consumes (J3). `q.correct` is the three together,
by the constructor `Cleap.Bridge.Correct.of_claims` applied to the proofs just checked (Y3), not by
the assembler, which reads registrations. A claim whose evidence is missing is absent, with the
reason named.

**Claims that grow** (Y4). A second request adds what is newly available. A declaration that
exists is reused only if this command generated it, it states exactly the claim, and it is the
active registration of its slot; a name held by anything else is a collision, refused before
anything is added. A failed request rolls back its own additions and nothing else (Y5: a failed
registration is the registration's own error, not a change of the log's error flag).

`#logic_derive_claims q at sch` derives coverage and correctness at the schedule `sch`, named
`q.covered_at.sch` and `q.correct_at.sch` after the full name of `sch` (B7.1); certification and
soundness, which hold at every schedule, are shared. -/

/-- The command that derives claims, recorded as the origin of what it creates and registers. -/
def deriveCmd : Name := .mkSimple "#logic_derive_claims"

/-- The names of the claims a request at `sched` emits, with their slots (Y4). -/
structure ClaimNames where
  certified : Name
  sound : Name
  natOnly : Name
  covered : Name
  correct : Name

/-- **Names at a schedule** (B7.1, Y1 of doc/TASK-B7.md). At the query's stated schedule the short
names `q.covered`, `q.correct`; at any other schedule `sch`, always the schedule's full hierarchical
name: `q.covered_at.<sch>`, `q.correct_at.<sch>` (for `sch = A.B.fast`, `q.covered_at.A.B.fast`).
The convention never depends on which other schedules are in scope, so a name doesn't change with
unrelated imports, and two schedules of one short name in two namespaces get two names. -/
def claimNamesAt (q sched stated : Name) : ClaimNames :=
  let at_ (c : String) : Name :=
    if sched == stated then q ++ .mkSimple c else (q ++ .mkSimple (c ++ "_at")) ++ sched
  { certified := q ++ `certified, sound := q ++ `sound, natOnly := q ++ `natOnly,
    covered := at_ "covered", correct := at_ "correct" }

/-- The claims `#logic_derive_claims` emits at the stated schedule. -/
def claimNames (q : Name) : List Name :=
  [`certified, `sound, `natOnly, `covered, `correct].map (q ++ ·)

/-- Elaborates `stmt` and `val` (syntax over the query's names), checks the value against the
statement and adds it as a generated theorem, recording this command as its origin (Y8). -/
def addClaim (name : Name) (stmt val : Term) : Elab.TermElabM Unit := do
  let ty ← Elab.Term.withoutErrToSorry do
    let t ← Elab.Term.elabType stmt
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let v ← Elab.Term.withoutErrToSorry do
    let v ← Elab.Term.elabTermEnsuringType val ty
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  if ty.hasMVar || v.hasMVar || ty.hasSyntheticSorry || v.hasSyntheticSorry then
    refuse m!"internal: the claim `{name}` is not fully determined"
  addGenTheorem name ty v
  Cleap.Meta.recordDeclOrigin name deriveCmd

/-- **A name already held** (Y4): reused only if this command generated it, it states exactly
`stmt`, and, when it is registered, it is the active registration of its slot `key?`. Anything else
is refused, naming what holds the name. -/
def checkReuse (q name : Name) (stmt : Term) (key? : Option Name) : Elab.TermElabM Unit := do
  let env ← getEnv
  unless Cleap.Meta.findIn Cleap.Meta.declOriginExt env name == some deriveCmd do
    throwError m!"#logic_derive_claims: `{name}` already exists and was not generated by `#logic_derive_claims` ({Cleap.Meta.declOriginText env name}): a collision; the request adds nothing (Y4 of doc/TASK-B6.md)"
  let ty ← Elab.Term.withoutErrToSorry do
    let t ← Elab.Term.elabType stmt
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let old := (← getConstInfo name).type
  unless ← withReducible (isDefEq old ty) do
    throwError m!"#logic_derive_claims: `{name}` was derived for another statement{indentExpr old}\nthan the one the evidence now gives{indentExpr ty}{← Cleap.Meta.statementDiffLines old ty}\nso it is not reused (Y4 of doc/TASK-B6.md)"
  if let some key := key? then
    -- Two independent imports may each fill the slot; `slotFind` then picks one by import order,
    -- so a match alone is not the active registration. Refuse while any slot of `q` is in conflict,
    -- as inspection and assembly do (Codex on PR 167).
    try Cleap.Meta.checkSlots q
    catch e => throwError m!"#logic_derive_claims: `{name}` is not reused while a slot of `{q}` is in conflict: {e.toMessageData}"
    match Cleap.Meta.slotFind env key with
    | some t =>
      unless t == name do
        throwError m!"#logic_derive_claims: `{name}` is no longer the active registration of its slot `{Cleap.Meta.slotLabel q key}`: `{t}` replaced it, so it is not reused (Y4 of doc/TASK-B6.md)"
    | none =>
      throwError m!"#logic_derive_claims: `{name}` was derived but is not registered in its slot `{Cleap.Meta.slotLabel q key}`, so it is not reused (Y4 of doc/TASK-B6.md)"

/-- One claim (Y4): reused when it exists (after `checkReuse`), else added when `ok`; then
registered by this command when it has a slot and was added. Returns whether the claim is there,
and the line the report shows. -/
def claimStep (q name : Name) (cap? : Option (Cleap.Meta.Capability × Name)) (ok : Bool)
    (stmt val : Term) : Elab.TermElabM (Bool × Option MessageData) := do
  if (← getEnv).contains name then
    checkReuse q name stmt (cap?.map (·.2))
    return (true, some m!"{name}: reused (generated by this command earlier, same statement, still registered)")
  unless ok do return (false, none)
  addClaim name stmt val
  if let some (cap, _) := cap? then
    -- Y5: the registration's own result; a failure throws, and the request rolls back.
    Cleap.Meta.registerCapability name q cap none (origin := some deriveCmd)
    return (true, some m!"{name}: added, registered as `{cap.name}`")
  return (true, some m!"{name}: added")

/-! ### B7.2: a generated proof that the program posts no atom (Y2, H4 of doc/TASK-B7.md)

`q.noAtom : ∀ n, BranchTerm.NoAtom (q.R.run n root)` is attempted when the reader classifies the
query as binding (`Cleap.Meta.readingExt`) and a coverage at the requested schedule would need it
(the schedule has resource growth and no leaf progress). The classification only triggers the
attempt: the proof is built over the pairing's target `q.T` (rewritten by `q.toRef_eq`) by the rules
of `Cleap.Bridge.NoAtomRules`, one per reference construct, and checked by the kernel. A construct
outside the table (a guard over an atom, or anything else) is a refusal naming it. -/

/-- **No atom**, structurally: `NoAtom t` for a reference term `t`. -/
partial def solveNoAtom (log : RuleLog) (g : MVarId) : MetaM Unit := do
  let (_, g) ← g.intros
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``KicsLean.N.L.NoAtom 1 do
    refuse m!"internal: not a goal without atoms{indentExpr ty}"
  let t := ty.appArg!.headBeta
  -- A hypothesis (a bound variable of a recursion or a case).
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dty ← instantiateMVars d.type
    if dty.isAppOfArity ``KicsLean.N.L.NoAtom 1 then
      if ← isDefEq dty.appArg! t then g.assign d.toExpr; return
  let t' ← whnfR t
  let rule ← match t'.getAppFn.constName? with
    | some ``KicsLean.N.L.zero => pure ``KicsLean.N.L.NoAtom.zero
    | some ``KicsLean.N.L.succ => pure ``KicsLean.N.L.NoAtom.succ
    | some ``KicsLean.N.L.fail => pure ``KicsLean.N.L.NoAtom.fail
    | some ``KicsLean.N.L.cut => pure ``KicsLean.N.L.NoAtom.cut
    | some ``KicsLean.N.L.hole => pure ``KicsLean.N.L.NoAtom.hole
    | some ``Cleap.choice2 => pure ``Cleap.Bridge.NoAtomRules.choice2
    | some ``Cleap.Bridge.PairRec.recL => pure ``Cleap.Bridge.NoAtomRules.recL
    | some ``Cleap.Bridge.A8RecTwo.rec2L => pure ``Cleap.Bridge.A8RecTwo.rec2L_noAtom
    | some ``Cleap.Bridge.PVal.caseL => pure ``Cleap.Bridge.NoAtomRules.caseL
    | some ``Cleap.Bridge.A7Case.caseV => pure ``Cleap.Bridge.A7Rules.caseV_noAtom
    | some ``KicsLean.ensure.L =>
      if (← whnfR t'.getAppArgs[t'.getAppNumArgs - 2]!).isAppOf ``KicsLean.linAtom then
        refuse m!"the program posts an atom (a guard over an atom):{indentExpr t'}"
      else refuse m!"a guard outside the table of `Cleap.Bridge.NoAtomRules`:{indentExpr t'}"
    | _ => refuse m!"a construct outside the table of `Cleap.Bridge.NoAtomRules`:{indentExpr t'}"
  let g' ← g.replaceTargetDefEq (mkApp (mkConst ``KicsLean.N.L.NoAtom) t')
  for (_, sg) in ← applyRule log g' rule [] do solveNoAtom log sg

/-- **`q.noAtom`**, generated (Y2): the statement `covered_of_pairing_noAtom` takes, proved over
`q.T` through `q.toRef_eq`. Throws, naming the construct, when the structural proof fails. -/
def emitNoAtom (q : Name) : Elab.TermElabM Unit := do
  let ty ← Elab.Term.elabType (← `(∀ n, KicsLean.BranchTerm.NoAtom
    ($(mkCIdent (q ++ `R)).run n KicsLean.Supply.root)))
  let ty ← instantiateMVars ty
  let log : RuleLog ← IO.mkRef #[]
  let val ← forallTelescope ty fun xs body => do
    let n := xs[0]!
    let tT ← mkAppM (q ++ `T) #[n]
    let tT' := (← unfoldDefinition? tT).getD tT
    let g ← mkFreshExprMVar (mkApp (mkConst ``KicsLean.N.L.NoAtom) tT'.headBeta)
    solveNoAtom log g.mvarId!
    -- `NoAtom (q.T n)` to `NoAtom ((q.L n root).toRef)`, which is the goal by unfolding.
    let eq ← mkAppM (q ++ `toRef_eq) #[n]
    let pf ← mkEqNDRec (← withLocalDeclD `x (mkConst ``KicsLean.N.L) fun x => do
        mkLambdaFVars #[x] (mkApp (mkConst ``KicsLean.N.L.NoAtom) x))
      (← instantiateMVars g) (← mkEqSymm eq)
    unless ← isDefEq (← inferType pf) body do
      refuse m!"internal: the proof without atoms does not have the statement{indentExpr body}"
    mkLambdaFVars xs pf
  addGenTheorem (q ++ `noAtom) ty val
  Cleap.Meta.recordDeclOrigin (q ++ `noAtom) deriveCmd

/-- **The registered joint source theorem of `q`** (B8.1; C1, C2 of doc/TASK-B8.md), if any. The
registration is a lookup: the statement it must have is rebuilt from the query and compared with
the registered theorem's by definitional equality; a mismatch is a refusal naming the parts that
differ (`Cleap.Meta.sourceDiffLine`). A binding `source` (`SourceLevel`) is not this route, unless
its joint statement `q.sourceA` is there, generated by `#logic_pair_source` (step G11.1: a query without
a guard whose bindings only the joint readers read) or by this command (`sourceRoute`, step G13.1); that
statement is checked in the same way. -/
def jointSource? (q : Name) : Elab.TermElabM (Option Name) := do
  let key := Cleap.Meta.Capability.source.key q
  let some thm := Cleap.Meta.slotFind (← getEnv) key | return none
  try Cleap.Meta.checkSlots q
  catch e => throwError m!"#logic_derive_claims: the slots of `{q}` are not read while one is in conflict: {e.toMessageData}"
  let ty := (← getConstInfo thm).type
  -- Through reducible wrappers (a proposition `abbrev`), as registration's `isDefEq` sees it.
  let tyR ← whnfR ty
  unless tyR.consumeMData.isAppOf `Cleap.Bridge.SourceLevelA do
    let thmA := q ++ `sourceA
    unless tyR.consumeMData.isAppOfArity `Cleap.Bridge.SourceLevel 8 && (← getEnv).contains thmA &&
        (Cleap.Meta.findIn Cleap.Meta.declOriginExt (← getEnv) thmA).any
          (fun o => o == .mkSimple "#logic_pair_source" || o == deriveCmd) do return none
    let args := tyR.consumeMData.getAppArgs
    let want ← mkAppOptM `Cleap.Bridge.SourceLevelA
      #[none, none, none, none, args[4]!, args[5]!, args[6]!, args[7]!]
    let tyA := (← getConstInfo thmA).type
    unless ← isDefEq tyA want do
      throwError m!"#logic_derive_claims: `{thmA}` is not the joint statement of the registered source theorem `{thm}` of `{q}`: expected{indentExpr want}\nIt states{indentExpr tyA}\nNothing is added."
    return some thmA
  let some P ← Cleap.Meta.programOf q
    | throwError m!"#logic_derive_claims: `{q}` has parameters, so its registered source theorem `{thm}` can't be checked against a program"
  let (want, _) ← Cleap.Meta.statementOf .source q P
  unless ← isDefEq ty want do
    throwError m!"#logic_derive_claims: the registered joint source theorem `{thm}` of `{q}` does not have the statement the query fixes{indentExpr want}\nIt states{indentExpr ty}{← Cleap.Meta.sourceDiffLine tyR want}\nNothing is added (C2 of doc/TASK-B8.md)."
  return some thm

/-! ### The joint statement derived from a binding source theorem (step G13.1)

doc/TASK-G13.md Y1 to Y3, H1. The closed rule (`#logic_pair_source` on a pair without a guard) and a
user's hand proof register a `SourceLevel` theorem. The claims' route needs `SourceLevelA`. For a program
that is one term at every fuel and posts no atom the second follows from the first
(`Cleap.Bridge.SourceLevel.joint_of_noGuard`). It is derived evidence under the original registration: the
`source` slot is read and not written (Y2). -/

/-- **A program term posts no atom**, by the constructors of its type's `NoAtom` alone: the goal is
`BranchTerm.NoAtom t`, and `t` is evaluated one constructor at a time. Throws, naming the construct, where
no constructor applies: a guard over an atom has none, for every type. -/
partial def solveNoAtomCtors (g : MVarId) : MetaM Unit := do
  let (_, g) ← g.intros
  g.withContext do
    let ty ← whnf (← g.getType)
    let some (.inductInfo iv) := ty.getAppFn.constName?.bind (← getEnv).find?
      | throwError m!"it is not evident that it posts no atom:{indentExpr ty}"
    let t ← whnf ty.appArg!
    let g ← g.replaceTargetDefEq (mkApp ty.appFn! t)
    for c in iv.ctors do
      let s ← saveState
      let gs? ← try some <$> g.apply (← mkConstWithFreshMVarLevels c) catch _ => pure none
      match gs? with
      | some gs => gs.forM solveNoAtomCtors; return
      | none => s.restore
    let postsAtom ← t.getAppArgs.anyM fun a => do
      return (← whnfR a).isAppOf ``KicsLean.Constraint.atom
    if postsAtom then throwError m!"it posts an atom:{indentExpr t}"
    throwError m!"it is not evident that it posts no atom (outside the constructors of `{iv.name}`):{indentExpr t}"

/-- **What the claims' route finds for a query's `source`** (Y3: the ways to have no joint theorem are
kept apart). -/
inductive SourceRoute where
  /-- No source theorem is registered, or the query has its soundness or completeness half, which the
  scalar route uses. -/
  | absent
  /-- A joint source theorem, registered or already derived. -/
  | joint (thm : Name)
  /-- The registered theorem `src` is the query's; `stmt`, its joint form, is proved by `val`. -/
  | derived (src : Name) (stmt val : Expr)
  /-- The registered theorem `src` is the query's, and its joint form does not follow. -/
  | unusable (src : Name) (why : MessageData)

/-- **The query's route from its registered source theorem** (Y1). A lookup in the `source` slot; the
statement the theorem must have is rebuilt from the query and compared by definitional equality, and a
mismatch is a refusal that shows both. Nothing is found by name. `scalar`: the query has a generated half,
so a binding theorem is not needed. Adds nothing. -/
def sourceRoute (q : Name) (scalar : Bool) : Elab.TermElabM SourceRoute := do
  if let some thm ← jointSource? q then return .joint thm
  if scalar then return .absent
  let some src := Cleap.Meta.slotFind (← getEnv) (Cleap.Meta.Capability.source.key q) | return .absent
  let some P ← Cleap.Meta.programOf q
    | return .unusable src m!"`{q}` has parameters, so the theorem can't be checked against a program"
  let (stated, _) ← Cleap.Meta.statementOf .source q P
  let ty := (← getConstInfo src).type
  -- A query whose reading is joint has a joint statement; a binding theorem in its slot is compared with
  -- the binding statement, so that "another query's" and "cuts at the atom" stay apart (Y3).
  let binding := (← whnfR ty).consumeMData.isAppOf `Cleap.Bridge.SourceLevel
  let isJoint := stated.isAppOf `Cleap.Bridge.SourceLevelA
  let want ← if isJoint && binding then do
      let args := stated.getAppArgs
      mkAppOptM `Cleap.Bridge.SourceLevel #[none, none, none, none, args[4]?, args[5]?, args[6]?, args[7]?]
    else pure stated
  unless ← isDefEq ty want do
    throwError m!"#logic_derive_claims: the registered source theorem `{src}` of `{q}` does not have the statement the query fixes{indentExpr want}\nIt states{indentExpr ty}{← Cleap.Meta.sourceDiffLine ty want}"
  let #[_, _, _, _, S, e, enc, P'] := want.consumeMData.getAppArgs
    | return .unusable src m!"internal: its statement has another form"
  if isJoint then
    return .unusable src m!"its program may post an atom, where a binding statement cuts, so the joint form does not follow: prove `Cleap.Bridge.SourceLevelA`"
  let thmA := q ++ `sourceA
  if (← getEnv).contains thmA then
    return .unusable src m!"its joint form would be named `{thmA}`, a name that is taken ({Cleap.Meta.declOriginText (← getEnv) thmA})"
  let law := `Cleap.Bridge.SourceLevel.joint_of_noGuard
  unless (← getEnv).contains law do
    return .unusable src m!"its joint form needs `{law}`: import `Cleap.Bridge.GraphTele`"
  let stmt ← mkAppOptM `Cleap.Bridge.SourceLevelA
    #[none, none, none, none, some S, some e, some enc, some P']
  let root := mkConst ``KicsLean.Supply.root
  let t ← whnf (mkApp2 P' (mkNatLit 0) root)
  -- `∀ n, P n root = t`, by cases on the fuel: each side is `t` by computation.
  let one ← withLocalDeclD `m (mkConst ``Nat) fun m =>
    isDefEq (mkApp2 P' (mkApp (mkConst ``Nat.succ) m) root).headBeta t
  unless one do
    return .unusable src m!"its program depends on the fuel, and the joint form is derived for a program that is one term"
  let shape ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let motive ← mkLambdaFVars #[n] (← mkEq (mkApp2 P' n root) t)
    let refl ← mkEqRefl t
    let step := .lam `m (mkConst ``Nat) refl .default
    mkLambdaFVars #[n] (mkApp4 (mkConst ``Nat.casesOn [.zero]) motive n refl step)
  let na ← mkFreshExprMVar (← mkAppM ``KicsLean.BranchTerm.NoAtom #[t])
  try solveNoAtomCtors na.mvarId!
  catch ex => return .unusable src m!"its program is not covered by the derivation of the joint form: {ex.toMessageData}"
  let val ← mkAppM law #[shape, ← instantiateMVars na, mkConst src]
  return .derived src stmt val

syntax (name := logicDeriveClaims) "#logic_derive_claims " ident (" at " ident)? : command

/-! ### E8.3: the claims command in three phases (H3, H4 of doc/TASK-E8.md)

**Resolution** decides, for every claim, before anything is emitted, whether it is reused (a name this
command generated earlier, same statement, still the active registration of its slot: `checkReuse`),
to be added (its evidence is present), or absent (with the reason), and names the statement and the
value. **Validation** runs one claim's emission (declaration and registration) in a dry run. A conflict
in either phase (a collision, a reuse that doesn't hold, a slot in conflict, a registered joint source
theorem with another statement, a claim that fails validation) rolls back the whole request: the
command runs under `Cleap.Meta.Atomic.atomically`. **Emission** commits one validated claim as one
unit of partial work (`Cleap.Meta.Atomic.attempt`): a failure after validation rolls back that claim
alone and is reported, and a claim that needs it is then absent. A missing schedule fact makes
coverage (and so correctness) absent and nothing else. -/

/-- What resolution decides for one claim (H4). -/
inductive ClaimPlan where
  /-- Present already and reusable (`checkReuse` held): the line the report shows. -/
  | reused (line : MessageData)
  /-- To be added: emitted by `emit`, which returns the report's line. -/
  | add (emit : Elab.Command.CommandElabM MessageData)
  /-- Absent: the reason, when the report names one here. -/
  | absent (why : Option MessageData)

/-- **Resolution of one claim** (Y4): reused when it exists (`checkReuse`, a conflict throws), to
be added when `ok`, else absent. The emission adds the claim and registers it in its slot, if it has
one, with this command as its origin (Y5: a failed registration is the registration's own error). -/
def resolveClaim (q name : Name) (cap? : Option (Cleap.Meta.Capability × Name)) (ok : Bool)
    (stmt val : Term) : Elab.TermElabM ClaimPlan := do
  if (← getEnv).contains name then
    checkReuse q name stmt (cap?.map (·.2))
    return .reused m!"{name}: reused (generated by this command earlier, same statement, still registered)"
  unless ok do return .absent none
  return .add <| Elab.Command.liftTermElabM do
    addClaim name stmt val
    if let some (cap, _) := cap? then
      Cleap.Meta.registerCapability name q cap none (origin := some deriveCmd)
      return m!"{name}: added, registered as `{cap.name}`"
    return m!"{name}: added"

/-- **Validation, then emission, of one unit** (H3, H4). The unit is validated in a dry run, where a
failure is a conflict that rolls back the request (it throws); then emitted as one unit of partial
work labelled `label` (the failure injection's label, T2), where a failure rolls back the unit alone.
Returns the report's line and whether the unit was committed. -/
def validateEmit (label : Name) (emit : Elab.Command.CommandElabM MessageData) :
    Elab.Command.CommandElabM (MessageData × Bool) := do
  if let .error e ← Cleap.Meta.Atomic.dryRun (Cleap.Meta.Atomic.attempt .anonymous emit) then
    throwError m!"#logic_derive_claims: `{label}` fails validation, so the request adds nothing: {e}"
  match ← Cleap.Meta.Atomic.attempt label emit with
  | .ok line => return (line, true)
  | .error e =>
    return (m!"{label}: absent (validated, but its emission failed and was rolled back, alone: {e})", false)

/-- A planned claim through validation and emission, when every claim it needs (`needs`) was
committed. Returns the report's line, if any, and whether the claim is there. -/
def runPlan (label : Name) (plan : ClaimPlan) (needs : List (Name × Bool)) :
    Elab.Command.CommandElabM (Option MessageData × Bool) := do
  match plan with
  | .reused line => return (some line, true)
  | .absent why => return (why, false)
  | .add emit =>
    if let some (n, _) := needs.find? (!·.2) then
      return (some m!"{label}: absent (needs `{n}`, whose emission failed)", false)
    let (line, ok) ← validateEmit label emit
    return (some line, ok)

/-- The report's lines, without the absent ones. -/
private def pushLine (lines : Array MessageData) : Option MessageData → Array MessageData
  | some l => lines.push l
  | none => lines

/-! ### Evidence of a program without a supply (step G14.2)

doc/TASK-G14.md Y4. A program that makes no choice, binds no unknown and posts no atom takes no supply:
its lift is `q.L : Nat → V`. The walks of the root generators cover such a function like any other
(`q.L.mono`, `q.L.good`, `q.L.keys`); only the step from the function to the query, which instantiates the
supply at the root, is made there for a lift of fuel and supply alone. Here the same step is made for a
lift of fuel alone, when claims are asked for. The statements are the ones a query with a supply has, of
the program `fun n _ => q.L n` (`Cleap.Meta.programOf`), so nothing after this point knows the difference:
the private context is empty, and discovery has nothing to find. -/

/-- The result type of a query whose lift takes fuel and no supply; `none` for any other declaration. -/
def noSupplyResult? (q : Name) : MetaM (Option Expr) := do
  unless (← getEnv).contains (q ++ `L) do return none
  forallTelescopeReducing (← inferType (← mkConstWithLevelParams (q ++ `L))) fun xs res => do
    let #[x] := xs | return none
    unless (← inferType x).isConstOf ``Nat do return none
    return some (← whnf res)

/-- The evidence `q.fam` of a query without a supply, from the lifted function's own: `none` when the
family is not one of the three, or what it needs is not there. -/
def noSupplyUnit? (q : Name) (res : Expr) (fam : Name) :
    Elab.Command.CommandElabM (Option (Elab.Command.CommandElabM Unit)) := do
  let env ← getEnv
  let lift := q ++ `L
  let li := mkCIdent lift
  let name := mkIdent (`_root_ ++ q ++ fam)
  let emit (src : Name) (cmd : Elab.Command.CommandElabM Unit) :
      Option (Elab.Command.CommandElabM Unit) :=
    if env.contains src then some do
      Cleap.Meta.atRoot <| Elab.Command.withScope
        (fun sc => { sc with opts := Elab.async.set sc.opts false }) cmd
      Cleap.Meta.recordGeneratedProofs #[q ++ fam]
      Elab.Command.liftCoreM <| Cleap.Meta.recordDeclOrigin (q ++ fam) deriveCmd
    else none
  match fam with
  | `R =>
    let resStx ← Elab.Command.liftTermElabM <| withOptions (pp.fullNames.set · true) <|
      PrettyPrinter.delab res
    return emit (lift ++ `mono) do
      Elab.Command.elabCommand (← `(command|
        def $name:ident : KicsLean.Refining $resStx :=
          ⟨fun n _ => $li n, fun _ h => $(mkCIdent (lift ++ `mono)) _ _ h⟩))
  | `good =>
    let ref (c : Cleap.Meta.Connection) : Elab.Command.CommandElabM Term :=
      `(fun h => $(mkCIdent (c.ref ++ `good_iff)).2 ($(mkCIdent (c.toRef.getPrefix ++ `toRef_sw)) h))
    let some pf ← (if Cleap.Meta.isGoodPair env res then do
        unless env.contains `Cleap.Std.ProdGen.good_of_sw do return none
        let (some ca, some cb) := (Cleap.Meta.goodConnection? env res.appFn!.appArg!,
          Cleap.Meta.goodConnection? env res.appArg!) | return none
        some <$> `($(mkCIdent `Cleap.Std.ProdGen.good_of_sw) $(← ref ca) $(← ref cb)
          ($(mkCIdent (lift ++ `good)) n []))
      else do
        let some c := Cleap.Meta.goodConnection? env res | return none
        some <$> `(($(mkCIdent (c.toRef.getPrefix ++ `good_untyped)) _).2
          ($(← ref c) ($(mkCIdent (lift ++ `good)) n [])))) | return none
    return emit (lift ++ `good) do
      Elab.Command.elabCommand (← `(command|
        theorem $name:ident : KicsLean.Capability.GoodAtEveryFuel (fun n _ => $li n) := fun n => $pf))
  | `keyCons =>
    let valueOf (ty : Expr) : Option Name :=
      (Cleap.Meta.keysConnection? env ty).map (·.toRef.getPrefix.getPrefix)
    let some (T, hp) ← (if Cleap.Meta.isKeysPair env res then do
        let (some a, some b) := (valueOf res.appFn!.appArg!, valueOf res.appArg!) | return none
        return some (← `($(mkCIdent a) × $(mkCIdent b)),
          ← `($(mkCIdent `Cleap.Std.ProdGen.posts_eq) (fun _ _ => rfl) (fun _ _ => rfl)))
      else do
        let some a := valueOf res | return none
        return some ((⟨(mkCIdent a).raw⟩ : Term), ← `(fun _ _ => rfl))) | return none
    return emit (lift ++ `keys) do
      Elab.Command.elabCommand (← `(command|
        theorem $name:ident : ∀ (n : Nat) (σ : KicsLean.Valuation),
            KicsLean.KeyCons (β := $T) σ ($li n) :=
          fun n σ => KicsLean.KeyS.keyCons $hp
            ($(mkCIdent (lift ++ `keys)) n σ (fun _ => none) KicsLean.Region.bot)))
  | _ => return none

/-- **The evidence families of a query without a supply** (Y4), each emitted as a unit of its own
(a failure rolls back that family alone) under its name, `q.R`, `q.good`, `q.keyCons`. A family that is there already is left alone.
Returns the report's lines; empty for a query with a supply. -/
def emitNoSupplyEvidence (q : Name) : Elab.Command.CommandElabM (Array MessageData) := do
  let some res ← Elab.Command.liftTermElabM (noSupplyResult? q) | return #[]
  let mut lines := #[]
  for fam in [`R, `good, `keyCons] do
    if (← getEnv).contains (q ++ fam) then continue
    let some unit ← noSupplyUnit? q res fam | continue
    lines := lines.push <| match ← Cleap.Meta.Atomic.attempt (q ++ fam) unit with
      | .ok _ => m!"{q ++ fam}: added (the program takes no supply; from the lifted function's own evidence)"
      | .error e => m!"{q ++ fam}: absent (the program takes no supply, and the step from the lifted function's own evidence failed and was rolled back, alone: {e})"
  return lines

/-- The program the claims are about: `q.L`, or `fun n _ => q.L n` for a query without a supply. -/
def claimProgram (q : Name) : MetaM Term := do
  let li := mkCIdent (q ++ `L)
  if (← noSupplyResult? q).isSome then `(fun n _ => $li n) else return li

/-- What resolution finds for coverage (J3, J4, Y9; B7.2). -/
structure CoverageResolution where
  /-- The evidence families the coverage needs that are not there. -/
  missing : List Name
  /-- The schedule's registered resource growth and leaf progress. -/
  res? : Option Name
  leaf? : Option Name
  /-- Why `q.noAtom` was not attempted or failed, if so. -/
  noAtomWhy : Option MessageData
  /-- `q.noAtom` passed its dry run and is emitted before the coverage, as a unit of its own. -/
  noAtomPlanned : Bool
  /-- `q.noAtom` is there with its statement, or planned. -/
  noAtomOk : Bool
  plan : ClaimPlan

/-- **Resolution of coverage**: the completeness half, `NatOnly`, the discovery families, and the
schedule's evidence. -/
def resolveCoverage (q sched : Name) (nm : ClaimNames) (joint? : Option Name) :
    Elab.Command.CommandElabM CoverageResolution := do
  let has (n : Name) : Elab.Command.CommandElabM Bool := return (← getEnv).contains (q ++ n)
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let qi : Ident := mkIdent q
  let si : Ident := mkCIdent sched
  let fams := [`R, `good, `typed, `keyCons, `legal, `bbranching]
  let mut missing : List Name := []
  for n in (if joint?.isSome then fams else `cmpF :: fams) do
    unless ← has n do missing := missing ++ [q ++ n]
  let (res?, leaf?) ← Elab.Command.liftTermElabM (Cleap.Meta.scheduleFacts sched)
  -- Without leaf progress, a program without atoms at every fuel (`q.noAtom`) needs none.
  -- B7.2 (Y2): when the reader classifies `q` as binding and resources grow, the proof is
  -- attempted (in a dry run here; emitted as a unit of its own); the classification only triggers
  -- it.
  let mut noAtomWhy : Option MessageData := none
  let mut noAtomPlanned := false
  if res?.isSome && leaf?.isNone && !(← has `noAtom) then
    match Cleap.Meta.findIn Cleap.Meta.readingExt (← getEnv) q with
    | some .binding =>
      if (← has `T) && (← has `toRef_eq) then
        match ← tryRun (Elab.Command.liftTermElabM (emitNoAtom q)) with
        | none => noAtomPlanned := true
        | some e =>
          noAtomWhy := some m!"the reader classifies the program as binding, but the generated proof `{q ++ `noAtom}` failed: {e}"
      else
        noAtomWhy := some m!"the reader classifies the program as binding, but `{q ++ `noAtom}` needs the pairing's target (`#logic_pairing {q}`)"
    | some (.joint via) =>
      noAtomWhy := some m!"the reader classifies the program as joint (`{via}` may post an atom), so `{q ++ `noAtom}` is not attempted"
    | none => pure ()
  let noAtomStmtOk ← if leaf?.isNone && (← has `noAtom) then
      Elab.Command.liftTermElabM do
        let ty ← Elab.Term.elabType (← `(∀ n, KicsLean.BranchTerm.NoAtom ($(id `R).run n KicsLean.Supply.root)))
        isDefEq (← getConstInfo (q ++ `noAtom)).type ty
    else pure false
  let noAtomOk := noAtomStmtOk || noAtomPlanned
  let route : Option Term ← match joint?, res?, leaf? with
    | some thm, some hR, some hP =>
      some <$> `($(mkCIdent `Cleap.Bridge.Covered.of_sourceLevelA) $si $(mkCIdent hR) $(mkCIdent hP) $(id `R)
        $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching) $(mkCIdent thm))
    | some _, _, _ => pure none
    | none, some hR, some hP =>
      some <$> `(Cleap.Bridge.PairRoute.covered_of_pairing_at $(mkCIdent hR) $(mkCIdent hP) $(id `R)
        $(id `cmpF) $(id `natOnly) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching))
    | none, some hR, none =>
      if noAtomOk then
        some <$> `(Cleap.Bridge.PairRoute.covered_of_pairing_noAtom $(mkCIdent hR) $(id `R) $(id `noAtom)
          $(id `cmpF) $(id `natOnly) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching))
      else pure none
    | none, none, _ => pure none
  let prog ← Elab.Command.liftTermElabM (claimProgram q)
  let covStmt ← `(Cleap.Bridge.Covered $(id `ctx) $si (source% $qi) Cleap.Bridge.scalarView $prog)
  let covKey := Cleap.Meta.coveredKey q false 0 sched
  let plan ← if (← getEnv).contains nm.covered then
      Elab.Command.liftTermElabM <| resolveClaim q nm.covered (some (.covered, covKey)) false
        covStmt (← `(trivial))
    else if missing.isEmpty && route.isSome then
      -- `NatOnly`, shared across schedules: reused (checked here), or emitted with the coverage, in
      -- one unit; the joint route owes none (C3).
      let natOnlyNew ← if joint?.isSome then pure false
        else if (← getEnv).contains nm.natOnly then
          Elab.Command.liftTermElabM <| checkReuse q nm.natOnly
            (← `(Cleap.Bridge.PairComplete.NatOnly $(id `ctx))) none
          pure false
        else pure true
      let plan ← Elab.Command.liftTermElabM <| resolveClaim q nm.covered (some (.covered, covKey)) true
        covStmt route.get!
      match plan with
      | .add emit =>
        pure <| .add do
          if natOnlyNew then
            Elab.Command.liftTermElabM do
              emitNatOnly q
              Cleap.Meta.recordDeclOrigin nm.natOnly deriveCmd
          emit
      | p => pure p
    else pure (.absent none)
  return { missing, res?, leaf?, noAtomWhy, noAtomPlanned, noAtomOk, plan }

/-- The report's line for coverage that is absent and has no line of its own. -/
def coverageAbsentLine (q sched : Name) (nm : ClaimNames) (joint? : Option Name)
    (c : CoverageResolution) : Elab.Command.CommandElabM MessageData := do
  if joint?.isSome then
    let parts : List MessageData :=
      (if c.missing.isEmpty then [] else [m!"missing {c.missing}"]) ++
        (if c.res?.isNone then [m!"the schedule `{sched}` has no registered resource growth (`Cleap.Bridge.ResourceProgress`)"] else []) ++
        (if c.leaf?.isNone then [m!"the schedule `{sched}` has no registered progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`), which the joint route (`Cleap.Bridge.Covered.of_sourceLevelA`) needs: a joint program may post atoms (`@[logic_schedule_fact]`)"] else [])
    return m!"{nm.covered}: absent ({MessageData.joinSep parts "; "})"
  -- G4: name the completeness half's refusal when it is the missing piece.
  let why ← if c.missing.contains (q ++ `cmpF) then
      match ← tryRun (Elab.Command.liftTermElabM (discard <| runRequest .cmpF q q)) with
      | some e => pure m!"; the completeness half is refused: {e}"
      | none => pure m!"; the completeness half is available but not requested"
    else pure m!""
  let lacks ← Elab.Command.liftTermElabM (Cleap.Meta.scheduleLacks sched)
  let schedGap := c.res?.isNone || (c.leaf?.isNone && !c.noAtomOk)
  let schedWhy : MessageData := if schedGap then
      m!"the schedule `{sched}` has no registered {" and no ".intercalate (if c.noAtomOk then lacks.take 1 else lacks)} (`@[logic_schedule_fact]`; without leaf progress, `{q ++ `noAtom}` would do{match c.noAtomWhy with | some w => m!"; {w}" | none => m!""})"
    else m!""
  let parts : List MessageData :=
    (if c.missing.isEmpty then [] else [m!"missing {c.missing}{why}"]) ++
      (if schedGap then [schedWhy] else [])
  return m!"{nm.covered}: absent ({MessageData.joinSep parts "; "})"

/-- Whether the module that declares `n` imports `m`, directly or not; for a declaration of this file, whether this
file does. -/
def declaredWith (env : Environment) (n m : Name) : Bool := Id.run do
  let names := env.header.moduleNames
  let some start := Cleap.Meta.moduleOf? env n | return names.contains m
  let mut seen : NameSet := {}
  let mut todo := #[start]
  -- Each module is taken from `todo` once and brings its imports, so this many rounds suffice.
  for _ in [0:names.size] do
    let mut next := #[]
    for x in todo do
      if x == m then return true
      if seen.contains x then continue
      seen := seen.insert x
      let some i := env.header.moduleNames.idxOf? x | continue
      next := next ++ (env.header.moduleData[i]!.imports.map (·.module))
    if next.isEmpty then return false
    todo := next
  return false

/-- The public module of the owner of `q`'s result type, where the module that declares `q` doesn't import it (step
I14, E2 of doc/TASK-I14.md). Evidence for a result of an owned type is made by its owner's generator, when the query is
declared. Without the owner nothing is made and nothing fails, so a request says which import is missing. -/
def ownerNotImported? (q : Name) : MetaM (Option Name) := do
  let lift := q ++ `L
  let some info := (← getEnv).find? lift | return none
  let head ← forallTelescopeReducing info.type fun _ res => return (← whnfR res).getAppFn.constName?
  let some o := Cleap.Meta.liftOwners.find? fun o => some (Cleap.Meta.liftedTypeName o.type) == head | return none
  return if declaredWith (← getEnv) lift o.publicModule then none else some o.publicModule

/-- The hint that goes with missing evidence: the owner's module to import (`ownerNotImported?`), or nothing. -/
def ownerHint (q : Name) : MetaM MessageData := do
  let some m ← ownerNotImported? q | return m!""
  return m!"; the module `{m}`, whose generator makes this evidence, isn't imported where the query is declared"

/-- **The short report of the claims** (step U1.3, V3 of doc/TASK-U1.md): each claim, emitted with
the schedule assumptions it took, or missing with the reason, in words; internal lemma names only in
the long mode (`set_option cleap.messages.long true`). `noJoint`: why the registered source theorem is
not used, if there is one that is not (step G13.1). -/
def shortClaimsReport (q sched : Name) (joint? : Option Name) (noJoint : Option MessageData) (nm : ClaimNames)
    (cov : CoverageResolution) (cert sound covered correct : Bool) :
    Elab.Command.CommandElabM MessageData := do
  let env ← getEnv
  let decl (n : Name) : MessageData := if env.contains n then .ofConstName n else m!"{n}"
  let route : MessageData := match joint? with
    | some thm => m!" (from its source theorem {decl thm})"
    | none => m!""
  -- Said once, with the first claim that lacks its evidence.
  let hint ← Elab.Command.liftTermElabM (ownerHint q)
  let certLine := if cert then m!"certified: {decl nm.certified}"
    else m!"certified: missing (the query has no generated goodness and typing{hint})"
  let soundLine := if sound then m!"sound: {decl nm.sound}"
    else if !cert then m!"sound: missing (needs certified)"
    else if env.contains nm.sound then m!"sound: missing (its emission failed)"
    else match noJoint with
      | some why => m!"sound: missing ({why})"
      | none => m!"sound: missing (no source theorem registered as `source`, and no soundness half)"
  let assumes : MessageData :=
    if cov.leaf?.isSome then m!"assuming the schedule's resource growth and its solver's progress along a leaf"
    else m!"assuming the schedule's resource growth (the program posts no atom)"
  let lacks ← Elab.Command.liftTermElabM (Cleap.Meta.scheduleLacks sched)
  let lacksWords := lacks.map fun l => (l.splitOn " (").head!
  -- Step G15.2 (Y7): a query without a supply owes no key consistency, and the claim says so.
  let noKeys : MessageData := if (← Elab.Command.liftTermElabM (noSupplyResult? q)).isSome then
      m!"; no key consistency is needed (the program takes no supply)" else m!""
  let covLine ← if covered then pure m!"covered: {decl nm.covered}, at `{sched}`, {assumes}{noKeys}"
    else do
      let schedGap := cov.res?.isNone || (cov.leaf?.isNone && (joint?.isSome || !cov.noAtomOk))
      let wants := if joint?.isSome then lacksWords
        else if cov.noAtomOk then lacksWords.take 1 else lacksWords
      let parts : List MessageData :=
        (if cov.missing.contains (q ++ `cmpF) then [m!"no completeness half"] else []) ++
        (if (cov.missing.erase (q ++ `cmpF)).isEmpty then [] else
          [m!"the query's generated discovery evidence is missing"]) ++
        (if schedGap then [m!"the schedule `{sched}` has no registered {" and no ".intercalate wants}"]
          else [])
      let parts := if parts.isEmpty then [m!"its emission failed"] else parts
      pure m!"covered: missing ({MessageData.joinSep parts "; "})"
  let correctLine := if correct then m!"correct: {decl nm.correct}"
    else m!"correct: missing (needs certified, sound and covered)"
  return m!"#logic_derive_claims {q}{route}:" ++
    MessageData.joinSep ([certLine, soundLine, covLine, correctLine].map (m!"\n  " ++ ·)) m!""

/-- **The request** (B6, B8, E8.3), under the shared wrapper. -/
def deriveClaims (q sched : Name) (stated : Name) : Elab.Command.CommandElabM Unit := do
  let nm := claimNamesAt q sched stated
  -- Resolution. Y4: a name held by anything but this command is a collision, refused before anything
  -- is added.
  for n in [nm.certified, nm.sound, nm.natOnly, nm.covered, nm.correct] do
    if (← getEnv).contains n then
      unless Cleap.Meta.findIn Cleap.Meta.declOriginExt (← getEnv) n == some deriveCmd do
        throwError m!"#logic_derive_claims: `{n}` already exists and was not generated by `#logic_derive_claims` ({Cleap.Meta.declOriginText (← getEnv) n}): a collision; nothing is added (Y4 of doc/TASK-B6.md)"
  let has (n : Name) : Elab.Command.CommandElabM Bool := return (← getEnv).contains (q ++ n)
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let qi : Ident := mkIdent q
  let si : Ident := mkCIdent sched
  let mut lines : Array MessageData ← emitNoSupplyEvidence q
  let prog ← Elab.Command.liftTermElabM (claimProgram q)
  -- B8.1 (C1, C2): the registered joint source theorem of `q`, if any. The registration is a
  -- lookup: the statement it must have is rebuilt from the query and compared with the registered
  -- theorem's by definitional equality; a mismatch is a refusal naming the parts that differ,
  -- before anything is added. Step G13.1: from a binding `source` (`SourceLevel`) of a query without
  -- the scalar halves, the joint statement is derived first, as a unit of its own.
  let mut joint? : Option Name := none
  let mut noJoint : Option MessageData := none
  match ← Elab.Command.liftTermElabM (do sourceRoute q ((← getEnv).contains (q ++ `snd) || (← getEnv).contains (q ++ `cmpF))) with
  | .absent => pure ()
  | .joint thm => joint? := some thm
  | .derived src stmt val =>
    let thmA := q ++ `sourceA
    let (line, ok) ← validateEmit thmA <| Elab.Command.liftTermElabM do
      addGenTheorem thmA stmt val
      Cleap.Meta.recordDeclOrigin thmA deriveCmd
      return m!"{thmA}: added, the registered source theorem `{src}` stated jointly (its program is one term at every fuel and posts no atom)"
    lines := lines.push line
    if ok then joint? := some thmA
    else noJoint := some m!"the joint form of the source theorem {.ofConstName src} was not emitted"
  | .unusable src why => noJoint := some m!"the registered source theorem {.ofConstName src} is the query's, but {why}"
  if let some thm := joint? then
    let scalar := (← has `snd) || (← has `cmpF)
    lines := lines.push m!"route: the registered joint source theorem `{thm}` (`SourceLevelA`){if scalar then m!"; the scalar capabilities are present and not used (C3 of doc/TASK-B8.md)" else m!""}"
  -- Certification (J4): goodness and typing.
  let certPlan ← Elab.Command.liftTermElabM <| resolveClaim q nm.certified
    (some (.certified, Cleap.Meta.Capability.certified.key q)) ((← has `good) && (← has `typed))
    (← `(Cleap.Bridge.Certified $(id `ctx) $prog))
    (← `(Cleap.Bridge.Certified.of_good_typed $(id `good) $(id `typed)))
  -- Source soundness (J4): the soundness half, goodness and typing.
  let certAvailable := !(certPlan matches .absent _)
  let soundPlan ← Elab.Command.liftTermElabM <| resolveClaim q nm.sound
    (some (.sound, Cleap.Meta.soundKey q false)) (certAvailable && (joint?.isSome || (← has `snd)))
    (← `(Cleap.Bridge.SourceSound $(id `ctx) (source% $qi) Cleap.Bridge.scalarView $prog))
    (← match joint? with
      | some thm => `($(mkCIdent `Cleap.Bridge.SourceSound.of_sourceLevelA) $(id `good) $(id `typed) $(mkCIdent thm))
      | none => `(Cleap.Bridge.PairRoute.sourceSound_of_snd $(id `good) $(id `typed) $(id `snd)))
  let cov ← resolveCoverage q sched nm joint?
  -- Correctness (Y3): the constructor applied to the proofs just checked.
  let correctPlan ← Elab.Command.liftTermElabM <| resolveClaim q nm.correct none
    (certAvailable && !(soundPlan matches .absent _) && !(cov.plan matches .absent _))
    (← `(Cleap.Bridge.Correct $(id `ctx) $si (source% $qi) Cleap.Bridge.scalarView $prog))
    (← `(Cleap.Bridge.Correct.of_claims $(mkCIdent nm.certified) $(mkCIdent nm.sound) $(mkCIdent nm.covered)))
  -- Validation and emission, claim by claim.
  let (l, cert) ← runPlan nm.certified certPlan []
  lines := pushLine lines l
  unless cert || l.isSome do lines := lines.push m!"certified: absent (no generated goodness and typing)"
  let (l, sound) ← runPlan nm.sound soundPlan [(nm.certified, cert)]
  lines := pushLine lines l
  unless sound || l.isSome do
    lines := lines.push <| match noJoint with
      | some why => m!"sound: absent ({why})"
      | none => m!"sound: absent (no `{q ++ `snd}`: request the soundness half; or register a joint source theorem as `source`)"
  let mut covNeeds : List (Name × Bool) := []
  if cov.noAtomPlanned then
    let (l, ok) ← runPlan (q ++ `noAtom) (.add do
      Elab.Command.liftTermElabM (emitNoAtom q)
      return m!"{q ++ `noAtom}: added (the reader classifies the program as binding; proved over `{q ++ `T}` by the rules of `Cleap.Bridge.NoAtomRules`)") []
    lines := pushLine lines l
    covNeeds := [(q ++ `noAtom, ok)]
  let (l, covered) ← runPlan nm.covered cov.plan covNeeds
  lines := pushLine lines l
  if covered then
    if let (some _, some hR, some hP) := (joint?, cov.res?, cov.leaf?) then
      let closer ← Elab.Command.liftTermElabM (Cleap.Meta.closerText sched)
      lines := lines.push m!"{nm.covered}: at `{sched}` (closer: {closer}), from the schedule facts `{hR}` and `{hP}`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)"
  else if l.isNone then
    lines := lines.push (← coverageAbsentLine q sched nm joint? cov)
  let (l, correct) ← runPlan nm.correct correctPlan
    [(nm.certified, cert), (nm.sound, sound), (nm.covered, covered)]
  lines := pushLine lines l
  unless correct || l.isSome do lines := lines.push m!"{nm.correct}: absent (needs all three claims)"
  if ← Cleap.Meta.Messages.long then
    logInfo (m!"#logic_derive_claims {q} at {sched}:" ++
      MessageData.joinSep (lines.toList.map (m!"\n  " ++ ·)) m!"")
  else
    logInfo (← shortClaimsReport q sched joint? noJoint nm cov cert sound covered correct)

@[command_elab logicDeriveClaims] def elabLogicDeriveClaims : Elab.Command.CommandElab := fun stx => do
  let q ← Elab.Command.liftTermElabM (queryOf stx[1])
  let stated ← Elab.Command.liftTermElabM (Cleap.Meta.statedSchedule q)
  let sched ← if stx[2].isNone then pure stated
    else Elab.Command.liftTermElabM <|
      Lean.Elab.realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := `ident) stx[2][1])
  -- A conflict in any phase rolls back the request (H4).
  Cleap.Meta.Atomic.atomically (deriveClaims q sched stated)

end Cleap.Meta.PairGen
