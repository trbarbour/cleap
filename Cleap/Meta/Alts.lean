import Cleap.Meta.Typing
import Cleap.PreludeAlts
library_module generator

/-!
# Cleap.Meta.Alts: a generated bound on alternatives (step S4, A3)

Metaprogram module. doc/TASK-S4.md, decision T5. The run theorems take a branching bound common
to every fuel (`BBranching S t A`); `KicsLean.bbranching_of_aw` (E5) gives it from a bound on
alternatives `AltShape.AW A t`. This module proves that bound for generated code, by the same
syntax-directed walk as goodness and typing (`cleap_alts`), over the per-construct lemmas
(`KicsLean.AltBound`, `Cleap.PreludeAlts`, each connected type's `T.L.*_aw`):

* `u.G.aw`, `u.L.aw` for each group of match-site units: by induction on the scrutinee's bound
  `T.L.AW`, then on the fuel (as `typedGroup`);
* `q.alts : ∀ n, AltShape.AW 2 (q.L n Supply.root)` for a query, and
  `q.bbranching : ∀ n, BBranching q.ctx (q.L n Supply.root) 2` from it when the query has a
  generated typing context.

The bound is two: a choice the lifter emits is `<|>` (`choice2`, two alternatives) or the
narrowing of a connected type (numbers and Booleans: two constructors). Callees' bounds carry
through the walk with their own proofs, recursive groups through the induction on fuel.
**Scope.** Tier 2 calls (`rigid*`, `embed`) have no lemma yet, and plain lifts are walked only as
queries: a query that reaches one gets no bound, and the reason is recorded (`noAltsExt`, K11).
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- Bound proofs: `f.L ↦ f.L.aw` (match sites) and `q.L ↦ q.alts` (queries). -/
initialize altsExt : MapExt Name ← registerMapExt `Cleap.Meta.altsExt

/-- Why a lifted function or query has no bound. -/
initialize noAltsExt : MapExt String ← registerMapExt `Cleap.Meta.noAltsExt

/-- The bound the generator proves: two alternatives (see the module doc). -/
def altsBound : Nat := 2

/-- The alternatives lemmas of a lifted type `T.L`, when it is connected and has them. -/
def altsLemmasOf? (env : Environment) (ty : Expr) : Option (Array Name) :=
  match ty.consumeMData with
  | .const (.str t "L") [] => match findIn altsLemmasExt env t with
    | some ls => if ls.isEmpty then none else some ls
    | none => none
  | _ => none

/-- `ty` is a pair of types with bound lemmas, and the product owner's bound exists (step P3.2,
`Cleap.Std.Prod`). A pair is bounded as a scrutinee, an argument, a continuation argument and,
since step P10.3, a query's result (J6). -/
def isBoundedPair (env : Environment) (ty : Expr) : Bool :=
  ty.isAppOfArity `Prod.L 2 && env.contains `Prod.L.AW &&
    (altsLemmasOf? env ty.appFn!.appArg!).isSome && (altsLemmasOf? env ty.appArg!).isSome

/-- A type whose values get a bound hypothesis: a connected type with bound lemmas, or a pair of
them. -/
def hasAlts (env : Environment) (ty : Expr) : Bool :=
  (altsLemmasOf? env ty).isSome || isBoundedPair env ty

/-- `AltShape.AW 2 t`. -/
def awExpr (t : Expr) : MetaM Expr :=
  mkAppOptM ``KicsLean.AltShape.AW #[none, none, none, mkNatLit altsBound, t]

/-- The bound hypothesis of an argument `x`, or `none` when it needs none (fuel, supply, `Unit`):
`AW 2 x` for a connected argument; for a continuation `x : A₁ → … → Aₙ → R`,
`∀ a₁ …, (AW 2 aᵢ) → AW 2 (x a₁ … aₙ)`. -/
def argAW (env : Environment) (x : Expr) : MetaM (Option Expr) := do
  let ty ← normArgTy (← inferType x)
  if isPlainArg ty then return none
  if hasAlts env ty then return some (← awExpr x)
  unless ty.isForall do throwError "alternatives: type `{ty}` has no bound lemmas"
  forallTelescopeReducing ty fun as r => do
    let r ← whnf r
    -- A pair result (step P11): the owner's bound `Prod.L.AW`.
    unless hasAlts env r do
      throwError "alternatives: continuation result type `{r}` has no bound lemmas"
    let rec go (i : Nat) (bs : Array Expr) : MetaM Expr := do
      if h : i < as.size then
        let a := as[i]
        let aty ← normArgTy (← inferType a)
        if isPlainArg aty then go (i + 1) bs
        else if hasAlts env aty then
          withLocalDeclD (Name.mkSimple s!"ha{i}") (← awExpr a) fun ha => go (i + 1) (bs.push ha)
        else throwError "alternatives: continuation argument type `{aty}` has no bound lemmas"
      else mkForallFVars (as ++ bs) (← awExpr (mkAppN x as))
    termination_by as.size - i
    some <$> go 0 #[]

/-- Binds a bound hypothesis for each of `xs` that needs one. -/
def withAWHyps {α : Type} (env : Environment) (xs : Array Expr) (k : Array Expr → MetaM α)
    (pre : String := "h") : MetaM α :=
  let rec go (i : Nat) (hs : Array Expr) : MetaM α := do
    if h : i < xs.size then
      match ← argAW env xs[i] with
      | some hty => withLocalDeclD (Name.mkSimple s!"{pre}{i}") hty fun hx => go (i + 1) (hs.push hx)
      | none => go (i + 1) hs
    else k hs
  termination_by xs.size - i
  go 0 #[]

/-- The bound statement of `f : ty`: `∀ args, hyps → AW 2 (f args)`. -/
def awStmt (env : Environment) (f ty : Expr) : MetaM Expr :=
  forallTelescopeReducing ty fun xs res => do
    let res ← whnf res
    unless hasAlts env res do
      throwError "alternatives: result type `{res}` has no bound lemmas"
    withAWHyps env xs fun hs => do
      mkForallFVars (xs ++ hs) (← awExpr (mkAppN f xs))

/-- The lemmas `cleap_alts` may use: the generic ones and every connected type's. -/
def altsLemmaIdents (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[
    mkCIdent ``KicsLean.ensure.L_aw', mkCIdent ``Cleap.choice2_aw,
    mkCIdent ``KicsLean.AltShape.fail, mkCIdent ``KicsLean.AltShape.cut,
    mkCIdent ``KicsLean.AltShape.choice, mkCIdent ``KicsLean.AltShape.guard,
    mkCIdent ``KicsLean.AltShape.hole,
    mkCIdent ``KicsLean.linAtom_aw, mkCIdent ``KicsLean.OpsAW.nil, mkCIdent ``KicsLean.OpsAW.cons]
  for (_, ls) in (altsLemmasExt.getState env).toList do
    out := out ++ ls.map mkCIdent
  -- The product owner's bound (step P3.2).
  for n in [`Prod.L.mk_aw, `Prod.L.hole_aw, `Prod.L.narrow_aw,
      -- The open projections in a result (step G8.1).
      `Prod.L.fstO_hole_aw, `Prod.L.sndO_hole_aw] do
    if env.contains n then out := out.push (mkCIdent n)
  return out

/-- The bound proofs of the lifted functions that `n`'s value calls. -/
def altsCallees (env : Environment) (n : Name) (own : Array Name := #[]) : Array Ident :=
  match env.find? n |>.bind (·.value?) with
  | none => #[]
  | some v => v.getUsedConstants.filter (!own.contains ·) |>.filterMap fun c =>
      (altsExt.getState env).find? c |>.map mkCIdent

/-- The bound of a group of match-site units, as `typedGroup` proves typing: (1) the bodies by
induction on the scrutinee's bound `T.L.AW`; (2) the projections `u.G.aw`; (3) the fuel wrappers
by induction on the fuel; (4) `u.L.aw`. Units whose scrutinees have different types are proved one
at a time, callees first. -/
def altsGroup (units : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let m := units.size
  let gNames := units.map (· ++ `G)
  let lNames := units.map (· ++ `L)
  let mut callees : Array Ident := #[]
  for g in gNames do callees := callees ++ altsCallees env g lNames
  let lemmas := altsLemmaIdents env ++ callees
  let awOf : Expr → Expr → MetaM Expr := fun scrTy x => do
    if isBoundedPair env scrTy then
      return ← mkAppM `Prod.L.AW #[mkNatLit altsBound, x]
    let some _ := altsLemmasOf? env scrTy
      | throwError "alternatives: scrutinee type `{scrTy}` has no bound lemmas"
    let .const L [] := scrTy.consumeMData | throwError "alternatives: unexpected scrutinee type"
    return mkApp2 (mkConst (L ++ `AW)) (mkNatLit altsBound) x
  let scrTys ← liftTermElabM <| gNames.mapM fun g => do
    forallTelescopeReducing (← inferType (← mkConstWithLevelParams g)) fun xs _ => do
      unless m + 1 < xs.size do throwError "unexpected unit shape"
      whnf (← inferType xs.back!)
  let oneType := scrTys.all (· == scrTys[0]!)
  let batches : Array (Array Nat) ← if oneType then pure #[(List.range m).toArray] else do
    let callsOf (j : Nat) : Array Nat :=
      match env.find? gNames[j]! |>.bind (·.value?) with
      | none => #[]
      | some v => (List.range m).toArray.filter fun i => i != j && v.getUsedConstants.contains gNames[i]!
    let mut order : Array Nat := #[]
    let mut progress := true
    while progress && order.size < m do
      progress := false
      for j in [:m] do
        if !order.contains j && (callsOf j).all order.contains then
          order := order.push j; progress := true
    unless order.size == m do
      throwError "alternatives: match sites on different scrutinee types call each other"
    pure (order.map (#[·]))
  let mut proofs : Array Name := #[]
  let mut done : Array Ident := #[]
  let nCommon := m + 1
  for batch in batches do
    let bNames := batch.map (gNames[·]!)
    let bm := batch.size
    let closeB ← `(tactic| cleap_alts [$(lemmas ++ done),*])
    let gb ← liftTermElabM <| mkConstWithLevelParams bNames[0]!
    -- 1. The bodies.
    let groupStmt ← liftTermElabM do
      forallTelescopeReducing (← inferType gb) fun xs _ => do
        let common := xs[:nCommon].toArray
        let scrTy ← whnf (← inferType xs.back!)
        withLocalDeclD `x scrTy fun x => do
          withLocalDeclD `hx (← awOf scrTy x) fun hx => do
            withAWHyps (pre := "hc") env common fun chs => do
              let conj ← bNames.mapM fun g => do
                let gc ← mkConstWithLevelParams g
                let tyj ← instantiateForall (← inferType gc) common
                forallTelescopeReducing tyj fun ps _ => do
                  let params := ps.pop
                  withAWHyps (pre := "hp") env params fun phs => do
                    mkForallFVars (params ++ phs) (← awExpr (mkAppN gc (common ++ params ++ #[x])))
              mkForallFVars (common ++ #[x, hx] ++ chs) (mkAnds conj.toList)
    let unfoldG ← unfoldTac (bNames.map mkCIdent)
    let groupName := units[batch[0]!]! ++ `G_aw_all
    let names := freshIdents groupStmt (nCommon + 2)
    let hxId := names.back!
    liftTermElabM <| addTheorem groupName groupStmt (← `(Parser.Tactic.tacticSeq|
      intro $names*
      induction $hxId:ident <;> cleap_carry 0 <;> cleap_split_ands <;> $unfoldG:tactic <;> and_intros <;>
        cleap_carry 1 <;> $closeB:tactic))
    proofs := proofs.push groupName
    -- 2. The projections `u.G.aw`, from `AltShape.AW` of the scrutinee (the same proposition).
    for jb in [:bm] do
      let g := bNames[jb]!
      let gc ← liftTermElabM <| mkConstWithLevelParams g
      let stmt ← liftTermElabM do
        forallTelescopeReducing (← inferType gc) fun xs _ => do
          let common := xs[:nCommon].toArray
          let params := xs[nCommon:xs.size - 1].toArray
          let x := xs.back!
          withLocalDeclD `hx (← awExpr x) fun hx => do
            withAWHyps (pre := "hc") env common fun chs =>
              withAWHyps (pre := "hp") env params fun phs => do
                mkForallFVars (common ++ #[x, hx] ++ chs ++ params ++ phs) (← awExpr (mkAppN gc xs))
      let ns := freshIdents stmt
      let headCount := (← liftTermElabM do
        forallTelescopeReducing groupStmt fun ys _ => pure ys.size)
      let headNs := ns[:headCount].toArray
      let restNs := ns[headCount:].toArray
      let app ← `($(mkCIdent groupName) $(headNs.map (⟨·.raw⟩))*)
      let pr ← projTerm app jb bm
      let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
      liftTermElabM <| addTheorem (g ++ `aw) stmt
        (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
      proofs := proofs.push (g ++ `aw)
      done := done.push (mkCIdent (g ++ `aw))
  -- 3. The fuel wrappers, by induction on the fuel.
  let gAW := gNames.map fun g => mkCIdent (g ++ `aw)
  let closeL ← `(tactic| cleap_alts [$(lemmas ++ gAW),*])
  let lIds := lNames.map mkCIdent
  let lStmt ← liftTermElabM do
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let conj ← lNames.mapM fun l => do
        let lc ← mkConstWithLevelParams l
        let rest ← instantiateForall (← inferType lc) #[n]
        awStmt env (mkApp lc n) rest
      mkForallFVars #[n] (mkAnds conj.toList)
  let unfoldL ← unfoldTac lIds
  let lName := units[0]! ++ `L_aw_all
  let nId := mkIdent `n
  let ihId := mkIdent `ih
  liftTermElabM <| addTheorem lName lStmt (← `(Parser.Tactic.tacticSeq|
    intro $nId:ident
    induction $nId:ident with
    | zero => and_intros <;> cleap_carry 2 <;> $unfoldL:tactic <;> $closeL:tactic
    | succ $nId:ident $ihId:ident =>
      cleap_split_ands
      and_intros <;> cleap_carry 2 <;> $unfoldL:tactic <;> $closeL:tactic))
  proofs := proofs.push lName
  -- 4. The projections `u.L.aw`.
  for j in [:m] do
    let lc ← liftTermElabM <| mkConstWithLevelParams lNames[j]!
    let stmt ← liftTermElabM do awStmt env lc (← inferType lc)
    let ns := freshIdents stmt
    let pr ← projTerm (← `($(mkCIdent lName) $(ns[0]!))) j m
    let restNs := ns[1:].toArray
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addTheorem (lNames[j]! ++ `aw) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (lNames[j]! ++ `aw)
  recordGeneratedProofs proofs
  for l in lNames do
    modifyEnv fun env => altsExt.addEntry env (l, l ++ `aw)

/-- Tries the bound for a group of match-site units; a failure is recorded for each unit (K11). -/
def emitAltsGroup (units : Array Name) : CommandElabM Unit := do
  -- One unit of partial work (doc/TASK-E8.md H3), synchronous: a failure is undone and recorded.
  let r ← Atomic.attempt .anonymous (altsGroup units)
    (onError := fun _ => m!"the bound did not elaborate")
  if let .error e := r then
    let msg ← (← addMessageContext e).toString
    for u in units do
      modifyEnv fun env => noAltsExt.addEntry env (u ++ `L, msg)

/-- The bound of the query lifted as `lift` (`q.alts`), and its branching bound (`q.bbranching`)
when it has a generated typing context. -/
def emitAlts (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let base := lift.getPrefix
  let record (why : String) : CommandElabM Unit :=
    modifyEnv fun env => noAltsExt.addEntry env (lift, why)
  let ty ← liftTermElabM do inferType (← mkConstWithLevelParams lift)
  let (isQuery, withSupply) ← liftTermElabM <| forallTelescopeReducing ty fun xs _ => do
    let tys : Array Expr ← xs.mapM fun x => inferType x
    return (tys.size == 2 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply ||
      tys.size == 1 && tys[0]!.isConstOf ``Nat, xs.size == 2)
  unless isQuery do
    record "the bound is generated for queries (fuel and supply only)"; return
  -- A pair-valued result (step P10.3, J6): bounded by the owner's bound (`Prod.L.AW`), whose
  -- branching bound is the owner's `LawfulAlts` (step P8.2).
  let res ← liftTermElabM <| forallTelescopeReducing ty fun _ r => whnf r
  unless (altsLemmasOf? env res).isSome || isBoundedPair env res do
    if res.isAppOf `Prod.L then
      record "a pair-valued result whose fields are not both bounded: the owner's bound covers pairs of types with bound lemmas (doc/TASK-P3.md P3.2)"
    else
      record s!"result type `{res}` has no bound lemmas"
    return
  if let some v := env.find? lift |>.bind (·.value?) then
    for c in v.getUsedConstants do
      if (altsExt.getState env).contains c then continue
      if let some why := (noAltsExt.getState env).find? c then
        record s!"it calls `{c.replacePrefix base .anonymous}`, which has no bound: {why}"; return
  let lemmas := altsLemmaIdents env ++ altsCallees env lift
  let alts := base ++ `alts
  let app ← if withSupply then `($(mkCIdent lift) n KicsLean.Supply.root) else `($(mkCIdent lift) n)
  let unf ← liftUnfold env lift
  if let some why ← attempt (atRoot <| withScope
      (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand (← `(command|
      theorem $(mkIdent alts):ident : ∀ n, KicsLean.AltShape.AW $(quote altsBound) $app := by
        intro n; simp only [$unf,*]; cleap_alts [$lemmas,*]))) then
    record why; return
  modifyEnv fun env => altsExt.addEntry env (lift, alts)
  let mut proofs := #[alts]
  let ctx := base ++ `ctx
  if env.contains ctx then
    let bb := base ++ `bbranching
    if (← attempt (atRoot <| elabCommand (← `(command|
        theorem $(mkIdent bb):ident : ∀ n, KicsLean.BBranching $(mkCIdent ctx) $app $(quote altsBound) :=
          KicsLean.bbranching_all $(mkCIdent ctx) (by decide) $(mkCIdent alts))))).isNone then
      proofs := proofs.push bb
  recordGeneratedProofs proofs

/-- `#logic_alts q`: the bound on alternatives generated for the query `q` (step S4, A3), or why
there is none. -/
syntax (name := logicAlts) "#logic_alts " ident : command

@[command_elab logicAlts] def elabLogicAlts : CommandElab := fun stx => do
  let lift ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom stx[1] (stx[1].getId ++ `L))
  let q := lift.getPrefix
  let shown := stx[1].getId
  let env ← getEnv
  let msg := match altsExt.getState env |>.find? lift with
    | some t => s!"bounded: {t.replacePrefix q shown}"
    | none => s!"not bounded: {(noAltsExt.getState env).find? lift |>.getD "not a lifted query"}"
  logInfo m!"{shown}: {msg}"

end Cleap.Meta
