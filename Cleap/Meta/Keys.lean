import Cleap.Meta.Legal
import KicsLean.KeyShape

/-!
# Cleap.Meta.Keys: generated pathwise key consistency (step S5.2, C3)

Metaprogram module. doc/TASK-S5.md, S5.2, with Fable's design (REPORT-S5). The derivation's key
premise (`KicsLean.KeyCons σ t`: on the σ-path, one key carries one payload) follows from key
consistency in a frame and a region (`KicsLean.KeyS`, `KicsLean/KeyShape.lean`) with the empty
frame (`KicsLean.KeyS.keyCons`). The generator proves, for a lifted function `f.L`,

  `f.L.keys : ∀ args σ K (U), (hyps) → KicsLean.KeyS σ K R (f.L args)`

where the region `R` is `Region.under s` for a function with a supply `s` (the keys of the IDs
allocated below it), and a quantified `U` otherwise (a match site's unit, a function without
atoms of its own). Hypotheses: a connected argument is in the frame (`KeyS σ K ⊥ a`: every post
is the frame's, the posts of a shared value); a continuation maps frame values into its own
region (`under s'` for one with a supply `s'`, else `R`). The frame `K` is quantified, so a call
can share a value by `KeyS.bind`.

Proofs are syntax-directed by `cleap_keys` (the walker of `Cleap.Meta.MonoTac`): the composition
lemmas keep sites' regions apart (`Disj`, closed by the generated site literals), a lemma's
region weakens to the goal's (`KeyS.weak`). A match site: all units at once by structural
induction on the scrutinee, the scrutinee in the frame; a choice and a guard of the scrutinee are
copied (`KeyS.choice_cong`, `KeyS.guard_cong`), a constructor's field is in the frame by its
inversion (`cleap_keys_inv`). Fuel wrappers by induction on the fuel.

A query `q` also gets

  `q.keyCons : ∀ n σ, KicsLean.KeyCons σ (q.L n Supply.root)`

pathwise key consistency at every fuel: no check at a fixed fuel (A10). A failure is recorded
(`#logic_keys`) and changes nothing else (K11).
-/

open Lean Elab Command Meta Term

namespace Cleap

/-- **`<|>`**: one alternative is on the σ-path, in the site's region. -/
theorem choice2_keys {α : Type} [KicsLean.NonDet α] [KicsLean.KeyShape α] {σ : KicsLean.Valuation}
    {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} {i : KicsLean.ID}
    {a b : Unit → α} (ha : ∀ u, KicsLean.KeyS σ K U (a u)) (hb : ∀ u, KicsLean.KeyS σ K U (b u)) :
    KicsLean.KeyS σ K U (choice2 i a b) :=
  KicsLean.KeyS.choice fun
    | 0, _ => ha ()
    | 1, _ => hb ()
    | _ + 2, _ => KicsLean.KeyS.fail

end Cleap

namespace Cleap.Meta

/-- Key-consistency proofs: `f.L ↦ f.L.keys`. -/
initialize keysExt : MapExt Name ← registerMapExt `Cleap.Meta.keysExt

/-- Why a lifted function has no key-consistency proof. -/
initialize noKeysExt : MapExt String ← registerMapExt `Cleap.Meta.noKeysExt

/-- The connection of a type whose key-consistency lemmas were generated (`connectKeys`). -/
def keysConnection? (env : Environment) (ty : Expr) : Option Connection :=
  match connectionOfLifted env ty with
  | some c => match ty with
    | .const (.str t "L") [] => match findIn keysLemmasExt env t with
      | some ls => if ls.isEmpty then none else some c
      | none => none
    | _ => none
  | none => none

/-- A pair of types with key lemmas whose owner's key facts are imported (step P10.4,
`Cleap.Std.ProdGen`): a query may return it. -/
def isKeysPair (env : Environment) (ty : Expr) : Bool :=
  ty.isAppOfArity `Prod.L 2 && env.contains `Cleap.Std.ProdGen.mk_keys &&
    (keysConnection? env ty.appFn!.appArg!).isSome && (keysConnection? env ty.appArg!).isSome

/-- Whether a lemma name is an inversion (`T.L.C_keys_inv`). -/
def isKeysInv (n : Name) : Bool :=
  match n with
  | .str _ s => s.endsWith "_keys_inv"
  | _ => false

/-- The lemmas `cleap_keys` may use: the generic ones and every connected type's (inversions
excepted: `cleap_keys_inv` applies them forward). -/
def keysLemmaIdents (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[
    mkCIdent ``KicsLean.ensure.L_keys, mkCIdent ``Cleap.choice2_keys,
    mkCIdent ``KicsLean.KeyS.fail, mkCIdent ``KicsLean.KeyS.cut,
    mkCIdent ``KicsLean.KeyS.choice_cong, mkCIdent ``KicsLean.KeyS.guard_cong,
    -- `atom!`: the atom, then its literal operand list.
    mkCIdent ``KicsLean.linAtom_keys, mkCIdent ``KicsLean.OpsKeys.nil,
    mkCIdent ``KicsLean.OpsKeys.cons]
  for (_, ls) in (keysLemmasExt.getState env).toList do
    out := out ++ (ls.filter (!isKeysInv ·)).map mkCIdent
  -- The product owner's constructor (step P10.4): both fields' regions kept apart.
  if env.contains `Cleap.Std.ProdGen.mk_keys then
    out := out.push (mkCIdent `Cleap.Std.ProdGen.mk_keys)
  -- One computation in both fields (step P13.1, K3): a `let`-bound guarded value used as both
  -- fields shares its keys with one payload. Tried after `mk_keys`, which keeps regions apart;
  -- it applies only when the two fields are the same term.
  if env.contains `Cleap.Std.ProdGen.mk_keys_self then
    out := out.push (mkCIdent `Cleap.Std.ProdGen.mk_keys_self)
  if env.contains `Cleap.Std.ProdGen.hole_keys then
    out := out.push (mkCIdent `Cleap.Std.ProdGen.hole_keys)
  -- A matched pair (step P12.3, N5): narrowing an unopened pair, by the owner's lemma.
  if env.contains `Cleap.Std.ProdGen.narrow_keys then
    out := out.push (mkCIdent `Cleap.Std.ProdGen.narrow_keys)
  return out

/-- The constructor inversions of every connected type. -/
def keysInvIdents (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[]
  for (_, ls) in (keysLemmasExt.getState env).toList do
    out := out ++ (ls.filter isKeysInv).map mkCIdent
  -- An opened pair (step P12.3, N5): its fields are in the frame, by the owner's inversions.
  for l in [`Cleap.Std.ProdGen.mk_fst_keys_inv, `Cleap.Std.ProdGen.mk_snd_keys_inv] do
    if env.contains l then out := out.push (mkCIdent l)
  return out

/-- `cleap_keys_inv [l₁, …]`: for each hypothesis and each inversion `lᵢ` that applies to it,
adds the inversion's conclusion (a constructor's field is in the frame when the constructor
is). -/
elab "cleap_keys_inv " "[" ls:ident,* "]" : tactic => Tactic.withMainContext do
  let lemmas ← ls.getElems.mapM fun l => do
    mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo l)
  let mut g ← Tactic.getMainGoal
  let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  for d in decls do
    for l in lemmas do
      let s ← saveState
      try
        let e ← mkAppM' l #[d.toExpr]
        let ty ← instantiateMVars (← inferType e)
        if ty.hasMVar then s.restore; continue
        let (_, g') ← (← g.assert (← mkFreshUserName `hinv) ty e).intro1
        g := g'
      catch _ => s.restore
  Tactic.replaceMainGoal [g]

/-- `KeyS σ K R t`. -/
def keysExpr (σ K R t : Expr) : MetaM Expr :=
  mkAppOptM ``KicsLean.KeyS #[none, none, none, σ, K, R, t]

/-- `Region.bot`. -/
def regionBot : Expr := mkConst ``KicsLean.Region.bot

/-- The region of an application with arguments `xs`: below its supply, if it has one, else
`R`. -/
def regionOf (xs : Array Expr) (R : Expr) : MetaM Expr := do
  for x in xs do
    if (← normArgTy (← inferType x)).isConstOf ``KicsLean.Supply then
      return mkApp (mkConst ``KicsLean.Region.under) x
  return R

/-- The hypothesis of an argument `x` (see the module doc), or `none` when it needs none. -/
def argKeys (env : Environment) (σ K R x : Expr) : MetaM (Option Expr) := do
  let ty ← normArgTy (← inferType x)
  if isPlainArg ty then return none
  -- A pair argument (the scrutinee of a pair match, step P11): the owner's `KeyS` for pairs.
  if (keysConnection? env ty).isSome || isKeysPair env ty then
    return some (← keysExpr σ K regionBot x)
  unless ty.isForall do throwError "key consistency: type `{ty}` has no key lemmas"
  forallTelescopeReducing ty fun as r => do
    let r ← whnf r
    unless (keysConnection? env r).isSome || isKeysPair env r do
      throwError "key consistency: continuation result type `{r}` has no key lemmas"
    let R' ← regionOf as R
    let mut hs : Array Expr := #[]
    let rec go (i : Nat) (hs : Array Expr) : MetaM Expr := do
      if h : i < as.size then
        let a := as[i]
        let aty ← normArgTy (← inferType a)
        if isPlainArg aty then go (i + 1) hs
        else if (keysConnection? env aty).isSome || isKeysPair env aty then
          withLocalDeclD (Name.mkSimple s!"ha{i}") (← keysExpr σ K regionBot a) fun ha =>
            go (i + 1) (hs.push ha)
        else throwError "key consistency: continuation argument type `{aty}` has no key lemmas"
      else mkForallFVars (as ++ hs) (← keysExpr σ K R' (mkAppN x as))
    termination_by as.size - i
    some <$> go 0 hs

/-- Binds a hypothesis for each of `xs` that needs one. -/
def withKeysHyps {α : Type} (env : Environment) (σ K R : Expr) (xs : Array Expr)
    (k : Array Expr → MetaM α) (pre : String := "h") : MetaM α :=
  let rec go (i : Nat) (hs : Array Expr) : MetaM α := do
    if h : i < xs.size then
      match ← argKeys env σ K R xs[i] with
      | some hty => withLocalDeclD (Name.mkSimple s!"{pre}{i}") hty fun hx => go (i + 1) (hs.push hx)
      | none => go (i + 1) hs
    else k hs
  termination_by xs.size - i
  go 0 #[]

/-- Binds the valuation and the frame. -/
def withSigmaK {α : Type} (k : Expr → Expr → MetaM α) : MetaM α := do
  let kTy ← mkArrow (mkConst ``KicsLean.ID)
    (mkApp (mkConst ``Option [0]) (mkConst ``KicsLean.LinAtom))
  withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ =>
    withLocalDeclD `K kTy fun K => k σ K

/-- The statement of `f : ty`: `∀ args σ K (U), hyps → KeyS σ K R (f args)`, `U` bound only
for a function without a supply. -/
def keysStmt (env : Environment) (f ty : Expr) : MetaM Expr :=
  forallTelescopeReducing ty fun xs res => do
    let res ← whnf res
    unless (keysConnection? env res).isSome || isKeysPair env res do
      throwError "key consistency: result type `{res}` has no key lemmas"
    withSigmaK fun σ K => do
      let hasSupply ← xs.anyM fun x => do
        return (← normArgTy (← inferType x)).isConstOf ``KicsLean.Supply
      let body (U? : Option Expr) : MetaM Expr := do
        let R ← regionOf xs (U?.getD regionBot)
        withKeysHyps env σ K R xs fun hs => do
          mkForallFVars (xs ++ #[σ, K] ++ U?.toArray ++ hs) (← keysExpr σ K R (mkAppN f xs))
      if hasSupply then body none
      else withLocalDeclD `U (mkConst ``KicsLean.Region) fun U => body (some U)

/-- The walk's bookkeeping, for `predCallees` (its predicate is unused there). -/
def keysWalkInfo : ScopeWalk where
  what := "key consistency"
  suffix := `keys
  hasCtx := false
  pred _ _ _ := throwError "unused"
  isType _ _ := false
  isResult _ _ := false
  scrut _ _ _ _ _ := throwError "unused"
  lemmas := keysLemmaIdents
  close ls := `(tactic| cleap_keys [$ls,*])
  ext := keysExt
  noExt := noKeysExt

/-- The proof of a plain lift `f.L`, `f.L.keys`. -/
def keysPlain (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let callees ← liftTermElabM <| predCallees keysWalkInfo env lift
  let lemmas := keysLemmaIdents env ++ callees.map mkCIdent
  let fc ← liftTermElabM <| mkConstWithLevelParams lift
  let stmt ← liftTermElabM do keysStmt env fc (← inferType fc)
  let names := freshIdents stmt
  let unf ← liftUnfold env lift
  liftTermElabM <| addTheorem (lift ++ `keys) stmt
    (← `(Parser.Tactic.tacticSeq|
      intro $names*
      simp only [$unf,*]
      cleap_keys [$lemmas,*]))
  modifyEnv fun env => keysExt.addEntry env (lift, lift ++ `keys)
  recordGeneratedProofs #[lift ++ `keys]

/-- The proofs of a group of units (each with `u.G` and `u.L`), as `predGroup`: (1) all bodies
at once by structural induction on the scrutinee, in the frame; (2) the projections
`u.G.keys`; (3) the fuel wrappers by induction on the fuel; (4) `u.L.keys`. -/
def keysGroup (units : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let m := units.size
  let gNames := units.map (· ++ `G)
  let lNames := units.map (· ++ `L)
  let mut callees : Array Name := #[]
  for g in gNames do callees := callees ++ (← liftTermElabM <| predCallees keysWalkInfo env g lNames)
  let lemmas := keysLemmaIdents env ++ callees.map mkCIdent
  let invs := keysInvIdents env
  let gIds := gNames.map mkCIdent
  let g0 ← liftTermElabM <| mkConstWithLevelParams gNames[0]!
  -- The statement of unit `gc` at the common values: `∀ σ K U x hx chs params phs, KeyS …`
  -- (with `pre` binders before `σ`).
  let unitBody (gc : Expr) (common params : Array Expr) (x σ K U : Expr)
      (k : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
    let R ← regionOf params U
    withKeysHyps (pre := "hp") env σ K R params fun phs => do
      k (params ++ phs) (← keysExpr σ K R (mkAppN gc (common ++ params ++ #[x])))
  -- 1. The bodies.
  let (groupStmt, nCommon) ← liftTermElabM do
    forallTelescopeReducing (← inferType g0) fun xs _ => do
      let nCommon := m + 1
      unless nCommon < xs.size do throwError "unexpected unit shape"
      let common := xs[:nCommon].toArray
      let scrTy ← whnf (← inferType xs.back!)
      -- A pair scrutinee (step P12.3): the owner's lemmas for a matched pair (N5).
      unless (keysConnection? env scrTy).isSome || isKeysPair env scrTy do
        throwError "key consistency: scrutinee type `{scrTy}` has no key lemmas"
      withSigmaK fun σ K => withLocalDeclD `U (mkConst ``KicsLean.Region) fun U =>
      withLocalDeclD `x scrTy fun x => do
        withLocalDeclD `hx (← keysExpr σ K regionBot x) fun hx => do
          withKeysHyps (pre := "hc") env σ K U common fun chs => do
            let conj ← gNames.mapM fun g => do
              let gc ← mkConstWithLevelParams g
              let tyj ← instantiateForall (← inferType gc) common
              forallTelescopeReducing tyj fun ps _ =>
                unitBody gc common ps.pop x σ K U mkForallFVars
            return (← mkForallFVars (common ++ #[σ, K, U, x, hx] ++ chs) (mkAnds conj.toList),
              nCommon)
  let unfoldG ← unfoldTac gIds
  let groupName := units[0]! ++ `G_keys_all
  let names := freshIdents groupStmt (nCommon + 4)
  let xId := names.back!
  let close ← `(tactic| cleap_keys [$lemmas,*])
  let inv ← `(tactic| cleap_keys_inv [$invs,*])
  liftTermElabM <| addTheorem groupName groupStmt (← `(Parser.Tactic.tacticSeq|
    intro $names*
    induction $xId:ident <;> intros <;> $inv:tactic <;> cleap_split_ands <;> $unfoldG:tactic <;>
      and_intros <;> intros <;> $close:tactic))
  let mut proofs := #[groupName]
  -- 2. The projections `u.G.keys`, in the group statement's order.
  for j in [:m] do
    let gc ← liftTermElabM <| mkConstWithLevelParams gNames[j]!
    let stmt ← liftTermElabM do
      forallTelescopeReducing (← inferType gc) fun xs _ => do
        let common := xs[:nCommon].toArray
        let params := xs[nCommon:xs.size - 1].toArray
        let x := xs.back!
        withSigmaK fun σ K => withLocalDeclD `U (mkConst ``KicsLean.Region) fun U => do
          withLocalDeclD `hx (← keysExpr σ K regionBot x) fun hx => do
            withKeysHyps (pre := "hc") env σ K U common fun chs => do
              unitBody gc common params x σ K U fun bs concl =>
                mkForallFVars (common ++ #[σ, K, U, x, hx] ++ chs ++ bs) concl
    let ns := freshIdents stmt
    let headCount := (← liftTermElabM do
      forallTelescopeReducing groupStmt fun ys _ => pure ys.size)
    let headNs := ns[:headCount].toArray
    let restNs := ns[headCount:].toArray
    let app ← `($(mkCIdent groupName) $(headNs.map (⟨·.raw⟩))*)
    let pr ← projTerm app j m
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addTheorem (gNames[j]! ++ `keys) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (gNames[j]! ++ `keys)
  -- 3. The fuel wrappers, by induction on the fuel.
  let gProofs := gNames.map fun g => mkCIdent (g ++ `keys)
  let closeL ← `(tactic| cleap_keys [$(lemmas ++ gProofs),*])
  let lIds := lNames.map mkCIdent
  let lStmt ← liftTermElabM do
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let conj ← lNames.mapM fun l => do
        let lc ← mkConstWithLevelParams l
        keysStmt env (mkApp lc n) (← instantiateForall (← inferType lc) #[n])
      mkForallFVars #[n] (mkAnds conj.toList)
  let unfoldL ← unfoldTac lIds
  let lName := units[0]! ++ `L_keys_all
  let nId := mkIdent `n
  let ihId := mkIdent `ih
  liftTermElabM <| addTheorem lName lStmt (← `(Parser.Tactic.tacticSeq|
    intro $nId:ident
    induction $nId:ident with
    | zero => and_intros <;> intros <;> $unfoldL:tactic <;> $closeL:tactic
    | succ $nId:ident $ihId:ident =>
      cleap_split_ands
      and_intros <;> intros <;> $unfoldL:tactic <;> $closeL:tactic))
  proofs := proofs.push lName
  -- 4. The projections `u.L.keys`.
  for j in [:m] do
    let lc ← liftTermElabM <| mkConstWithLevelParams lNames[j]!
    let stmt ← liftTermElabM do keysStmt env lc (← inferType lc)
    let ns := freshIdents stmt
    let pr ← projTerm (← `($(mkCIdent lName) $(ns[0]!))) j m
    let restNs := ns[1:].toArray
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addTheorem (lNames[j]! ++ `keys) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (lNames[j]! ++ `keys)
  recordGeneratedProofs proofs
  for l in lNames do
    modifyEnv fun env => keysExt.addEntry env (l, l ++ `keys)

/-- `q.keyCons` for a query with a supply: key consistency on the σ-path at every fuel, from
`q.L.keys` in the empty frame (A10: no check at a fixed fuel). -/
def keysQuery (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let base := lift.getPrefix
  let (res, withSupply) ← liftTermElabM do
    let ty ← inferType (← mkConstWithLevelParams lift)
    forallTelescopeReducing ty fun xs r => return (← whnf r, xs.size == 2)
  unless withSupply do throwError "key consistency: a query without a supply has no root region"
  -- The value type, and why the demand bound's posts are the key shape's: by definition for a
  -- connected type; for a pair (step P10.4), the owner's `posts_eq` from the fields'.
  let valueOf (ty : Expr) : CommandElabM Term := do
    let some c := keysConnection? env ty | throwError "key consistency: no connection for `{ty}`"
    pure (mkCIdent (c.toRef.getPrefix.getPrefix))
  let (T, hp) ← if isKeysPair env res then do
      let A ← valueOf res.appFn!.appArg!
      let B ← valueOf res.appArg!
      pure (← `($A × $B), ← `($(mkCIdent `Cleap.Std.ProdGen.posts_eq) (fun _ _ => rfl) (fun _ _ => rfl)))
    else pure (← valueOf res, ← `(fun _ _ => rfl))
  let keyCons := base ++ `keyCons
  atRoot <| withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <|
    elabCommand (← `(command|
    theorem $(mkIdent keyCons):ident : ∀ (n : Nat) (σ : KicsLean.Valuation),
        KicsLean.KeyCons (β := $T) σ ($(mkCIdent lift) n KicsLean.Supply.root) :=
      fun n σ => KicsLean.KeyS.keyCons $hp
        ($(mkCIdent (lift ++ `keys)) n KicsLean.Supply.root σ (fun _ => none))))
  modifyEnv fun env => keysExt.addEntry env (base ++ `keyCons, keyCons)
  recordGeneratedProofs #[keyCons]

/-- Tries to emit key consistency for a lifted group (after legality). A failure is recorded
for every unit and changes nothing else (K11). -/
def emitKeys (units : Array Name) (plain : Option Name) (lifts : Array Name) :
    CommandElabM Unit := do
  let record (msg : String) : CommandElabM Unit :=
    for p in lifts ++ units.map (· ++ `L) do
      modifyEnv fun env => noKeysExt.addEntry env (p, msg)
  let why? ← attempt do
    match plain with
    | some l => keysPlain l
    | none => keysGroup units
  if let some why := why? then record why; return
  -- The query's premise; its failure (no `DemandBound` for the type) costs only `keyCons`.
  if let some l := plain then
    if ← isQueryLift l then
      if let some why := ← attempt (keysQuery l) then
        modifyEnv fun env => noKeysExt.addEntry env (l.getPrefix ++ `keyCons, why)

/-! ## `keycons`: the rule on hand-written terms (V2) -/

/-- A key posted twice on one path of `e` with payloads not shown equal: the first atom guard
below another with the same key and a different payload (`anc`: the atom guards above). -/
partial def keyClash? (e : Expr) (anc : List (Expr × Expr)) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  match e with
  | .lam .. => lambdaTelescope e fun _ b => keyClash? b anc
  | .mdata _ b => keyClash? b anc
  | _ =>
    let args := e.getAppArgs
    let isGuard := match e.getAppFn.constName? with
      | some (.str _ "guard") => decide (args.size ≥ 3)
      | _ => false
    if isGuard then
      let g := args[args.size - 3]!
      let c := args[args.size - 2]!
      let x := args[args.size - 1]!
      if c.isAppOfArity ``KicsLean.Constraint.atom 1 then
        let a := c.appArg!
        for (g', a') in anc do
          if (← isDefEq g g') && !(← isDefEq a a') then return some (g, a', a)
        return ← keyClash? x ((g, a) :: anc)
      return ← keyClash? x anc
    for a in args do
      if let some r ← keyClash? a anc then return some r
    return none

/-- `keycons [d₁, …]` proves `KeyCons σ t` for a term `t` (after unfolding the `dᵢ`) by the
generated rule (step S5.2, V2): a fresh atom guard extends the frame with its payload
(`KeyS.guard_fresh`), a reused key must carry the frame's payload (`KeyS.guard_known'`), a choice
is proved per alternative under its decision. On failure it names a key posted twice on one path
with payloads it cannot show equal. -/
syntax (name := keyconsTac) "keycons " "[" ident,* "]" : tactic

@[tactic keyconsTac] def evalKeycons : Tactic.Tactic := fun stx => do
  let ds : Array Ident := stx[2].getSepArgs.map (⟨·⟩)
  unless ds.isEmpty do
    let ls ← ds.mapM fun d => `(Parser.Tactic.simpLemma| $d:ident)
    Tactic.evalTactic (← `(tactic| simp only [$ls,*]))
  let g ← Tactic.getMainGoal
  let t ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    match ty.getAppArgs.back? with
    | some t => pure t
    | none => throwError "keycons: the goal is not `KeyCons σ t`"
  let lemmas : Array Ident := #[mkCIdent ``KicsLean.KeyS.guard_known',
    mkCIdent ``KicsLean.KeyS.guard_fresh, mkCIdent ``KicsLean.KeyS.guard_bind,
    mkCIdent ``KicsLean.KeyS.choice, mkCIdent ``KicsLean.KeyS.fail, mkCIdent ``KicsLean.KeyS.cut,
    mkCIdent ``KicsLean.KeyS.hole,
    -- A reference term spells its guards and choices as constructors.
    mkCIdent ``KicsLean.N.L.guard_known_keys, mkCIdent ``KicsLean.N.L.guard_fresh_keys,
    mkCIdent ``KicsLean.N.L.guard_bind_keys, mkCIdent ``KicsLean.N.L.choice_keys,
    mkCIdent ``KicsLean.N.L.succ_keys, mkCIdent ``KicsLean.N.L.zero_keys]
  let s ← saveState
  try
    Tactic.evalTactic (← `(tactic| apply KicsLean.KeyS.keyCons (fun _ _ => rfl)))
    let gs ← Tactic.getGoals
    let some main := gs.head? | throwError "keycons: no goal"
    Tactic.setGoals [main]
    Tactic.evalTactic (← `(tactic| cleap_keys [$lemmas,*]))
    Tactic.setGoals []
  catch _ =>
    s.restore
    match ← g.withContext (keyClash? t []) with
    | some (k, a, a') =>
      throwError "keycons: key {k} is posted twice on one path with payloads{indentExpr a}\nand{indentExpr a'}\nnot shown equal"
    | none => throwError "keycons: no proof by the generated rule"

/-- `#logic_keys f`: the key-consistency proof generated for `f` (step S5.2, C3) and, for a
query, `f.keyCons`; or why there is none. -/
syntax (name := logicKeys) "#logic_keys " ident : command

@[command_elab logicKeys] def elabLogicKeys : CommandElab := fun stx => do
  let lift ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom stx[1] (stx[1].getId ++ `L))
  let q := lift.getPrefix
  let shown := stx[1].getId
  let env ← getEnv
  let msg := match keysExt.getState env |>.find? lift with
    | some t => s!"keys: {t.replacePrefix q shown}"
    | none => s!"no keys: {(noKeysExt.getState env).find? lift |>.getD "not a lifted function"}"
  let qmsg := match keysExt.getState env |>.find? (q ++ `keyCons) with
    | some t => s!"; key consistency: {t.replacePrefix q shown}"
    | none => match (noKeysExt.getState env).find? (q ++ `keyCons) with
      | some why => s!"; no key consistency: {why}"
      | none => ""
  logInfo m!"{shown}: {msg}{qmsg}"

end Cleap.Meta
