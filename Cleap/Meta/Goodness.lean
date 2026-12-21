import Cleap.Meta.Evidence
import Cleap.PreludeProofs
import KicsLean.Capability
import KicsLean.RigidGood
import KicsLean.RigidCond
library_module generator

/-!
# Cleap.Meta.Goodness: generated goodness (step E1, E1.3)

Metaprogram module. doc/TASK-E1.md, E1.3; design with Fable's advice (REPORT-E1).

For a lifted function `f.L` whose result type is connected, the generator proves

  `f.L.good : ∀ args Γ, (hypotheses) → KicsLean.GoodS Γ (f.L args)`

where `GoodS Γ t` (`KicsLean/GoodGeneric.lean`) says that `t` is scoped in `Γ` and its guards
are `GuardOK`: the hypothesis of the search's soundness and completeness theorems (G9, G10).
The hypotheses are, per argument: `GoodS Γ a` for a connected argument; `KSW G Γ k` (good in
every larger scope) for a continuation `k : A → R`, with `G` goodness of `A`, or `True` for
`A = Unit`; nothing for the fuel and the supply.

The proof is syntax-directed (K4), by `cleap_good` over the per-construct lemmas: the generic
ones (`ensure.L_sw`, `choice2_sw`, the supply's IDs in scope), the generated ones of every
connected type (`T.L.ctor_good`, `hole_good`, `unify_good`, `toRef_good`, `ofRef_good`) and
the callees' own `good`. A query `q` (fuel and supply only) also gets

  `q.good : KicsLean.Capability.GoodAtEveryFuel q.L`

through `T.L.toRef_sw` and the reference's `good_iff`; `#logic_capabilities` reports it.

**Scope (this part).** A definition without a match on an argument (a plain lift). Groups
(match sites and recursive units) are reported as unsupported with that reason. A failure is
recorded and leaves everything else in place (K11): a missing goodness proof never removes
`q.R`.
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- Goodness proofs: `f.L ↦ f.L.good`. -/
initialize goodExt : MapExt Name ← registerMapExt `Cleap.Meta.goodExt

/-- Why a lifted function has no goodness proof: display only, the message of the typed record's
final reason (`goodRecordExt`, step P19.3). -/
initialize noGoodExt : MapExt String ← registerMapExt `Cleap.Meta.noGoodExt

/-! ## Typed reasons (steps P19.2, P19.3; Fable's ruling D3) -/

/-- **What the scope-indexed walk can say** (goodness and legality share it, `ScopeWalk`): one
component of each connection's reasons (`GoodReason.scope`, `LegalReason.scope`), never a reason
of its own. -/
inductive ScopeReason where
  /-- It calls `c`, which has no proof of the connection. -/
  | callee (c : Name)
  /-- A type of the statement, in role `role`, has no lemmas of the connection. -/
  | noLemmas (role : TypeRole) (ty : TypeShape)
  /-- The walk found no lemma; `construct` is where it got stuck. -/
  | walk (construct : MonoTac.WalkStuck)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The cause of a walk's reason, for a connection named `what`. -/
def ScopeReason.cause (what : String) : ScopeReason → String
  | .callee _ => ""
  | .noLemmas r t => s!"no {what} lemmas: {r.render} ({t.render})"
  | .walk c => s!"the walk fails at {c.render}"

/-- **Why a goodness proof is missing** (step P19.3). `detail` is display only. -/
inductive GoodReason where
  /-- The walk's reason. -/
  | scope (r : ScopeReason) (detail : String)
  /-- The tactic left goals or metavariables. -/
  | incomplete (detail : String)
  /-- The proof's name is already taken by a declaration of the user's. -/
  | nameTaken (n : Name) (detail : String)
  /-- A resource limit. -/
  | limit (kind : Limit) (detail : String)
  /-- A generator fault. -/
  | fault (kind : Fault) (detail : String)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The tag of goodness's reasons (D2). -/
def goodReasonTag : Name := `cleap.goodReason

/-- The display detail. -/
def GoodReason.detail : GoodReason → String
  | .scope _ d | .incomplete d | .nameTaken _ d | .limit _ d | .fault _ d => d

/-- The reason with its detail set. -/
def GoodReason.withDetail (r : GoodReason) (d : String) : GoodReason :=
  match r with
  | .scope s _ => .scope s d
  | .incomplete _ => .incomplete d
  | .nameTaken n _ => .nameTaken n d
  | .limit k _ => .limit k d
  | .fault k _ => .fault k d

/-- The cause: constructors and names only. -/
def GoodReason.cause : GoodReason → String
  | .scope s _ => s.cause "goodness"
  | .incomplete _ => "the proof incomplete"
  | .nameTaken _ _ => "the proof's name is taken"
  | .limit .heartbeats _ => "a resource limit (heartbeats)"
  | .limit .recDepth _ => "a resource limit (recursion depth)"
  | .fault .injected _ => "a generator fault (injected by a test)"
  | .fault .unexpected _ => "a generator fault"

/-- Goodness's reasons, in the shared machinery (step P19.3). -/
instance : ConnReason GoodReason where
  tag := goodReasonTag
  limit := .limit
  fault := .fault
  walk? c := some (.scope (.walk c) "")
  proof?
    | .incomplete => some (.incomplete "")
    | .nameTaken n => some (.nameTaken n "")
  kind
    | .limit l _ => .limit l
    | .fault f _ => .fault f
    | _ => .ordinary
  withDetail := GoodReason.withDetail
  message := GoodReason.detail
  cause := GoodReason.cause

/-- How each lift's goodness proof was attempted (step P19.3); a bundle's under `f.R`. -/
initialize goodRecordExt : MapExt (ConnRecord ConnForm GoodReason) ←
  registerMapExt `Cleap.Meta.goodRecordExt

/-- A walk's reason as goodness's, tagged onto `msg`. -/
def goodScope (r : ScopeReason) (msg : MessageData) : MessageData :=
  ConnReason.encodeWith (GoodReason.scope r "") msg

/-- The connection of a type whose goodness lemmas were generated. -/
def goodConnection? (env : Environment) (ty : Expr) : Option Connection :=
  match connectionOfLifted env ty with
  | some c => if c.goodLemmas.isEmpty then none else some c
  | none => none

/-- `ty` is a pair of types with goodness lemmas, and the product table's scope predicate exists
(step P2.2, `Cleap.Std.Prod`). -/
def isGoodPair (env : Environment) (ty : Expr) : Bool :=
  ty.isAppOfArity `Prod.L 2 && env.contains `Prod.L.SW &&
    (goodConnection? env ty.appFn!.appArg!).isSome && (goodConnection? env ty.appArg!).isSome

/-- A type whose values get a goodness hypothesis `GoodS Γ x`: a connected type, or a pair of
them. -/
def isGoodType (env : Environment) (ty : Expr) : Bool :=
  (goodConnection? env ty).isSome || isGoodPair env ty

/-- The scope predicate of a scrutinee `x : ty` with `GuardOK` guards: `T.L.SW GuardOK Γ x` for a
connected type, `Prod.L.SW GuardOK Γ x` for a pair (step P2.2). -/
def scrutSW (env : Environment) (ty Γ x : Expr) : MetaM Expr := do
  if isGoodPair env ty then
    return ← mkAppM `Prod.L.SW #[mkConst ``KicsLean.GuardOK, Γ, x]
  let some c := goodConnection? env ty
    | throwError (goodScope (.noLemmas .scrutinee (TypeShape.of ty))
        m!"goodness: scrutinee type `{ty}` has no goodness lemmas")
  return mkApp3 (mkConst (c.toRef.getPrefix ++ `SW)) (mkConst ``KicsLean.GuardOK) Γ x

/-- `GoodS Γ t`. -/
def goodSExpr (Γ t : Expr) : MetaM Expr := do
  mkAppOptM ``KicsLean.GoodS #[none, none, none, Γ, t]

/-- Whether `ty` is a fuel, a supply or `Unit`: an argument that needs no hypothesis. -/
def isPlainArg (ty : Expr) : Bool :=
  ty.isConstOf ``KicsLean.Supply || ty.isConstOf ``Nat || ty.isConstOf ``PUnit ||
    ty.isConstOf ``Unit

/-- `ty` with `Supply` kept (it is an abbreviation) and anything else in weak head form. -/
def normArgTy (ty : Expr) : MetaM Expr := do
  let ty ← instantiateMVars ty
  if ty.isConstOf ``KicsLean.Supply then pure ty else whnf ty

/-! ## The walk, parametrised (step S5.1, C2)

Goodness and legality (`Cleap.Meta.Legal`) are proved the same way: one hypothesis per argument,
continuations good (legal) in every larger scope, match sites by induction on the scrutinee's
predicate, fuel wrappers by induction on the fuel. `ScopeWalk` is what differs. -/

/-- What a scope-indexed walk proves (goodness, legality). -/
structure ScopeWalk where
  /-- In messages: "goodness", "legality". -/
  what : String
  /-- The proof's suffix: `good`, `legal`. -/
  suffix : Name
  /-- A typing context bound before the scope (legality: `S : TypingCtx`). -/
  hasCtx : Bool
  /-- The predicate of a term in scope `Γ` (with the context, if any). -/
  pred : Option Expr → Expr → Expr → MetaM Expr
  /-- Whether values of `ty` get a hypothesis. -/
  isType : Environment → Expr → Bool
  /-- Whether `ty` can be a continuation's result type. -/
  isResult : Environment → Expr → Bool
  /-- The scrutinee's predicate, for the induction of a match site. -/
  scrut : Environment → Option Expr → Expr → Expr → Expr → MetaM Expr
  /-- The lemmas the walker may use, before the callees'. -/
  lemmas : Environment → Array Ident
  /-- The walker on the given lemmas. -/
  close : Array Ident → CommandElabM (TSyntax `tactic)
  /-- Proofs: `f.L ↦ f.L.<suffix>`. -/
  ext : MapExt Name
  /-- Why a lifted function has none. -/
  noExt : MapExt String
  /-- A walk's reason, tagged onto a message as the connection's (step P19.2). -/
  tagScope : ScopeReason → MessageData → MessageData

/-- Binds the walk's typing context, if it has one. -/
def ScopeWalk.withCtx {α : Type} (W : ScopeWalk) (k : Option Expr → MetaM α) : MetaM α :=
  if W.hasCtx then withLocalDeclD `S (mkConst ``KicsLean.TypingCtx) fun S => k (some S)
  else k none

/-- The hypothesis of an argument `x` in `Γ`, or `none` when it needs none: the predicate for a
connected argument; for a continuation `x : A₁ → … → Aₙ → R`,
`∀ Γ', Scope.Sub Γ Γ' → ∀ a₁, (P₁) → … → P Γ' (x a₁ … aₙ)`, in every larger scope (narrowing
extends the scope), with `Pᵢ` the predicate of `aᵢ` (none for a `Unit`). Fails with a message
for a type outside the walk. -/
def argPred (W : ScopeWalk) (env : Environment) (S? : Option Expr) (Γ x : Expr) :
    MetaM (Option Expr) := do
  let ty ← normArgTy (← inferType x)
  if isPlainArg ty then return none
  if W.isType env ty then return some (← W.pred S? Γ x)
  unless ty.isForall do
    throwError (W.tagScope (.noLemmas .arg (TypeShape.of ty)) m!"{W.what}: type `{ty}` has no {W.what} lemmas")
  forallTelescopeReducing ty fun as r => do
    let r ← whnf r
    unless W.isResult env r do
      throwError (W.tagScope (.noLemmas .contResult (TypeShape.of r))
        m!"{W.what}: continuation result type `{r}` has no {W.what} lemmas")
    withLocalDeclD `Γ' (mkConst ``KicsLean.Scope) fun Γ' => do
      withLocalDeclD `hΓ (← mkAppM ``KicsLean.Scope.Sub #[Γ, Γ']) fun hΓ => do
        let rec go (i : Nat) (bs : Array Expr) : MetaM Expr := do
          if h : i < as.size then
            let a := as[i]
            let aty ← normArgTy (← inferType a)
            if isPlainArg aty then go (i + 1) bs
            else if W.isType env aty then
              withLocalDeclD (Name.mkSimple s!"ha{i}") (← W.pred S? Γ' a) fun ha =>
                go (i + 1) (bs.push ha)
            else throwError (W.tagScope (.noLemmas .contArg (TypeShape.of aty))
              m!"{W.what}: continuation argument type `{aty}` has no {W.what} lemmas")
          else
            -- Binder order: `Γ'`, `hΓ`, the arguments, then their hypotheses.
            mkForallFVars (#[Γ', hΓ] ++ as ++ bs) (← W.pred S? Γ' (mkAppN x as))
        termination_by as.size - i
        some <$> go 0 #[]

/-- Binds a hypothesis in `Γ` for each of `xs` that needs one, and calls `k` with them in
order. -/
def withPredHyps {α : Type} (W : ScopeWalk) (env : Environment) (S? : Option Expr) (Γ : Expr)
    (xs : Array Expr) (k : Array Expr → MetaM α) (pre : String := "h") : MetaM α :=
  let rec go (i : Nat) (hs : Array Expr) : MetaM α := do
    if h : i < xs.size then
      match ← argPred W env S? Γ xs[i] with
      | some hty => withLocalDeclD (Name.mkSimple s!"{pre}{i}") hty fun hx => go (i + 1) (hs.push hx)
      | none => go (i + 1) hs
    else k hs
  termination_by xs.size - i
  go 0 #[]

/-- The statement of `f : ty`: `∀ args (S) Γ, hyps → P (S) Γ (f args)`. -/
def predStmt (W : ScopeWalk) (env : Environment) (f ty : Expr) : MetaM Expr :=
  forallTelescopeReducing ty fun xs res => do
    let res ← whnf res
    unless W.isResult env res do
      throwError (W.tagScope (.noLemmas .result (TypeShape.of res))
        m!"{W.what}: result type `{res}` has no {W.what} lemmas")
    W.withCtx fun S? =>
      withLocalDeclD `Γ (mkConst ``KicsLean.Scope) fun Γ =>
        withPredHyps W env S? Γ xs fun hs => do
          mkForallFVars (xs ++ S?.toArray ++ #[Γ] ++ hs) (← W.pred S? Γ (mkAppN f xs))

/-- The lifted functions that `n`'s value calls (its own units `own` excepted). Fails, naming
one, when a callee has no proof. -/
def predCallees (W : ScopeWalk) (env : Environment) (n : Name) (own : Array Name := #[]) :
    MetaM (Array Name) := do
  let some ci := env.find? n | return #[]
  let some v := ci.value? | return #[]
  let lifts := (liftedFunExt.getState env).toList.map (·.2.lift)
  let isLift (c : Name) := lifts.contains c || (findIn monoExt env c).isSome ||
    (findIn noEvidenceExt env c).isSome || (findIn W.ext env c).isSome ||
    (findIn W.noExt env c).isSome
  let called := v.getUsedConstants.filter fun c => isLift c && !own.contains c
  let mut out := #[]
  for c in called do
    match findIn W.ext env c with
    | some g => out := out.push g
    | none => throwError (W.tagScope (.callee c) m!"it calls `{c}`, which has no {W.what} proof")
  return out

/-- Distinct identifiers for the first `max` binders of `stmt`, the reserved `MonoTac.introName i`
(step P19.4, D15: the name carries the binder's position, so a reason names it by identity): the
binders' own names can repeat or be inaccessible, and `intro` only needs names. -/
def freshIdents (stmt : Expr) (max : Nat := 1000000) : Array Ident :=
  (List.range (binderIdents stmt max).size).toArray.map fun i => mkIdent (MonoTac.introName i)

/-- The proof of a plain lift `f.L` (no match on an argument), `f.L.<suffix>`. -/
def predPlain (W : ScopeWalk) (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let callees ← liftTermElabM <| predCallees W env lift
  let lemmas := W.lemmas env ++ callees.map mkCIdent
  let close ← W.close lemmas
  let fc ← liftTermElabM <| mkConstWithLevelParams lift
  let ty ← liftTermElabM <| inferType fc
  let stmt ← liftTermElabM <| predStmt W env fc ty
  let names := freshIdents stmt
  let unf ← liftUnfold env lift
  liftTermElabM <| addTheorem (lift ++ W.suffix) stmt
    (← `(Parser.Tactic.tacticSeq| intro $names*; simp only [$unf,*]; $close:tactic))
  modifyEnv fun env => W.ext.addEntry env (lift, lift ++ W.suffix)
  recordGeneratedProofs #[lift ++ W.suffix]

/-- The proofs of a group of units `units` (each with `u.G` and `u.L`), as `evidenceGroup` does
monotonicity: (1) all bodies at once by induction on the scrutinee's predicate, with the
continuations' hypotheses after it, since the scope grows under a choice; (2) the projections
`u.G.<suffix>`; (3) the fuel wrappers by induction on the fuel; (4) `u.L.<suffix>`. -/
def predGroup (W : ScopeWalk) (units : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let m := units.size
  let gNames := units.map (· ++ `G)
  let lNames := units.map (· ++ `L)
  let mut callees : Array Name := #[]
  for g in gNames do callees := callees ++ (← liftTermElabM <| predCallees W env g lNames)
  let lemmas := W.lemmas env ++ callees.map mkCIdent
  let close ← W.close lemmas
  let gIds := gNames.map mkCIdent
  let g0 ← liftTermElabM <| mkConstWithLevelParams gNames[0]!
  let nCtx := if W.hasCtx then 1 else 0
  -- 1. The bodies.
  let (groupStmt, nCommon) ← liftTermElabM do
    forallTelescopeReducing (← inferType g0) fun xs _ => do
      let nCommon := m + 1
      unless nCommon < xs.size do throwError "unexpected unit shape"
      let common := xs[:nCommon].toArray
      let scrTy ← whnf (← inferType xs.back!)
      W.withCtx fun S? =>
      withLocalDeclD `Γ (mkConst ``KicsLean.Scope) fun Γ => withLocalDeclD `x scrTy fun x => do
        withLocalDeclD `hx (← W.scrut env S? scrTy Γ x) fun hx => do
          withPredHyps W (pre := "hc") env S? Γ common fun chs => do
            let conj ← gNames.mapM fun g => do
              let gc ← mkConstWithLevelParams g
              let tyj ← instantiateForall (← inferType gc) common
              forallTelescopeReducing tyj fun ps _ => do
                let params := ps.pop
                withPredHyps W (pre := "hp") env S? Γ params fun phs => do
                  mkForallFVars (params ++ phs) (← W.pred S? Γ (mkAppN gc (common ++ params ++ #[x])))
            return (← mkForallFVars (common ++ S?.toArray ++ #[Γ, x, hx] ++ chs) (mkAnds conj.toList),
              nCommon)
  let unfoldG ← unfoldTac gIds
  let groupName := units[0]! ++ W.suffix.appendBefore "G_" |>.appendAfter "_all"
  let names := freshIdents groupStmt (nCommon + nCtx + 3)
  let hxId := names.back!
  liftTermElabM <| addTheorem groupName groupStmt (← `(Parser.Tactic.tacticSeq|
    intro $names*
    induction $hxId:ident <;> cleap_carry 0 <;> cleap_split_ands <;> $unfoldG:tactic <;> and_intros <;>
      cleap_carry 1 <;> $close:tactic))
  let mut proofs := #[groupName]
  -- 2. The projections `u.G.<suffix>`: common values, `(S) Γ x hx`, common hypotheses, then the
  -- unit's parameters and theirs, in the order of the group statement.
  for j in [:m] do
    let gc ← liftTermElabM <| mkConstWithLevelParams gNames[j]!
    let stmt ← liftTermElabM do
      forallTelescopeReducing (← inferType gc) fun xs _ => do
        let common := xs[:nCommon].toArray
        let params := xs[nCommon:xs.size - 1].toArray
        let x := xs.back!
        let scrTy ← whnf (← inferType x)
        W.withCtx fun S? =>
        withLocalDeclD `Γ (mkConst ``KicsLean.Scope) fun Γ => do
          withLocalDeclD `hx (← W.scrut env S? scrTy Γ x) fun hx => do
            withPredHyps W (pre := "hc") env S? Γ common fun chs =>
              withPredHyps W (pre := "hp") env S? Γ params fun phs => do
              mkForallFVars (common ++ S?.toArray ++ #[Γ, x, hx] ++ chs ++ params ++ phs)
                (← W.pred S? Γ (mkAppN gc xs))
    let ns := freshIdents stmt
    -- The group conclusion's `j`-th conjunct takes the parameters and their hypotheses.
    let headCount := (← liftTermElabM do
      forallTelescopeReducing groupStmt fun ys _ => pure ys.size)
    let headNs := ns[:headCount].toArray
    let restNs := ns[headCount:].toArray
    let app ← `($(mkCIdent groupName) $(headNs.map (⟨·.raw⟩))*)
    let pr ← projTerm app j m
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addTheorem (gNames[j]! ++ W.suffix) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (gNames[j]! ++ W.suffix)
  -- 3. The fuel wrappers, by induction on the fuel.
  let gProofs := gNames.map fun g => mkCIdent (g ++ W.suffix)
  let closeL ← W.close (lemmas ++ gProofs)
  let lIds := lNames.map mkCIdent
  let lStmt ← liftTermElabM do
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let conj ← lNames.mapM fun l => do
        let lc ← mkConstWithLevelParams l
        let rest ← instantiateForall (← inferType lc) #[n]
        -- `predStmt` of `l n`, a function of the remaining arguments.
        predStmt W env (mkApp lc n) rest
      mkForallFVars #[n] (mkAnds conj.toList)
  let unfoldL ← unfoldTac lIds
  let lName := units[0]! ++ W.suffix.appendBefore "L_" |>.appendAfter "_all"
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
  -- 4. The projections `u.L.<suffix>`, in `predStmt`'s order.
  for j in [:m] do
    let lc ← liftTermElabM <| mkConstWithLevelParams lNames[j]!
    let stmt ← liftTermElabM do predStmt W env lc (← inferType lc)
    let ns := freshIdents stmt
    let pr ← projTerm (← `($(mkCIdent lName) $(ns[0]!))) j m
    let restNs := ns[1:].toArray
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addTheorem (lNames[j]! ++ W.suffix) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (lNames[j]! ++ W.suffix)
  recordGeneratedProofs proofs
  for l in lNames do
    modifyEnv fun env => W.ext.addEntry env (l, l ++ W.suffix)

/-! ## Goodness -/

/-- The lemmas `cleap_good` may use: the generic ones and every connected type's. -/
def goodLemmaIdents0 (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[
    mkCIdent ``KicsLean.ensure.L_sw, mkCIdent ``Cleap.choice2_sw, mkCIdent ``Cleap.idAt_inScope,
    mkCIdent ``KicsLean.supply_inScope, mkCIdent ``KicsLean.GoodS.fail,
    mkCIdent ``KicsLean.GoodS.cut, mkCIdent ``KicsLean.GoodS.choice,
    mkCIdent ``KicsLean.GoodS.guard, mkCIdent ``KicsLean.rigid1_good',
    mkCIdent ``KicsLean.rigid2_good', mkCIdent ``KicsLean.rigidDec_good',
    mkCIdent ``KicsLean.rigidDec2_good', mkCIdent ``KicsLean.rigidCond2a_good',
    mkCIdent ``KicsLean.rigidCond2b_good', mkCIdent ``KicsLean.embed_good',
    -- `atom!` (step C3d; Codex on PR 72): the atom, then its literal operand list.
    mkCIdent ``KicsLean.linAtom_sw, mkCIdent ``KicsLean.OpsGoodS.nil,
    mkCIdent ``KicsLean.OpsGoodS.cons, mkCIdent ``KicsLean.OpsGoodS.hole]
  for (_, c) in (connectionExt.getState env).toList do
    out := out ++ c.goodLemmas.map mkCIdent
  -- The product table's (step P2.2).
  for n in [`Prod.L.mk_good, `Prod.L.hole_good, `Prod.L.narrow_good,
      -- The open projections in a result (step G8.1).
      `Prod.L.fstO_hole_good, `Prod.L.sndO_hole_good] do
    if env.contains n then out := out.push (mkCIdent n)
  return out

/-- Goodness as a walk. -/
def goodWalk : ScopeWalk where
  what := "goodness"
  suffix := `good
  hasCtx := false
  pred _ Γ t := goodSExpr Γ t
  isType := isGoodType
  -- A pair result (step P10.3, J6): `Prod.L.SW GuardOK Γ`, by the same walk with `Prod.L.mk_good`.
  isResult env ty := (goodConnection? env ty).isSome || isGoodPair env ty
  scrut env _ ty Γ x := scrutSW env ty Γ x
  lemmas := goodLemmaIdents0
  close ls := `(tactic| cleap_good [$ls,*])
  ext := goodExt
  noExt := noGoodExt
  tagScope := goodScope

/-- The goodness of an argument (see `argPred`). -/
def argGood (env : Environment) (Γ x : Expr) : MetaM (Option Expr) := argPred goodWalk env none Γ x

/-- The goodness statement of `f : ty`: `∀ args Γ, hyps → GoodS Γ (f args)`. -/
def goodStmt (env : Environment) (f ty : Expr) : MetaM Expr := predStmt goodWalk env f ty

/-- The lifted functions that `n`'s value calls, with their goodness proofs. -/
def goodCallees (env : Environment) (n : Name) (own : Array Name := #[]) : MetaM (Array Name) :=
  predCallees goodWalk env n own

/-- The lemmas `cleap_good` may use: the generic ones, every connected type's, the callees'. -/
def goodLemmaIdents (env : Environment) (callees : Array Name) : Array Ident :=
  goodLemmaIdents0 env ++ callees.map mkCIdent

/-- Goodness of a plain lift `f.L` (no match on an argument), and `q.good` for a query. -/
def goodPlain (lift : Name) : CommandElabM Unit := do
  predPlain goodWalk lift
  let env ← getEnv
  let fc ← liftTermElabM <| mkConstWithLevelParams lift
  let ty ← liftTermElabM <| inferType fc
  -- A query: fuel, a supply, nothing else.
  let (isQuery, res) ← liftTermElabM <| forallTelescopeReducing ty fun xs res => do
    let tys : Array Expr ← xs.mapM fun x => inferType x
    return (tys.size == 2 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply,
      ← whnf res)
  if isQuery && isGoodPair env res && !env.contains `Cleap.Std.ProdGen.good_of_sw then
    -- The product owner's generator facts (`Cleap.Std.ProdGen`) are not imported: the walk's
    -- lemma stands alone, as before step P10.
    return
  if isQuery && isGoodPair env res then
    -- A pair result (step P10.3, J6): the owner's goodness at the empty scope from the walk's
    -- `Prod.L.SW GuardOK []`, through each field type's `toRef_sw` and `good_iff`.
    let some ca := goodConnection? env res.appFn!.appArg! | throwError "goodness: no connection for the left field of `{res}`"
    let some cb := goodConnection? env res.appArg! | throwError "goodness: no connection for the right field of `{res}`"
    let base := lift.getPrefix
    -- Each field: `GoodS Γ x → Simulates.Good Γ x` from the type's `toRef_sw` and its reference
    -- type's `good_iff`, the two lemmas the scalar case composes at the empty scope.
    let field (c : Connection) : CommandElabM Term :=
      `(fun h => $(mkCIdent (c.ref ++ `good_iff)).2 ($(mkCIdent (c.toRef.getPrefix ++ `toRef_sw)) h))
    atRoot <| elabCommand (← `(command|
      theorem $(mkIdent (base ++ `good)):ident :
          KicsLean.Capability.GoodAtEveryFuel $(mkCIdent lift) :=
        fun n => $(mkCIdent `Cleap.Std.ProdGen.good_of_sw) $(← field ca) $(← field cb)
          ($(mkCIdent (lift ++ `good)) n KicsLean.Supply.root [])))
    recordGeneratedProofs #[base ++ `good]
  else if isQuery then
    let some c := goodConnection? env res | throwError "goodness: no connection for `{res}`"
    let base := lift.getPrefix
    let toRefSW := mkCIdent (c.toRef.getPrefix ++ `toRef_sw)
    let goodIff := mkCIdent (c.ref ++ `good_iff)
    -- Step B7 (Y4): `GoodAtEveryFuel` is stated at `Simulates.Good []`; the type's stated bridge
    -- (`T.L.good_untyped`, `Cleap.Meta.Connect`) carries the untyped goodness proved here.
    let bridge := mkCIdent (c.toRef.getPrefix ++ `good_untyped)
    atRoot <| elabCommand (← `(command|
      theorem $(mkIdent (base ++ `good)):ident :
          KicsLean.Capability.GoodAtEveryFuel $(mkCIdent lift) :=
        fun n => ($bridge _).2 (($goodIff).2 ($toRefSW ($(mkCIdent (lift ++ `good)) n KicsLean.Supply.root [])))))
    recordGeneratedProofs #[base ++ `good]

/-- Goodness of the bundle `f.R` of a definition with parameters (TASK-E1, E1.4), when
`emitParamBundle` made one and `f.L.good` exists:
`f.R.good : ∀ a₁ …, KicsLean.Capability.GoodAtEveryFuel (f.R a₁ …).run`, from `f.L.good` at
the root scope with embedded (hence good) arguments. -/
def goodParamBundle (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let base := lift.getPrefix
  let some (.defnInfo rInfo) := env.find? (base ++ `R) | return
  unless (findIn goodExt env lift).isSome do return
  -- Step P19.3: a declaration that merely has the name `f.R` is not the generated bundle.
  unless (generatedProofExt.getState env).contains (base ++ `R) do
    throwProofFailure (.nameTaken (base ++ `R))
      m!"`{base ++ `R}` is not the generated bundle (a declaration of the user's has its name)"
  if env.contains (base ++ `R ++ `good) then
    throwProofFailure (.nameTaken (base ++ `R ++ `good)) m!"`{base ++ `R ++ `good}` has already been declared"
  let arity ← liftTermElabM <| forallTelescopeReducing rInfo.type fun xs _ => pure xs.size
  if arity == 0 then return
  let res ← liftTermElabM do
    forallTelescopeReducing (← inferType (← mkConstWithLevelParams lift)) fun _ res => whnf res
  let some c := goodConnection? env res | return
  let toRefSW := mkCIdent (c.toRef.getPrefix ++ `toRef_sw)
  let goodIff := mkCIdent (c.ref ++ `good_iff)
  let bridge := mkCIdent (c.toRef.getPrefix ++ `good_untyped)
  let as := (List.range arity).toArray.map fun i => mkIdent (Name.mkSimple s!"a{i}")
  let embs ← as.mapM fun a => `(KicsLean.embed $a)
  let hyps ← as.mapM fun a => `(KicsLean.embed_good' $a)
  atRoot <| elabCommand (← `(command|
    theorem $(mkIdent (base ++ `R ++ `good)):ident :
        ∀ $as*, KicsLean.Capability.GoodAtEveryFuel ($(mkCIdent (base ++ `R)) $as*).run :=
      fun $as* n => ($bridge _).2 (($goodIff).2 ($toRefSW
        ($(mkCIdent (lift ++ `good)) n KicsLean.Supply.root $embs* [] $hyps*)))))
  recordGeneratedProofs #[base ++ `R ++ `good]

/-- Goodness of a group of match-site units (see `predGroup`). -/
def goodGroup (units : Array Name) : CommandElabM Unit := predGroup goodWalk units

/-- Tries to emit goodness for a lifted group (as `emitEvidence`, which runs first). A failure
is recorded for every unit and changes nothing else (K11). -/
def emitGoodness (units : Array Name) (plain : Option Name) (lifts : Array Name) :
    CommandElabM Unit := do
  let commit (names : List Name) (r : ConnRecord ConnForm GoodReason) : CommandElabM Unit :=
    for p in names do
      modifyEnv fun env => goodRecordExt.addEntry env (p, r)
      if let some why := r.final then
        modifyEnv fun env => noGoodExt.addEntry env (p, ConnReason.message why)
  -- One unit of partial work (doc/TASK-E8.md H3): a failure is undone and its reason recorded,
  -- typed (step P19.3).
  -- The injection label (step P19, T6): `f.L.good`, or the group's first unit's `u.good`.
  let label := match plain with | some l => l ++ `good | none => units[0]! ++ `good
  let why? : Option GoodReason ← attemptTyped label
    (match plain with
      | some l => goodPlain l
      | none => goodGroup units)
  commit (lifts ++ units.map (· ++ `L)).toList.eraseDups
    (.single (if plain.isSome then .plain else .group) why?)
  -- Bundles of definitions with parameters (E1.4); a failure leaves the rest in place. Kept,
  -- under the bundle's name, for `#logic_capabilities` (Codex on PR 50).
  for l in lifts do
    let why? : Option GoodReason ← attemptTyped .anonymous (goodParamBundle l)
    if why?.isSome then commit [l.getPrefix ++ `R] (.single .bundle why?)

end Cleap.Meta
