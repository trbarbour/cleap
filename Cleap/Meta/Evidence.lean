import Cleap.Meta.Body
import Cleap.Meta.Connect
import KicsLean.RigidCond
import Cleap.PreludeProofs
import Cleap.Meta.MonoTac
import Cleap.Meta.Reason
library_module generator

/-!
# Cleap.Meta.Evidence: generated refinement evidence (TASK-3i I3, decisions J2 and J7)

Metaprogram module (exempt from the text check by name).

After a group is lifted, the generator tries to prove that every generated function is
**monotone**: in the fuel, and in each argument for the approximation order. The search's early
stop (C5) and completeness (E2) need this of a program (`KicsLean.Refining`).

**Statements** are built from the generated declarations' types (`monoStmt`): for each binder,
a supply is shared by both sides, a fuel gets `lvl ≤ lvl'`, a value of a connected lifted type
gets `a ⊑ a'` (its native `Approx`, J1), and a continuation gets the monotonicity statement of
the pair `k`, `k'`. The conclusion is `f args ⊑ f args'`.

**Proofs** follow the generated shape (J2 (d)):

* the units of a group (`u.G`) are mutually recursive at one level, so one theorem proves all
  of them at once by induction on the scrutinee's `Approx`, with one conjunct per unit; each
  case unfolds the units and closes with `cleap_mono` (E1.2: one lemma per head symbol) over the constructor congruences, the
  `narrow`, `=:=`, `&>` and `toRef`/`ofRef` lemmas, the lemmas of the lifted functions called,
  and the hypotheses; `u.G_mono` are its projections;
* the fuel wrappers (`u.L`) by induction on the fuel, from `u.G_mono`; `u.L_mono` are the
  projections;
* a definition without a match (`f.L lvl [s] args := body`) by unfolding and `cleap_mono`.

Every group of a definition is attempted, callees first: its match sites (`f.Mk`), innermost
first, then its main group or plain lift (E1.1).

A parameterless definition with a supply, such as a query, also gets the **bundle**
`f.R : KicsLean.Refining T.L := ⟨f.L, f.L_mono …⟩` (J7: the run is a plain definition, the
refinement a separate theorem, the bundle recorded for rule P).

**Scope.** Evidence is attempted only when every binder and result type of the group is a
supply, a fuel, a connected lifted type or a continuation over those, and every lifted
function called has evidence. Anything else gets no evidence: the group keeps its lifted code,
so only `searchAt` accepts it (H4), and the reason is recorded, not logged, so that lifting
prints nothing new (`#logic_evidence f.L` shows it). A proof that fails is handled the same
way; across the test suite none does: every group without evidence is out of scope.
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- Splits every conjunction among the hypotheses, also one under `∀` (by `forall_and`), a
bounded number of times: the induction hypotheses of a group's units come as conjunctions. -/
elab "cleap_split_ands" : tactic => Tactic.withMainContext do
  for i in [0:64] do
    let goal ← Tactic.getMainGoal
    let found ← goal.withContext do
      (← getLCtx).findDeclM? fun d => do
        if d.isImplementationDetail then return none
        let ty ← instantiateMVars d.type
        if ty.isAppOfArity ``And 2 then return some (d.fvarId, false)
        if !ty.isForall then return none
        let under ← forallTelescopeReducing ty fun _ b => pure (b.isAppOfArity ``And 2)
        return if under then some (d.fvarId, true) else none
    let some (fv, underForall) := found | return
    -- By identity and not by name: a hypothesis can be shadowed by one of the same name.
    let name := Name.mkSimple s!"_cleap_split_{i}"
    Tactic.replaceMainGoal [← goal.rename fv name]
    if underForall then
      Tactic.evalTactic (← `(tactic| simp only [forall_and] at $(mkIdent name):ident))
    let goal ← Tactic.getMainGoal
    let some d := (← goal.getDecl).lctx.findFromUserName? name | return
    let subgoals ← goal.cases d.fvarId
    Tactic.replaceMainGoal (subgoals.toList.map (·.mvarId))

/-- Monotonicity lemmas of lifted functions: `f.L ↦ f.L_mono`. -/
initialize monoExt : MapExt Name ← registerMapExt `Cleap.Meta.monoExt

/-- Why a group got no evidence, by lifted function (for `#logic_evidence`): display only, the
message of the typed record's final reason (`monoRecordExt`, step P19.2). -/
initialize noEvidenceExt : MapExt String ← registerMapExt `Cleap.Meta.noEvidenceExt

/-! ## Typed reasons (step P19.2, doc/TASK-P19.md R2) -/

/-- **Why a monotonicity proof is missing** (step P19.2), constructed where the failure happens.
`detail` is the message as Lean rendered it at the catch site: display only, no check reads it. -/
inductive MonoReason where
  /-- It calls `c`, which has no monotonicity proof. -/
  | callee (c : Name) (detail : String)
  /-- A type of the statement (in role `role`) is not connected to the runtime. -/
  | notConnected (role : TypeRole) (ty : TypeShape) (detail : String)
  /-- A pair (in role `role`) whose fields are not both connected: the product owner's order covers
  pairs of connected types. -/
  | pairUnconnected (role : TypeRole) (detail : String)
  /-- The walk found no lemma; `construct` is where it got stuck. -/
  | walk (construct : MonoTac.WalkStuck) (detail : String)
  /-- The tactic left goals or metavariables. -/
  | incomplete (detail : String)
  /-- The proof's name is already taken by a declaration of the user's. -/
  | nameTaken (n : Name) (detail : String)
  /-- A resource limit. -/
  | limit (kind : Limit) (detail : String)
  /-- A generator fault. -/
  | fault (kind : Fault) (detail : String)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The tag of monotonicity's reasons (D2). -/
def monoReasonTag : Name := `cleap.monoReason

/-- The display detail. -/
def MonoReason.detail : MonoReason → String
  | .callee _ d | .notConnected _ _ d | .pairUnconnected _ d | .walk _ d
  | .incomplete d | .nameTaken _ d | .limit _ d | .fault _ d => d

/-- The reason with its detail set. -/
def MonoReason.withDetail (r : MonoReason) (d : String) : MonoReason :=
  match r with
  | .callee c _ => .callee c d
  | .notConnected r t _ => .notConnected r t d
  | .pairUnconnected r _ => .pairUnconnected r d
  | .walk c _ => .walk c d
  | .incomplete _ => .incomplete d
  | .nameTaken n _ => .nameTaken n d
  | .limit k _ => .limit k d
  | .fault k _ => .fault k d

/-- The cause: constructors and names only. -/
def MonoReason.cause : MonoReason → String
  | .callee _ _ => ""
  | .notConnected r t _ => s!"not connected: {r.render} ({t.render})"
  | .pairUnconnected r _ => s!"a pair whose fields are not both connected: {r.render}"
  | .walk c _ => s!"the walk fails at {c.render}"
  | .incomplete _ => "the proof incomplete"
  | .nameTaken _ _ => "the proof's name is taken"
  | .limit .heartbeats _ => "a resource limit (heartbeats)"
  | .limit .recDepth _ => "a resource limit (recursion depth)"
  | .fault .injected _ => "a generator fault (injected by a test)"
  | .fault .unexpected _ => "a generator fault"

/-- Monotonicity's reasons, in the shared machinery (step P19.2). -/
instance : ConnReason MonoReason where
  tag := monoReasonTag
  limit := .limit
  fault := .fault
  walk? c := some (.walk c "")
  proof?
    | .incomplete => some (.incomplete "")
    | .nameTaken n => some (.nameTaken n "")
  kind
    | .limit l _ => .limit l
    | .fault f _ => .fault f
    | _ => .ordinary
  withDetail := MonoReason.withDetail
  message := MonoReason.detail
  cause := MonoReason.cause

/-- How each lift's monotonicity proof was attempted (step P19.2). -/
initialize monoRecordExt : MapExt (ConnRecord ConnForm MonoReason) ←
  registerMapExt `Cleap.Meta.monoRecordExt

/-- The connection of a lifted type `T.L`, if it is connected. -/
def connectionOfLifted (env : Environment) (ty : Expr) : Option Connection :=
  match ty.consumeMData with
  | .const L [] => match L with
    | .str t "L" => findIn connectionExt env t
    | _ => none
  | _ => none

/-- `ty` is a pair of connected types, and the product owner's order exists (step P3.1,
`Cleap.Std.Prod`): a pair is ordered as a scrutinee, an argument, a continuation argument and, since step P10.3,
a query's result (J6). -/
def isOrderedPair (env : Environment) (ty : Expr) : Bool :=
  ty.isAppOfArity `Prod.L 2 && env.contains `Prod.L.Approx &&
    (connectionOfLifted env ty.appFn!.appArg!).isSome && (connectionOfLifted env ty.appArg!).isSome

/-- `ApproxOrder.le a b`. -/
def leExpr (a b : Expr) : MetaM Expr := mkAppM ``KicsLean.ApproxOrder.le #[a, b]

mutual

/-- Binds the arguments of a monotonicity statement for binder types `tys` (see the module
doc) and calls `k` with the left arguments, the right arguments and every bound variable. Fails
with a message for a type outside the scope. -/
partial def withMonoArgs {α : Type} [Inhabited α] (env : Environment) (tys : List Expr) (idx : Nat)
    (k : Array Expr → Array Expr → Array Expr → MetaM α) (nested : Bool := false) : MetaM α := do
  let role : TypeRole := if nested then .contArg else .arg
  match tys with
  | [] => k #[] #[] #[]
  | ty :: rest =>
    -- `Supply` is an abbreviation (`List Nat`): test for it before unfolding.
    let ty ← instantiateMVars ty
    let ty ← if ty.isConstOf ``KicsLean.Supply then pure ty else whnf ty
    let a := Name.mkSimple s!"a{idx}"
    let a' := Name.mkSimple s!"a{idx}'"
    let h := Name.mkSimple s!"h{idx}"
    if ty.isConstOf ``KicsLean.Supply || ty.isConstOf ``PUnit || ty.isConstOf ``Unit then
      -- A supply, or the `Unit` argument of a suspended continuation (`Unit → T.L`, which
      -- every generated case function takes, TASK-E1, E1.1): one value, shared by both sides.
      withLocalDeclD a ty fun x => do
        withMonoArgs env rest (idx + 1) (nested := nested) fun ls rs bs =>
          k (#[x] ++ ls) (#[x] ++ rs) (#[x] ++ bs)
    else if ty.isConstOf ``Nat then
      withLocalDeclD a ty fun x => withLocalDeclD a' ty fun x' => do
        withLocalDeclD h (← mkAppM ``LE.le #[x, x']) fun hx =>
          withMonoArgs env rest (idx + 1) (nested := nested) fun ls rs bs =>
            k (#[x] ++ ls) (#[x'] ++ rs) (#[x, x', hx] ++ bs)
    else if ty.isForall then
      withLocalDeclD a ty fun x => withLocalDeclD a' ty fun x' => do
        let hty ← monoStmt env x x' ty (nested := true)
        withLocalDeclD h hty fun hx =>
          withMonoArgs env rest (idx + 1) (nested := nested) fun ls rs bs =>
            k (#[x] ++ ls) (#[x'] ++ rs) (#[x, x', hx] ++ bs)
    else if (connectionOfLifted env ty).isSome || isOrderedPair env ty then
      withLocalDeclD a ty fun x => withLocalDeclD a' ty fun x' => do
        withLocalDeclD h (← leExpr x x') fun hx =>
          withMonoArgs env rest (idx + 1) (nested := nested) fun ls rs bs =>
            k (#[x] ++ ls) (#[x'] ++ rs) (#[x, x', hx] ++ bs)
    else if ty.isAppOf `Prod.L then
      throwError (ConnReason.encodeWith (MonoReason.pairUnconnected role "")
        m!"type `{ty}` is a pair whose fields are not both connected: the product owner's order covers pairs of connected types (doc/TASK-P3.md P3.1)")
    else
      throwError (ConnReason.encodeWith (MonoReason.notConnected role (TypeShape.of ty) "")
        m!"type `{ty}` is not connected to the runtime")

/-- The monotonicity statement of the pair `f`, `f'` of type `ty`. -/
partial def monoStmt (env : Environment) (f f' : Expr) (ty : Expr) (nested : Bool := false) :
    MetaM Expr := do
  let role : TypeRole := if nested then .contResult else .result
  forallTelescopeReducing ty fun xs res => do
    let res ← whnf res
    -- A pair-valued result (step P10.3, J6): ordered by the product owner's order, as an argument.
    if res.isAppOf `Prod.L && !isOrderedPair env res then
      throwError (ConnReason.encodeWith (MonoReason.pairUnconnected role "")
        m!"a pair-valued result whose fields are not both connected: the product owner's order covers pairs of connected types (doc/TASK-P3.md P3.1)")
    unless (connectionOfLifted env res).isSome || isOrderedPair env res do
      throwError (ConnReason.encodeWith (MonoReason.notConnected role (TypeShape.of res) "")
        m!"result type `{res}` is not connected to the runtime")
    let tys ← xs.mapM inferType
    withMonoArgs env tys.toList (1000 * (xs.size + 1)) (nested := nested) fun ls rs bs => do
      mkForallFVars bs (← leExpr (mkAppN f ls) (mkAppN f' rs))

end

/-- The names of the first `max` bound variables of a statement, in order, as identifiers. -/
def binderIdents (stmt : Expr) (max : Nat := 1000000) : Array Ident := Id.run do
  let mut out := #[]
  let mut e := stmt
  while e.isForall && out.size < max do
    out := out.push (mkIdent e.bindingName!)
    e := e.bindingBody!
  return out

/-- Proves `stmt` by `tac` and adds it as the theorem `name`. -/
def addTheorem (name : Name) (stmt : Expr) (tac : TSyntax ``Parser.Tactic.tacticSeq) :
    TermElabM Unit := MonoTac.withStatement stmt do
  -- `addDecl` panics on a name already taken; fail with a message instead (Codex on PR 50).
  -- Step P19.2: tagged, so each connection's classifier reads it as data.
  if (← getEnv).contains name then
    throwProofFailure (.nameTaken name) m!"`{name}` has already been declared"
  let mvar ← mkFreshExprMVar stmt
  let gs ← Term.withoutErrToSorry <| Tactic.run mvar.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
  synthesizeSyntheticMVarsNoPostponing
  unless gs.isEmpty do throwProofFailure .incomplete m!"unsolved goals"
  let val ← instantiateMVars mvar
  if val.hasMVar || val.hasSyntheticSorry then throwProofFailure .incomplete m!"proof incomplete"
  addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars stmt, value := val })

/-- The lemmas `cleap_mono` may use, for the connected types and the functions called. -/
def monoLemmaIdents (env : Environment) (called : Array Name) : Array Ident := Id.run do
  let mut out : Array Ident := #[]
  for (t, c) in (connectionExt.getState env).toList do
    out := out ++ c.monoLemmas.map mkCIdent
    if let some (.inductInfo iv) := env.find? c.approx then
      out := out ++ iv.ctors.toArray.map mkCIdent
    let _ := t
  for f in called do
    if let some m := findIn monoExt env f then out := out.push (mkCIdent m)
  out := out ++ #[mkCIdent ``KicsLean.ensure.L_le, mkCIdent ``KicsLean.MonoTarget.cut_le,
    mkCIdent ``KicsLean.MonoTarget.choice_le, mkCIdent ``KicsLean.MonoTarget.fail_le,
    mkCIdent ``KicsLean.MonoTarget.guard_le,
    mkCIdent ``Cleap.choice2_mono,
    -- Tier 2 calls (TASK-E1, E1.1): monotone in the fuel and in each lifted argument.
    mkCIdent ``KicsLean.rigid1_mono', mkCIdent ``KicsLean.rigid2_mono',
    mkCIdent ``KicsLean.rigidDec_mono', mkCIdent ``KicsLean.rigidDec2_mono',
    -- Condition-first checked conditionals (D35, TASK-E2 K7).
    mkCIdent ``KicsLean.rigidCond2a_mono', mkCIdent ``KicsLean.rigidCond2b_mono',
    -- `atom!` (step C3d; Codex on PR 72): the atom, then its literal operand list.
    mkCIdent ``KicsLean.linAtom_le, mkCIdent ``KicsLean.OpsLe.nil, mkCIdent ``KicsLean.OpsLe.cons,
    mkCIdent ``Nat.succ_le_succ, mkCIdent ``Nat.zero_le, mkCIdent ``Nat.le_refl]
  -- The product owner's order (step P3.1).
  for n in [`Prod.L.mk_le, `Prod.L.narrow_mono, `Prod.L.le_refl, `Prod.L.fstO_mono, `Prod.L.sndO_mono] do
    if env.contains n then out := out.push (mkCIdent n)
  return out

/-- The lifted functions a declaration's value calls. Fails, naming it, when one of them has
no evidence: the proof would need its monotonicity. -/
def calledLifts (env : Environment) (n : Name) (own : Array Name := #[]) :
    CommandElabM (Array Name) := do
  let lifts := (liftedFunExt.getState env).toList.map (·.2.lift)
  -- A match site's `f.Mk.L` is no entry of `liftedFunExt`; it is known by its evidence, or by
  -- the reason it has none (step E1.1).
  let isLift (c : Name) := lifts.contains c || (findIn monoExt env c).isSome ||
    (findIn noEvidenceExt env c).isSome
  let called := (← bodyUses n).filter fun c => isLift c && !own.contains c
  for c in called do
    if (findIn monoExt env c).isNone then
      throwError (ConnReason.encodeWith (MonoReason.callee c "") m!"it calls `{c}`, which has no evidence")
  return called

/-- The syntax-directed walk over `lemmas` (TASK-E1, E1.2, K4; `Cleap.Meta.MonoTac`). -/
def closeTac (lemmas : Array Ident) : CommandElabM (TSyntax `tactic) := do
  `(tactic| cleap_mono [$lemmas,*])

/-- `simp only [d₁, …]` unfolding the declarations `ds`. -/
def unfoldTac (ds : Array Ident) : CommandElabM (TSyntax `tactic) := do
  let ls ← ds.mapM fun d => `(Parser.Tactic.simpLemma| $d:ident)
  `(tactic| simp only [$ls,*])

/-- The `j`-th projection of a right-nested conjunction of `m` conjuncts. -/
def projTerm (e : Term) (j m : Nat) : CommandElabM Term := do
  let mut t := e
  for _ in [:j] do t ← `($t |>.2)
  if j + 1 < m then t ← `($t |>.1)
  return t

/-- A right-nested conjunction. -/
def mkAnds (ps : List Expr) : Expr :=
  match ps with
  | [] => mkConst ``True
  | [p] => p
  | p :: rest => mkAnd p (mkAnds rest)

/-- Evidence for a definition without a match: `f.L_mono`, and `f.R` for a query. -/
def evidencePlain (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let lemmas := monoLemmaIdents env (← calledLifts env lift)
  let close ← closeTac lemmas
  let fc ← liftTermElabM <| mkConstWithLevelParams lift
  let ty ← liftTermElabM <| inferType fc
  let stmt ← liftTermElabM <| monoStmt env fc fc ty
  let names := binderIdents stmt
  let unf ← liftUnfold env lift
  liftTermElabM <| addTheorem (lift ++ `mono) stmt
    (← `(Parser.Tactic.tacticSeq| intro $names*; simp only [$unf,*]; $close:tactic))
  let mut proofs := #[lift ++ `mono]
  -- A query: `lvl`, a supply, nothing else.
  let (isQuery, res) ← liftTermElabM <| forallTelescopeReducing ty fun xs res => do
    let tys : Array Expr ← xs.mapM fun x => inferType x
    return (tys.size == 2 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply, res)
  if isQuery then
    let base := lift.getPrefix
    -- Full names: the bundle is elaborated at the root, where the caller's `open`s don't hold.
    let resStx ← liftTermElabM <| withOptions (pp.fullNames.set · true) <|
      PrettyPrinter.delab res
    atRoot <| elabCommand (← `(command|
      def $(mkIdent (base ++ `R)):ident : KicsLean.Refining $resStx :=
        ⟨$(mkCIdent lift), fun s h => $(mkCIdent (lift ++ `mono)) _ _ h s⟩))
    proofs := proofs.push (base ++ `R)
  recordGeneratedProofs proofs
  modifyEnv fun env => monoExt.addEntry env (lift, lift ++ `mono)

/-- Evidence for a group of units (see the module doc). -/
def evidenceGroup (units : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let m := units.size
  let gNames := units.map (· ++ `G)
  let lNames := units.map (· ++ `L)
  let mut called : Array Name := #[]
  for g in gNames do called := called ++ (← calledLifts env g lNames)
  let lemmas := monoLemmaIdents env called
  -- Units whose scrutinees have different types (a match on a pair whose field is matched on
  -- again, step P3.1) are proved in batches of one type, callees first, as `altsGroup` does.
  let scrTys ← liftTermElabM <| gNames.mapM fun g => do
    forallTelescopeReducing (← inferType (← mkConstWithLevelParams g)) fun xs _ => do
      unless m + 1 < xs.size do throwError "unexpected unit shape"
      whnf (← inferType xs.back!)
  let oneType := scrTys.all (· == scrTys[0]!)
  let batches : Array (Array Nat) ← if oneType then pure #[(List.range m).toArray] else do
    let calls ← gNames.mapM fun g => bodyUses g
    let callsOf (j : Nat) : Array Nat :=
      (List.range m).toArray.filter fun i => i != j && calls[j]!.contains gNames[i]!
    let mut order : Array Nat := #[]
    let mut progress := true
    while progress && order.size < m do
      progress := false
      for j in [:m] do
        if !order.contains j && (callsOf j).all order.contains then
          order := order.push j; progress := true
    unless order.size == m do
      -- No program reaches it (step P19, Fable's ruling D5): untagged, so a fault if one does.
      throwError "match sites on different scrutinee types call each other"
    pure (order.map (#[·]))
  let mut proofs : Array Name := #[]
  let mut done : Array Ident := #[]
  for batch in batches do
    let bNames := batch.map (gNames[·]!)
    let bm := batch.size
    let closeB ← closeTac (lemmas ++ done)
    let gIds := bNames.map mkCIdent
    -- 1. All units of the batch at once, by induction on the scrutinee.
    let g0 ← liftTermElabM <| mkConstWithLevelParams bNames[0]!
    let (groupStmt, nCommonIds) ← liftTermElabM do
      let ty0 ← inferType g0
      forallTelescopeReducing ty0 fun xs _ => do
        -- The shared prefix: continuations and fuel, the same in every unit. The supply is not
        -- shared: a recursive call inside a unit passes a site of it (`rec k` at `site n s`),
        -- so the induction hypothesis must hold for every supply.
        let nCommon := m + 1
        unless nCommon < xs.size do throwError "unexpected unit shape"
        let commonTys ← (xs[:nCommon].toArray).mapM fun x => inferType x
        let scrTy ← inferType xs.back!
        withMonoArgs env commonTys.toList 0 fun cl cr cbs => do
          withLocalDeclD `x scrTy fun x => withLocalDeclD `x' scrTy fun x' => do
            withLocalDeclD `hx (← leExpr x x') fun hx => do
              let conj ← bNames.mapIdxM fun j g => do
                let gc ← mkConstWithLevelParams g
                let tyj ← instantiateForall (← inferType gc) cl
                forallTelescopeReducing tyj fun ps _ => do
                  let pTys ← (ps.pop).mapM inferType
                  withMonoArgs env pTys.toList (100 * (j + 1)) fun pl pr pbs => do
                    mkForallFVars pbs (← leExpr (mkAppN gc (cl ++ pl ++ #[x]))
                      (mkAppN gc (cr ++ pr ++ #[x'])))
              return (← mkForallFVars (cbs ++ #[x, x', hx]) (mkAnds conj.toList), cbs.size)
    let unfoldG ← unfoldTac gIds
    let groupName := units[batch[0]!]! ++ `G_mono_all
    let names := binderIdents groupStmt (nCommonIds + 3)
    let hxId := mkIdent `hx
    liftTermElabM <| addTheorem groupName groupStmt (← `(Parser.Tactic.tacticSeq|
      intro $names*
      induction $hxId:ident <;> cleap_split_ands <;> $unfoldG:tactic <;> and_intros <;> cleap_carry 1 <;>
        $closeB:tactic))
    proofs := proofs.push groupName
    -- 2. The projections `u.G_mono`.
    for jb in [:bm] do
      let g := bNames[jb]!
      let gc ← liftTermElabM <| mkConstWithLevelParams g
      let stmt ← liftTermElabM do monoStmt env gc gc (← inferType gc)
      let ns := binderIdents stmt
      -- `ns` = common triples, parameter triples, then `x x' hx`.
      let commonNs := ns[:nCommonIds].toArray
      let pNs := ns[nCommonIds:ns.size - 3].toArray
      let xNs := ns[ns.size - 3:].toArray
      let app ← `($(mkCIdent groupName) $(commonNs.map (⟨·.raw⟩))* $(xNs.map (⟨·.raw⟩))*)
      let pr ← projTerm app jb bm
      let body ← if pNs.isEmpty then pure pr else `($pr $(pNs.map (⟨·.raw⟩))*)
      liftTermElabM <| addTheorem (g ++ `mono) stmt
        (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
      proofs := proofs.push (g ++ `mono)
      done := done.push (mkCIdent (g ++ `mono))
  -- 3. The fuel wrappers, by induction on the fuel.
  let gMonos := gNames.map fun g => mkCIdent (g ++ `mono)
  let closeL ← closeTac (lemmas ++ gMonos)
  let lIds := lNames.map mkCIdent
  let lStmt ← liftTermElabM do
    withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `n' (mkConst ``Nat) fun n' => do
      withLocalDeclD `hn (← mkAppM ``LE.le #[n, n']) fun hn => do
        let conj ← lNames.mapIdxM fun j l => do
          let lc ← mkConstWithLevelParams l
          let rest ← instantiateForall (← inferType lc) #[n]
          forallTelescopeReducing rest fun ys _ => do
            withMonoArgs env (← ys.toList.mapM fun y => inferType y) (100 * (j + 1)) fun al ar abs => do
              mkForallFVars abs (← leExpr (mkAppN lc (#[n] ++ al)) (mkAppN lc (#[n'] ++ ar)))
        mkForallFVars #[n, n', hn] (mkAnds conj.toList)
  let unfoldL ← unfoldTac lIds
  let lName := units[0]! ++ `L_mono_all
  let nId := mkIdent `n
  let n'Id := mkIdent `n'
  let hnId := mkIdent `hn
  let ihId := mkIdent `ih
  liftTermElabM <| addTheorem lName lStmt (← `(Parser.Tactic.tacticSeq|
    intro $nId:ident
    induction $nId:ident with
    | zero =>
      intro $n'Id:ident $hnId:ident
      cases $n'Id:ident <;> and_intros <;> cleap_carry 2 <;> $unfoldL:tactic <;> $closeL:tactic
    | succ $nId:ident $ihId:ident =>
      intro $n'Id:ident $hnId:ident
      cases $n'Id:ident with
      | zero => exact absurd $hnId:ident (Nat.not_succ_le_zero _)
      | succ $n'Id:ident =>
        have $ihId:ident := $ihId:ident $n'Id:ident (Nat.le_of_succ_le_succ $hnId:ident)
        cleap_split_ands
        and_intros <;> cleap_carry 2 <;> $unfoldL:tactic <;> $closeL:tactic))
  proofs := proofs.push lName
  for j in [:m] do
    let lc ← liftTermElabM <| mkConstWithLevelParams lNames[j]!
    let stmt ← liftTermElabM do monoStmt env lc lc (← inferType lc)
    let ns := binderIdents stmt
    let app ← `($(mkCIdent lName) $(ns[0]!) $(ns[1]!) $(ns[2]!))
    let pr ← projTerm app j m
    let restNs := ns[3:].toArray
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addTheorem (lNames[j]! ++ `mono) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (lNames[j]! ++ `mono)
  recordGeneratedProofs proofs
  for l in lNames do
    modifyEnv fun env => monoExt.addEntry env (l, l ++ `mono)

/-- A heartbeat limit for the evidence of a lifted group alone (0, the default: the ambient
`maxHeartbeats`). It exists so that a test can pin the resource outcome deterministically
(doc/ADOPTION.md, E1: "record heartbeat exhaustion as a resource outcome") without depending on
how cheap lifting is compared with its proof. -/
register_option logic.evidence.maxHeartbeats : Nat := {
  defValue := 0
  descr := "heartbeat limit for monotonicity evidence (0: use maxHeartbeats)"
}

/-- The connected argument types of a lift `f.L : Nat → Supply → A₁.L → … → T.L` with at least
one argument, as the source types `Aᵢ`; `none` for any other shape (TASK-E1, E1.4). -/
def paramSources (env : Environment) (ty : Expr) : MetaM (Option (Array Name)) :=
  forallTelescopeReducing ty fun xs res => do
    let tys ← xs.mapM fun x => inferType x
    unless tys.size ≥ 3 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply do
      return none
    unless (connectionOfLifted env (← whnf res)).isSome do return none
    let mut out := #[]
    for t in tys[2:] do
      match (← whnf t).consumeMData with
      | .const L [] =>
        if (connectionOfLifted env (.const L [])).isSome then out := out.push L.getPrefix
        else return none
      | _ => return none
    return some out

/-- The bundle of a definition with parameters (TASK-E1, E1.4, T4):
`f.R (a₁ : A₁) … : Refining T.L := ⟨fun n s => f.L n s (embed a₁) …, …⟩`, refinement from
`f.L.mono` at equal (reflexively approximated) embedded arguments. -/
def emitParamBundle (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless (findIn monoExt env lift).isSome do return
  let ty ← liftTermElabM <| inferType (← mkConstWithLevelParams lift)
  let some srcs ← liftTermElabM <| paramSources env ty | return
  let resTy ← liftTermElabM <| forallTelescopeReducing ty fun _ res => do
    withOptions (pp.fullNames.set · true) <| PrettyPrinter.delab (← whnf res)
  let as := (List.range srcs.size).toArray.map fun i => mkIdent (Name.mkSimple s!"a{i}")
  let binders ← (as.zip srcs).mapM fun (a, t) =>
    `(Parser.Term.bracketedBinderF| ($a : $(mkCIdent t)))
  let embs ← as.mapM fun a => `(KicsLean.embed $a)
  let mut monoArgs : Array Term := #[]
  for _ in as do
    monoArgs := monoArgs ++ #[← `(_), ← `(_), ← `(KicsLean.ApproxRefl.refl _)]
  let base := lift.getPrefix
  atRoot <| elabCommand (← `(command|
    def $(mkIdent (base ++ `R)):ident $binders:bracketedBinder* : KicsLean.Refining $resTy :=
      ⟨fun n s => $(mkCIdent lift) n s $embs*,
       fun s h => $(mkCIdent (lift ++ `mono)) _ _ h s $monoArgs*⟩))
  recordGeneratedProofs #[base ++ `R]

/-- Tries to emit evidence for a lifted group: `units` (with `u.G`, `u.L`), or the plain lift
`plain`. Restores the environment and records the reason when it fails. -/
def emitEvidence (units : Array Name) (plain : Option Name) (lifts : Array Name) :
    CommandElabM Unit := do
  let limit := logic.evidence.maxHeartbeats.get (← getOptions)
  let limited (x : CommandElabM Unit) : CommandElabM Unit :=
    if limit == 0 then x
    else withScope (fun sc => { sc with opts := maxHeartbeats.set sc.opts limit }) x
  -- One unit of partial work (doc/TASK-E8.md H3): a failure is undone and its reason recorded,
  -- typed (step P19.2); `noEvidenceExt` keeps its message, for display.
  let form : ConnForm := if plain.isSome then .plain else .group
  -- The injection label (step P19, T6): `f.L.mono`, or the group's first unit's `u.mono`.
  let label := match plain with | some l => l ++ `mono | none => units[0]! ++ `mono
  let why? : Option MonoReason ← attemptTyped label
    (limited <| match plain with
      | some l => evidencePlain l
      | none => evidenceGroup units)
  let rec_ := ConnRecord.single form why?
  for p in (lifts ++ units.map (· ++ `L)).toList.eraseDups do
    modifyEnv fun env => monoRecordExt.addEntry env (p, rec_)
    if let some why := rec_.final then
      modifyEnv fun env => noEvidenceExt.addEntry env (p, ConnReason.message why)
  -- Bundles of definitions with parameters (E1.4); a failure leaves the evidence in place.
  for l in lifts do
    discard <| Atomic.attempt .anonymous (emitParamBundle l)

/-- `#logic_evidence f.L`: whether the lifted function `f.L` has monotonicity evidence, and
why not. -/
elab "#logic_evidence " id:ident : command => do
  let env ← getEnv
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  match findIn monoExt env l with
  | some m => logInfo m!"{l} is monotone: {m}"
  | none => match findIn noEvidenceExt env l with
    | some why => logInfo m!"{l} has no evidence: {why}"
    | none => logInfo m!"{l} has no evidence"

end Cleap.Meta
