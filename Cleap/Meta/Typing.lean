import Cleap.Meta.Goodness
import Cleap.PreludeTyping
import KicsLean.SortedAnswers
library_module generator

/-!
# Cleap.Meta.Typing: generated typing of queries (step N2d, stage 1)

Metaprogram module. doc/reports/REPORT-N2.md §8; Fable's plan; D39 (a query needs evidence
that its program uses the generated typing context). For a query `q` (fuel and supply only) with
a generated context `q.ctx`, the generator proves

* `q.typed : ∀ n, TermTyping.Typed q.ctx (q.L n Supply.root)`, by `cleap_typed` over the
  per-construct typing lemmas (`KicsLean.SortedGeneric`, `Cleap.PreludeTyping`, each connected
  type's `T.L.*_typed`);
* `q.ctx_flat : FlatCtx q.ctx`, when every data root is a number or a Boolean;
* `q.wellTyped_iff_raw : ∀ v, answers q.ctx q.R.run v ↔ answersRaw q.R.run v`, from the two and
  the result type's `Conserves` instance (`KicsLean.answers_iff_raw`).

**Stage 2.** Match sites: each group of matcher units gets `u.G.typed` and `u.L.typed`
(`typedGroup`, by induction on the scrutinee's `T.L.TY`, then on the fuel), which the query's
proof uses. **Scope.** Result and scrutinee types with typing lemmas, and pairs of such types
as scrutinees and arguments (step P1.3), through the product table of the lift's owner
(`Cleap.Std.Prod`, step P2.1: `Prod.L.TY`, typed when built from typed fields, and
`Prod.L.narrow_typed`). Products as results or free roots are not generated (P1.5). A failure is recorded (`noTypedExt`) and leaves everything else in
place (K11); `#logic_typing q` shows the evidence or the reason.
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- `set_option cleap.typing false` turns the generator off for a declaration: its typing is
left to a hand-written `q.typed` (fixtures of the capability record, step B1's O2 and E1, whose
pair scrutinees are typed by the generator since step P1.3). -/
register_option cleap.typing : Bool := {
  defValue := true
  descr := "generate typing proofs for lifted queries and match sites (step N2d)" }

/-- The reason recorded when the generator is off. -/
def typingOffReason : String := "typing generation is off here (`set_option cleap.typing false`)"

/-- Typing proofs: `q.L ↦ q.typed`. -/
initialize typedExt : MapExt Name ← registerMapExt `Cleap.Meta.typedExt

/-- Why a query has no typing proof: display only, the message of the typed record's final reason
(`typedRecordExt`, step P19.3), or `typingOffReason` where the generator is off. -/
initialize noTypedExt : MapExt String ← registerMapExt `Cleap.Meta.noTypedExt

/-! ## Typed reasons (step P19.3, doc/TASK-P19.md R2) -/

/-- **Why a typing proof (or a query's conservation) is missing** (step P19.3). `detail` is display
only. Typing turned off is no reason: it is the record's state (`ConnRecord.off`, Fable's ruling D6). -/
inductive TypedReason where
  /-- A query without a generated typing context. -/
  | noContext
  /-- A pair-valued query result: pairs are typed as scrutinees and arguments only. -/
  | pairResult
  /-- The result type has no `TermTyping` instance. -/
  | noTypeCode
  /-- It calls `c`, which is not typed; `detail` shows `c`'s reason (looked up at the time). -/
  | callee (c : Name) (detail : String)
  /-- A type of the statement, in role `role`, has no typing lemmas (or no typing predicate). -/
  | noLemmas (role : TypeRole) (ty : TypeShape) (detail : String)
  /-- Conservation: the typing context is not flat and the scoped theorem needs the query's proof
  of `conn` (`c`), which is missing (a reference: Fable's ruling D4). -/
  | upstream (conn : ConnKind) (c : Name) (detail : String)
  /-- Conservation: the context is not flat and the result type has no stated goodness bridge. -/
  | noGoodBridge (ty : TypeShape) (detail : String)
  /-- Conservation of a pair result: the conversion from raw answers lacks a `Conserves` instance
  for a pair (typed source correspondence is available directly). -/
  | pairNoConserves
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

/-- The tag of typing's reasons (D2). -/
def typedReasonTag : Name := `cleap.typedReason

/-- The full message, for display (the texts of the generator before step P19). -/
def TypedReason.message : TypedReason → String
  | .noContext => "no generated typing context"
  | .pairResult => "a pair-valued result: pairs are typed as scrutinees and arguments only (Q24); a pair result needs a semantics and instances for `Prod.L`"
  | .noTypeCode => "the result type has no `TermTyping` instance (typing of products is not generated)"
  | .pairNoConserves => "pair result: typed source correspondence is available directly (`SourceLevel` against typed answers); the conversion from raw answers lacks conservation (no `Conserves` instance for a pair)"
  | .callee _ d | .noLemmas _ _ d | .upstream _ _ d | .noGoodBridge _ d
  | .walk _ d | .incomplete d | .nameTaken _ d | .limit _ d | .fault _ d => d

/-- The reason with its detail set. -/
def TypedReason.withDetail (r : TypedReason) (d : String) : TypedReason :=
  match r with
  | .callee c _ => .callee c d
  | .noLemmas r t _ => .noLemmas r t d
  | .upstream k c _ => .upstream k c d
  | .noGoodBridge t _ => .noGoodBridge t d
  | .walk c _ => .walk c d
  | .incomplete _ => .incomplete d
  | .nameTaken n _ => .nameTaken n d
  | .limit k _ => .limit k d
  | .fault k _ => .fault k d
  | r => r

/-- The cause: constructors and names only. -/
def TypedReason.cause : TypedReason → String
  | .noContext => "a query without a generated typing context"
  | .pairResult => "a pair-valued query result"
  | .noTypeCode => "a result type without a type code"
  | .callee _ _ => ""
  | .noLemmas r t _ => s!"no typing lemmas: {r.render} ({t.render})"
  | .upstream k _ _ => s!"conservation needs {k.render}, which is missing"
  | .noGoodBridge t _ => s!"conservation needs a goodness bridge for {t.render}"
  | .pairNoConserves => "conservation: a pair result"
  | .walk c _ => s!"the walk fails at {c.render}"
  | .incomplete _ => "the proof incomplete"
  | .nameTaken _ _ => "the proof's name is taken"
  | .limit .heartbeats _ => "a resource limit (heartbeats)"
  | .limit .recDepth _ => "a resource limit (recursion depth)"
  | .fault .injected _ => "a generator fault (injected by a test)"
  | .fault .unexpected _ => "a generator fault"

/-- Typing's reasons, in the shared machinery (step P19.3). -/
instance : ConnReason TypedReason where
  tag := typedReasonTag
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
  withDetail := TypedReason.withDetail
  message := TypedReason.message
  cause := TypedReason.cause

/-- How each lift's typing proof was attempted (step P19.3); a query's conservation under
`q.wellTyped_iff_raw`. -/
initialize typedRecordExt : MapExt (ConnRecord ConnForm TypedReason) ←
  registerMapExt `Cleap.Meta.typedRecordExt

/-- Records a typing outcome for `p`: the typed record, and the display message of a failure (or
of the generator turned off). -/
def commitTyped (p : Name) (r : ConnRecord ConnForm TypedReason) : CommandElabM Unit := do
  modifyEnv fun env => typedRecordExt.addEntry env (p, r)
  if r.off then
    modifyEnv fun env => noTypedExt.addEntry env (p, typingOffReason)
  else if let some why := r.final then
    modifyEnv fun env => noTypedExt.addEntry env (p, ConnReason.message why)

/-- A typing reason tagged onto `msg`. -/
def typedTag (r : TypedReason) (msg : MessageData) : MessageData := ConnReason.encodeWith r msg

/-- The lemmas `cleap_typed` may use: the generic ones, every connected type's, and the
product table's. -/
def typedLemmaIdents (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[
    mkCIdent ``KicsLean.ensure.L_typed, mkCIdent ``Cleap.choice2_typed,
    mkCIdent ``KicsLean.choiceOK_branch, mkCIdent ``KicsLean.TermTyping.hole_typed,
    mkCIdent ``KicsLean.TypedShape.fail_typed, mkCIdent ``KicsLean.TypedShape.cut_typed,
    mkCIdent ``KicsLean.TypedShape.choice_typed, mkCIdent ``KicsLean.TypedShape.guard_typed,
    -- `atom!` (step S4, A4): the atom, then its literal operand list.
    mkCIdent ``Cleap.linAtom_typed', mkCIdent ``Cleap.OpsTyped.nil, mkCIdent ``Cleap.OpsTyped.cons]
  for (_, c) in (connectionExt.getState env).toList do
    out := out ++ c.typedLemmas.map mkCIdent
  for n in prodTableLemmas do
    if env.contains n then out := out.push (mkCIdent n)
  return out

/-- The typing proofs of the lifted functions that `n`'s value calls (stage 2: match sites). -/
def typedCallees (env : Environment) (n : Name) (own : Array Name := #[]) : Array Ident :=
  match env.find? n |>.bind (·.value?) with
  | none => #[]
  | some v => v.getUsedConstants.filter (!own.contains ·) |>.filterMap fun c =>
      (typedExt.getState env).find? c |>.map mkCIdent

/-- The connection of a type with typing lemmas (step N2d). -/
def typedConnection? (env : Environment) (ty : Expr) : Option Connection :=
  match connectionOfLifted env ty with
  | some c => if c.typedLemmas.isEmpty then none else some c
  | none => none

/-- `TermTyping.Typed Γ t`. -/
def typedExpr (Γ t : Expr) : MetaM Expr :=
  mkAppOptM ``KicsLean.TermTyping.Typed #[none, none, none, none, none, none, Γ, t]

/-- `ty` is a pair of types with typing lemmas, and the product table exists. -/
def isProdTable (env : Environment) (ty : Expr) : Bool :=
  ty.isAppOfArity `Prod.L 2 && env.contains `Prod.L.TY &&
    (typedConnection? env ty.appFn!.appArg!).isSome && (typedConnection? env ty.appArg!).isSome

/-- The typing hypothesis of a value `x` of a typed type: `Typed Γ x` for a connected type,
`Prod.L.TY Γ x` for a pair (step P1.3). -/
def hypOf? (env : Environment) (Γ x : Expr) : MetaM (Option Expr) := do
  let ty ← whnf (← inferType x)
  if (typedConnection? env ty).isSome then return some (← typedExpr Γ x)
  if isProdTable env ty then return some (← mkAppM `Prod.L.TY #[Γ, x])
  return none

/-- The typing hypothesis of an argument `x` under `Γ`, or `none` when it needs none (fuel,
supply, `Unit`): `Typed Γ x` for a connected argument; for a continuation
`x : A₁ → … → Aₙ → R`, `∀ a₁ …, (Typed Γ aᵢ) → Typed Γ (x a₁ … aₙ)`. The context is fixed,
so unlike goodness there is no larger scope. -/
def argTyped (env : Environment) (Γ x : Expr) : MetaM (Option Expr) := do
  let ty ← normArgTy (← inferType x)
  if isPlainArg ty then return none
  if let some h ← hypOf? env Γ x then return some h
  unless ty.isForall do
    throwError (typedTag (.noLemmas .arg (TypeShape.of ty) "") m!"typing: type `{ty}` has no typing lemmas")
  forallTelescopeReducing ty fun as r => do
    let r ← whnf r
    -- A pair result (step P11): `TermTyping.Typed` of the owner's instance, its table `Prod.L.TY`.
    unless (typedConnection? env r).isSome || isProdTable env r do
      throwError (typedTag (.noLemmas .contResult (TypeShape.of r) "")
        m!"typing: continuation result type `{r}` has no typing lemmas")
    let rec go (i : Nat) (bs : Array Expr) : MetaM Expr := do
      if h : i < as.size then
        let a := as[i]
        let aty ← normArgTy (← inferType a)
        if isPlainArg aty then go (i + 1) bs
        else match ← hypOf? env Γ a with
          | some h => withLocalDeclD (Name.mkSimple s!"ha{i}") h fun ha => go (i + 1) (bs.push ha)
          | none => throwError (typedTag (.noLemmas .contArg (TypeShape.of aty) "")
              m!"typing: continuation argument type `{aty}` has no typing lemmas")
      else mkForallFVars (as ++ bs) (← typedExpr Γ (mkAppN x as))
    termination_by as.size - i
    some <$> go 0 #[]

/-- Binds a typing hypothesis for each of `xs` that needs one. -/
def withTypedHyps {α : Type} (env : Environment) (Γ : Expr) (xs : Array Expr)
    (k : Array Expr → MetaM α) (pre : String := "h") : MetaM α :=
  let rec go (i : Nat) (hs : Array Expr) : MetaM α := do
    if h : i < xs.size then
      match ← argTyped env Γ xs[i] with
      | some hty => withLocalDeclD (Name.mkSimple s!"{pre}{i}") hty fun hx => go (i + 1) (hs.push hx)
      | none => go (i + 1) hs
    else k hs
  termination_by xs.size - i
  go 0 #[]

/-- The typing statement of `f : ty`: `∀ args Γ, hyps → Typed Γ (f args)`. -/
def typedStmt (env : Environment) (f ty : Expr) : MetaM Expr :=
  forallTelescopeReducing ty fun xs res => do
    let res ← whnf res
    unless (typedConnection? env res).isSome || isProdTable env res do
      throwError (typedTag (.noLemmas .result (TypeShape.of res) "")
        m!"typing: result type `{res}` has no typing lemmas")
    withLocalDeclD `Γ (mkConst ``KicsLean.TypingCtx) fun Γ =>
      withTypedHyps env Γ xs fun hs => do
        mkForallFVars (xs ++ #[Γ] ++ hs) (← typedExpr Γ (mkAppN f xs))

/-- Typing of a group of match-site units (stage 2), as `goodGroup` proves goodness: (1) the
bodies by induction on the scrutinee's typing predicate `T.L.TY`; (2) the projections
`u.G.typed`, from `TermTyping.Typed` of the scrutinee; (3) the fuel wrappers by induction on
the fuel; (4) `u.L.typed`. -/
def typedGroup (units : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let m := units.size
  let gNames := units.map (· ++ `G)
  let lNames := units.map (· ++ `L)
  let mut callees : Array Ident := #[]
  for g in gNames do callees := callees ++ typedCallees env g lNames
  let lemmas := typedLemmaIdents env ++ callees
  -- The scrutinee's typing predicate, applied: `T.L.TY Γ x` for a connected type (with the
  -- lemma that gives it from `Typed`), `Prod.L.TY Γ x` for a pair (none needed: it is the
  -- hypothesis).
  let tyOf : Expr → Expr → Expr → MetaM (Expr × Option Name) := fun scrTy Γ x => do
    if isProdTable env scrTy then return (← mkAppM `Prod.L.TY #[Γ, x], none)
    let some c := typedConnection? env scrTy
      | throwError (typedTag (.noLemmas .scrutinee (TypeShape.of scrTy) "")
          m!"typing: scrutinee type `{scrTy}` has no typing lemmas")
    unless env.contains (c.toRef.getPrefix ++ `TY_of_typed) do
      throwError (typedTag (.noLemmas .scrutinee (TypeShape.of scrTy) "")
        m!"typing: scrutinee type `{scrTy}` has no typing predicate")
    return (mkApp2 (mkConst (c.toRef.getPrefix ++ `TY)) Γ x, some (c.toRef.getPrefix ++ `TY_of_typed))
  -- The batches proved by one induction each: the whole group when its scrutinees have one
  -- type; otherwise one unit at a time, callees first (a pair match hands its fields to a match
  -- on a field, step P1.3), which needs the direct calls between bodies to be acyclic.
  let scrTys ← liftTermElabM <| gNames.mapM fun g => do
    forallTelescopeReducing (← inferType (← mkConstWithLevelParams g)) fun xs _ => do
      unless m + 1 < xs.size do throwError "unexpected unit shape"
      whnf (← inferType xs.back!)
  -- A pattern variable of a match site has the scrutinee type's typing predicate `T.L.TY` (from
  -- the induction), while a continuation or a call with parameters (`small p`, step S5.1) wants
  -- `Typed`: `T.L.TY.typed` bridges, tried as a fallback.
  let mut lemmas := lemmas
  for scrTy in scrTys do
    if let some c := typedConnection? env scrTy then
      let n := c.toRef.getPrefix ++ `TY.typed
      if env.contains n && !lemmas.any (·.getId == n) then lemmas := lemmas.push (mkCIdent n)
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
      -- No program reaches it (step P19, Fable's ruling D5): untagged, so a fault if one does.
      throwError "typing: match sites on different scrutinee types call each other"
    pure (order.map (#[·]))
  let mut proofs : Array Name := #[]
  let mut done : Array Ident := #[]
  let nCommon := m + 1
  for batch in batches do
    let bNames := batch.map (gNames[·]!)
    let bm := batch.size
    let lemmasB := lemmas ++ done
    let closeB ← `(tactic| cleap_typed [$lemmasB,*])
    let gb ← liftTermElabM <| mkConstWithLevelParams bNames[0]!
    -- 1. The bodies.
    let groupStmt ← liftTermElabM do
      forallTelescopeReducing (← inferType gb) fun xs _ => do
        let common := xs[:nCommon].toArray
        let scrTy ← whnf (← inferType xs.back!)
        withLocalDeclD `Γ (mkConst ``KicsLean.TypingCtx) fun Γ => withLocalDeclD `x scrTy fun x => do
          withLocalDeclD `hx (← tyOf scrTy Γ x).1 fun hx => do
            withTypedHyps (pre := "hc") env Γ common fun chs => do
              let conj ← bNames.mapM fun g => do
                let gc ← mkConstWithLevelParams g
                let tyj ← instantiateForall (← inferType gc) common
                forallTelescopeReducing tyj fun ps _ => do
                  let params := ps.pop
                  withTypedHyps (pre := "hp") env Γ params fun phs => do
                    mkForallFVars (params ++ phs) (← typedExpr Γ (mkAppN gc (common ++ params ++ #[x])))
              mkForallFVars (common ++ #[Γ, x, hx] ++ chs) (mkAnds conj.toList)
    let unfoldG ← unfoldTac (bNames.map mkCIdent)
    let groupName := units[batch[0]!]! ++ `G_typed_all
    let names := freshIdents groupStmt (nCommon + 3)
    let hxId := names.back!
    liftTermElabM <| addTheorem groupName groupStmt (← `(Parser.Tactic.tacticSeq|
      intro $names*
      induction $hxId:ident <;> cleap_carry 0 <;> cleap_split_ands <;> $unfoldG:tactic <;> and_intros <;>
        cleap_carry 1 <;> $closeB:tactic))
    proofs := proofs.push groupName
    -- 2. The projections `u.G.typed`, with `TermTyping.Typed` of a connected scrutinee, or
    -- the table predicate of a pair.
    for jb in [:bm] do
      let g := bNames[jb]!
      let gc ← liftTermElabM <| mkConstWithLevelParams g
      let (stmt, tyOfTyped) ← liftTermElabM do
        forallTelescopeReducing (← inferType gc) fun xs _ => do
          let common := xs[:nCommon].toArray
          let params := xs[nCommon:xs.size - 1].toArray
          let x := xs.back!
          withLocalDeclD `Γ (mkConst ``KicsLean.TypingCtx) fun Γ => do
            let (tyP, ofTyped) ← tyOf (← whnf (← inferType x)) Γ x
            let hxTy ← if ofTyped.isSome then typedExpr Γ x else pure tyP
            withLocalDeclD `hx hxTy fun hx => do
              withTypedHyps (pre := "hc") env Γ common fun chs =>
                withTypedHyps (pre := "hp") env Γ params fun phs => do
                return (← mkForallFVars (common ++ #[Γ, x, hx] ++ chs ++ params ++ phs)
                  (← typedExpr Γ (mkAppN gc xs)), ofTyped)
      let ns := freshIdents stmt
      let headCount := (← liftTermElabM do
        forallTelescopeReducing groupStmt fun ys _ => pure ys.size)
      -- The batch's head: common values, `Γ x`, then `TY` of `x` from the hypothesis.
      let headNs := ns[:headCount].toArray
      let restNs := ns[headCount:].toArray
      let hxN := headNs[nCommon + 2]!
      let pre := headNs[:nCommon + 2].toArray.map (⟨·.raw⟩ : Ident → Term)
      let post := headNs[nCommon + 3:].toArray.map (⟨·.raw⟩ : Ident → Term)
      let app ← match tyOfTyped with
        | some t => `($(mkCIdent groupName) $pre* ($(mkCIdent t) $hxN) $post*)
        | none => `($(mkCIdent groupName) $pre* $hxN $post*)
      let pr ← projTerm app jb bm
      let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
      liftTermElabM <| addTheorem (g ++ `typed) stmt
        (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
      proofs := proofs.push (g ++ `typed)
      done := done.push (mkCIdent (g ++ `typed))
  -- 3. The fuel wrappers, by induction on the fuel.
  let gTyped := gNames.map fun g => mkCIdent (g ++ `typed)
  let closeL ← `(tactic| cleap_typed [$(lemmas ++ gTyped),*])
  let lIds := lNames.map mkCIdent
  let lStmt ← liftTermElabM do
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let conj ← lNames.mapM fun l => do
        let lc ← mkConstWithLevelParams l
        let rest ← instantiateForall (← inferType lc) #[n]
        typedStmt env (mkApp lc n) rest
      mkForallFVars #[n] (mkAnds conj.toList)
  let unfoldL ← unfoldTac lIds
  let lName := units[0]! ++ `L_typed_all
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
  -- 4. The projections `u.L.typed`.
  for j in [:m] do
    let lc ← liftTermElabM <| mkConstWithLevelParams lNames[j]!
    let stmt ← liftTermElabM do typedStmt env lc (← inferType lc)
    let ns := freshIdents stmt
    let pr ← projTerm (← `($(mkCIdent lName) $(ns[0]!))) j m
    let restNs := ns[1:].toArray
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addTheorem (lNames[j]! ++ `typed) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (lNames[j]! ++ `typed)
  recordGeneratedProofs proofs
  for l in lNames do
    modifyEnv fun env => typedExt.addEntry env (l, l ++ `typed)

/-- Tries typing for a group of match-site units; a failure is recorded for each unit (K11). -/
def emitTypedGroup (units : Array Name) : CommandElabM Unit := do
  unless cleap.typing.get (← getOptions) do
    for u in units do commitTyped (u ++ `L) { off := true }
    return
  -- One unit of partial work (doc/TASK-E8.md H3): a failure is undone and recorded, typed
  -- (step P19.3).
  -- The injection label (step P19, T6): the group's first unit's `u.typed`.
  let why? : Option TypedReason ← attemptTyped (units[0]! ++ `typed) (typedGroup units)
  for u in units do commitTyped (u ++ `L) (.single .group why?)

/-- Runs `x` as one all-or-nothing attempt: on an exception or a new error, the environment and
messages are restored and the reason returned (`Cleap.Meta.Atomic.attempt`, doc/TASK-E8.md H3). -/
def attempt (x : CommandElabM Unit) : CommandElabM (Option String) := do
  match ← Atomic.attempt .anonymous x (onError := fun m => m.data) with
  | .ok () => return none
  | .error e => return some (← (← addMessageContext e).toString)

/-- Typing of the query lifted as `lift` (stage 1), with its flatness and conservation. -/
def emitTyping (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let base := lift.getPrefix
  let ctx := base ++ `ctx
  -- A reason decided before the proof's attempt is that attempt's outcome (step P19.3).
  let record (why : TypedReason) : CommandElabM Unit := commitTyped lift (.single .query (some why))
  unless env.contains ctx do
    record .noContext; return
  unless cleap.typing.get (← getOptions) do
    commitTyped lift { off := true }; return
  let ty ← liftTermElabM do inferType (← mkConstWithLevelParams lift)
  let isQuery ← liftTermElabM <| forallTelescopeReducing ty fun xs _ => do
    let tys : Array Expr ← xs.mapM fun x => inferType x
    return tys.size == 2 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply ||
      tys.size == 1 && tys[0]!.isConstOf ``Nat
  let withSupply ← liftTermElabM <| forallTelescopeReducing ty fun xs _ => pure (xs.size == 2)
  unless isQuery do
    -- Only a query has a generated typing context: a lift with one that isn't is a generator
    -- fault (no program reaches it; step P19, Fable's ruling D5).
    record (.fault .unexpected "typing is generated for queries (fuel and supply only)"); return
  let sorted ← liftTermElabM <| forallTelescopeReducing ty fun _ b => do
    let msgs0 ← Core.getMessageLog
    let ok ← try
        let _ ← Term.withoutErrToSorry <| Term.elabTermEnsuringType
          (← `(KicsLean.TermTyping.typeCode $(← Term.exprToSyntax b))) (mkConst ``KicsLean.TypeCode)
        Term.synthesizeSyntheticMVarsNoPostponing
        let errs (l : MessageLog) := l.toList.filter (·.severity == .error) |>.length
        pure (errs (← Core.getMessageLog) == errs msgs0)
      catch _ => pure false
    Core.setMessageLog msgs0
    return ok
  unless sorted do
    let pairRes ← liftTermElabM <| forallTelescopeReducing ty fun _ b => do
      return (← whnf b).isAppOf `Prod.L
    record (if pairRes then .pairResult else .noTypeCode)
    return
  -- A callee without typing (a match site on a pair, say) is the reason, named.
  if let some v := env.find? lift |>.bind (·.value?) then
    for c in v.getUsedConstants do
      if (typedExt.getState env).contains c then continue
      if let some why := (noTypedExt.getState env).find? c then
        record (.callee c s!"it calls `{c.replacePrefix base .anonymous}`, which is not typed: {why}")
        return
  let lemmas := typedLemmaIdents env ++ typedCallees env lift
  let typed := base ++ `typed
  let unf ← liftUnfold env lift
  -- The injection label (step P19, T6): `q.L.typed`.
  let why? : Option TypedReason ← attemptTyped (lift ++ `typed) (atRoot <| withScope
      (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand (← `(command|
      theorem $(mkIdent typed):ident : ∀ n,
          KicsLean.TermTyping.Typed $(mkCIdent ctx) $(← if withSupply
            then `($(mkCIdent lift) n KicsLean.Supply.root) else `($(mkCIdent lift) n)) := by
        intro n; simp only [$unf,*]; cleap_typed [$lemmas,*])))
  commitTyped lift (.single .query why?)
  if why?.isSome then return
  modifyEnv fun env => typedExt.addEntry env (lift, typed)
  let mut proofs := #[typed]
  let flat := base ++ `ctx_flat
  let ctxR := mkCIdent (base ++ `ctxR)
  let flatOk := (← attempt (atRoot <| withScope
      (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand (← `(command|
      theorem $(mkIdent flat):ident : KicsLean.FlatCtx $(mkCIdent ctx) := by
        intro p a b h
        simp only [$(mkCIdent ctx):ident, $ctxR:ident] at h
        repeat (first | (split at h) | cases h))))).isNone
  let iff := base ++ `wellTyped_iff_raw
  let recordIff (why? : Option TypedReason) : CommandElabM Unit :=
    commitTyped iff (.single .conservation why?)
  let progT : Term ←
    if !withSupply then `(fun n _ => $(mkCIdent lift) n)
    else if env.contains (base ++ `R) then `($(mkCIdent (base ++ `R)).run)
    else `($(mkCIdent lift))
  let liftTy ← liftTermElabM <| do inferType (← mkConstWithLevelParams lift)
  let res ← liftTermElabM <| forallTelescopeReducing liftTy fun _ res => whnf res
  unless flatOk do
    -- Step P2.2 (O4): a context with a data root of product type code needs scope; the scope
    -- comes from goodness (`Completes.good_scoped`, through the bridge), when the query has it.
    let good := base ++ `good
    if !(← getEnv).contains good then
      let why := ((noGoodExt.getState (← getEnv)).find? lift).getD "no goodness proof"
      recordIff (some (.upstream .good lift
        s!"the typing context is not flat (a data root of product type code), and the scoped theorem needs scope from goodness, which is missing: {why}"))
    else
      -- Step B7 (Y4): `q.good` is stated at `Simulates.Good []`; the result type's stated bridge
      -- `T.L.good_untyped` gives the untyped goodness `Completes.good_scoped` reads.
      match goodConnection? (← getEnv) res with
      | none => recordIff (some (.noGoodBridge (TypeShape.of res)
          s!"the typing context is not flat (a data root of product type code), and the result type `{res}` has no stated goodness bridge (`T.L.good_untyped`)"))
      | some c =>
      let bridge := mkCIdent (c.toRef.getPrefix ++ `good_untyped)
      let v := mkIdent `v
      match ← attemptTyped (ρ := TypedReason) .anonymous (atRoot <| withScope
          (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand (← `(command|
          theorem $(mkIdent iff):ident : ∀ $v:ident,
              KicsLean.answers $(mkCIdent ctx) $progT $v ↔ KicsLean.answersRaw $progT $v :=
            fun $v => KicsLean.answers_iff_raw_scoped
              (fun n => ⟨$(mkCIdent typed) n,
                KicsLean.Completes.good_scoped (($bridge _).1 ($(mkCIdent good) n))⟩)
              $v))) with
      | none => proofs := proofs.push iff; recordIff none
      | some why => recordIff (some (why.withDetail
          s!"the scoped theorem did not elaborate (no `ConservesScoped` instance for the result type?): {why.message}"))
  if flatOk then
    proofs := proofs.push flat
    let prog : Term ←
      if !withSupply then `(fun n _ => $(mkCIdent lift) n)
      else if env.contains (base ++ `R) then `($(mkCIdent (base ++ `R)).run)
      else `($(mkCIdent lift))
    let v := mkIdent `v
    match ← attemptTyped (ρ := TypedReason) .anonymous (atRoot <| withScope
        (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand (← `(command|
        theorem $(mkIdent iff):ident : ∀ $v:ident,
            KicsLean.answers $(mkCIdent ctx) $prog $v ↔ KicsLean.answersRaw $prog $v :=
          fun $v => KicsLean.answers_iff_raw $(mkCIdent flat) $(mkCIdent typed) $v))) with
    | none => proofs := proofs.push iff; recordIff none
    | some why =>
      -- Step B7 (Y9): for a pair result, say what is available and what is missing (the
      -- instance's absence is what a failure here means). Any other result: the attempt's own
      -- reason (no program reaches it; step P19, D5).
      recordIff (some (if res.isAppOfArity `Prod.L 2 then .pairNoConserves else why))
  recordGeneratedProofs proofs

/-- The fixed statement of `q.typed` for the query lifted as `lift` (D39): every run is typed in
the generated context `q.ctx`, `∀ n, TermTyping.Typed q.ctx (q.L n Supply.root)` (no supply
argument for a query of fuel alone). **The one constructor** of the expected typing statement
(N8 of doc/TASK-B3.md): `typingSource` (the diagnostic) and capability registration
(`Cleap.Meta.statementOf`) both call it. The arity is read off the lift's binders, as
`Cleap.Meta.programOf` reads it: fuel and supply, or fuel alone. A declaration with parameters is
refused: it has no single program, so no fixed typing statement (step B3, M5). -/
def fixedTypedStmt (lift ctx : Name) : MetaM Expr := do
  let lc ← mkConstWithLevelParams lift
  let withSupply? ← forallTelescopeReducing (← inferType lc) fun xs _ => do
    let tys ← xs.mapM inferType
    if tys.size == 2 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply then
      return some true
    if tys.size == 1 && tys[0]!.isConstOf ``Nat then return some false
    return none
  let some withSupply := withSupply?
    | throwError "logic: `{lift}` takes parameters (not fuel and a supply alone), so it has no single program and no fixed typing statement"
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let run := if withSupply then mkApp2 lc n (mkConst ``KicsLean.Supply.root) else mkApp lc n
    mkForallFVars #[n] (← typedExpr (mkConst ctx) run)

/-- Where a query's typing evidence comes from (O6 of doc/TASK-P2.md): the generator, a hand proof
of the fixed statement (with the generator off), a declaration `q.typed` of another statement,
or none, with the generator's reason. -/
inductive TypingSource where
  | generated (typed : Name)
  | byHand (typed : Name)
  | wrongStatement (typed : Name)
  | absent (why : String)

/-- The typing evidence of the query lifted as `lift`. A hand proof counts only with its fixed
statement, which is checked here and again where a capability is registered. -/
def typingSource (lift : Name) : MetaM TypingSource := do
  let env ← getEnv
  if let some t := typedExt.getState env |>.find? lift then return .generated t
  let q := lift.getPrefix
  let typed := q ++ `typed
  let why := (noTypedExt.getState env).find? lift |>.getD "not a lifted query"
  -- Step P19.3 (Fable's ruling D6): turned off is the record's state, read as data.
  let off := ((typedRecordExt.getState env).find? lift).any (·.off)
  match env.find? typed with
  | none =>
    if off then
      return .absent s!"{why}, and there is no hand-written `{typed}`"
    return .absent why
  | some ci =>
    unless env.contains (q ++ `ctx) do return .wrongStatement typed
    -- A declaration with parameters has no fixed statement: its `q.typed` is not evidence.
    let some want ← try some <$> fixedTypedStmt lift (q ++ `ctx) catch _ => pure none
      | return .wrongStatement typed
    if ← isDefEq ci.type want then return .byHand typed
    return .wrongStatement typed

/-- `#logic_typing q`: the typing evidence for the query `q` (step N2d), or why there is none:
`q.typed`, generated or proved by hand (step P2.3), and `q.wellTyped_iff_raw` (conservation).
Three cases without generated evidence stay apart: generation turned off, a shape the generator
does not support, and a hand proof. -/
syntax (name := logicTyping) "#logic_typing " ident : command

@[command_elab logicTyping] def elabLogicTyping : CommandElab := fun stx => do
  let lift ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom stx[1] (stx[1].getId ++ `L))
  let q := lift.getPrefix
  let shown := stx[1].getId
  let rel (t : Name) : Name := t.replacePrefix q shown
  let env ← getEnv
  let src ← liftTermElabM <| typingSource lift
  let typed := match src with
    | .generated t => s!"typed: {rel t}"
    | .byHand t => s!"typed by hand: {rel t} (the fixed statement, checked; generation is off here)"
    | .wrongStatement t => s!"not typed: `{rel t}` is not the fixed statement `∀ n, TermTyping.Typed {rel (q ++ `ctx)} (run at fuel n)`"
    | .absent why => s!"not typed: {why}"
  let iff := q ++ `wellTyped_iff_raw
  let cons := if env.contains iff then s!"conserving: {rel iff}"
    else match (noTypedExt.getState env).find? iff, src with
      | some why, _ => s!"not conserving: {why}"
      | none, .generated _ => "not conserving: not a query"
      | none, .byHand _ => "not conserving: not generated for a hand-written typing proof"
      | none, _ => "not conserving: not typed"
  logInfo m!"{shown}: {typed}; {cons}"

end Cleap.Meta
