import Cleap.Meta.Lift

/-!
# Cleap.Tests.I25Walk: an evidence walk that proves a shared binding once (step I25)

Brief: "I25" in doc/TASK-LEAN-AFTER-476.md. Report: doc/reports/REPORT-I25.md. A prototype; no production module
imports it.

A generated program keeps a shared value under a `have`. For each of its six evidence proofs (monotone, good, typed, at most
two alternatives, legal, consistent keys) the generator unfolds the program with `simp only`, which puts the value in place
of its name at every use, and then walks through the result. So it proves the same goal once for each use.

Here the unfolding keeps the binding, and the walk meets the goal `P (have x := v; b)`. It proves `P v` once, then `P b` for
**any** `x` with a hypothesis `P x`, and the proof is `(fun x hx => …) v hv`.

**Why no goal is mistaken for another.** There is no table of goals, so no key that would have to tell binders, types,
instances, supplies or environments apart. The one thing remembered is a hypothesis about one bound variable, in the
local context of the goals that may use it:

* two binders with one spelling are two variables, and two calls with one text are two bindings with a lemma each;
* the predicate `P` is the one that the generator states of an argument of that type (`argPred` and its companions), so
  the instances, the context, the scope and the supply are in the hypothesis's type, and the unifier compares them;
* a value with an unassigned metavariable is copied, as before: a lemma about it could fix the metavariable for the rest;
* the kernel checks the finished proof against the statement that the generator writes, which doesn't change.

**What is copied or substituted all the same.** A value that is read at most once, and one that is only another name.
Neither copies work. A value of a type of which the generator states nothing is copied as before, and so is a function
without a lemma. For any other value without a lemma the walk fails at once.

**Where the walk fails**, every binding is expanded and the generator's own tactic runs. So what the generator accepts is
still accepted, and a refusal still has the generator's reason.
The generator makes up to three attempts at the keys. The later two, which first share a guard or a recursive call handed to
another call, come after the expansion here too.

`open scoped Cleap.Tests.I25Walk.Binding` switches the trial on for the generators in that scope, which are not changed:
the two scopes below give the generators' tactics another meaning. `Counting` is the control, the generators' own walk
with counters.
-/

open Lean Meta Elab Tactic
open Cleap.Meta Cleap.Meta.MonoTac

namespace Cleap.Tests.I25Walk

/-! ## Counts -/

/-- What the walks did. Work that was undone counts too. -/
structure Visits where
  /-- Goals visited. -/
  goals : Nat := 0
  /-- Bindings with a lemma. -/
  shared : Nat := 0
  /-- Values read at most once, substituted. -/
  once : Nat := 0
  /-- Values copied to their uses, for want of a predicate or, for a function, of a lemma. -/
  copied : Nat := 0
  /-- Values that are only another name, substituted. -/
  named : Nat := 0
  /-- Bindings of guarded values, shared by `KicsLean.KeyS.share`. -/
  framed : Nat := 0
  /-- Goals closed by a hypothesis. -/
  reused : Nat := 0
  /-- Walks begun. -/
  walks : Nat := 0
  /-- Walks that failed, after which the generator's own tactic ran. -/
  returned : Nat := 0
  deriving Repr, Inhabited, BEq

initialize visitsRef : IO.Ref Visits ← IO.mkRef {}

/-- One walk: its proof, the goal it began with, its time in nanoseconds, the goals it visited, and whether it closed. -/
structure Walk where
  proof : String
  goal : Expr
  time : Nat
  goals : Nat
  closed : Bool

initialize walksRef : IO.Ref (Array Walk) ← IO.mkRef #[]

/-! ## The rule for a binding -/

/-- The binding at the head of a term, with the arguments that the whole is applied to. -/
def headLet? (e : Expr) : Option (Name × Expr × Expr × Expr × Array Expr) :=
  match e.getAppFn.consumeMData with
  | .letE n t v b _ => some (n, t, v, b, e.getAppArgs)
  | _ => none

/-- The goal with another subject; for monotonicity, with another pair of them. -/
def withSubject (m : Mode) (goal : Expr) (new : Array Expr) : Expr :=
  let args := goal.getAppArgs
  mkAppN goal.getAppFn <|
    if m == .mono then (args.set! (args.size - 2) new[0]!).set! (args.size - 1) new[1]!
    else args.set! (args.size - 1) new[0]!

/-- What the walk must know of a shared value `v`: the predicate that the generator states of an argument. -/
def lemmaOf? (m : Mode) (goal x : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let args := goal.getAppArgs
  match m with
  | .mono => return none
  | .good => argPred goodWalk env none args[args.size - 2]! x
  | .legal => argPred legalWalk env (some args[args.size - 3]!) args[args.size - 2]! x
  | .typed => argTyped env args[args.size - 2]! x
  | .alts => argAW env x
  | .keys => argKeys env args[3]! args[4]! args[5]! x

/-- Runs `k` under a new local of type `T` and what the walk must know of it (monotonicity: two locals, one below the other).
`none` where the generator states nothing of such an argument. -/
def openLemma {α : Type} (m : Mode) (goal T : Expr) (k : Array Expr → Array Expr → MetaM α) : MetaM (Option α) := do
  if m == .mono then
    withMonoArgs (← getEnv) [T] 0 (α := Option α) fun ls rs bs => do
      unless bs.size == 3 do return none
      some <$> k #[ls[0]!, rs[0]!] #[bs[2]!]
  else
    withLocalDeclD `x T fun x => do
      let some h ← lemmaOf? m goal x | return none
      withLocalDeclD `hx h fun hx => some <$> k #[x] #[hx]

/-- The value and the body of the binding at the head of each subject of the goal. -/
def bindingOf? (m : Mode) (goal : Expr) : Option (Expr × Array Expr × Array (Expr × Array Expr)) := do
  let args := goal.getAppArgs
  let (_, T, v, b, as) ← headLet? (← subject? m goal)
  if m == .mono then
    let (_, T', v', b', as') ← headLet? (← args[args.size - 1]?)
    guard (T == T')
    return (T, #[v, v'], #[(b, as), (b', as')])
  return (T, #[v], #[(b, as)])

/-- The declaration that a generator's own identifier names (`mkCIdent`); `none` for one that a person wrote. -/
def generated? (l : Syntax) : Option Name :=
  match l with
  | .ident _ _ _ [.decl n []] => some n
  | _ => none

/-- A value that is only another name: a local, or an unknown. Its use copies no work, and the rules for a match and
for a projection must see which local or unknown it is. -/
def isName (v : Expr) : Bool :=
  let v := v.consumeMData
  v.isFVar || v.isAppOf ``KicsLean.NonDet.hole

/-- How often a term reads the variable that it leaves open, counting no further than 2. -/
def uses (e : Expr) (i : Nat := 0) : Nat :=
  if !e.hasLooseBVar i then 0 else
  match e with
  | .bvar j => if i == j then 1 else 0
  | .app f a => both (uses f i) fun _ => uses a i
  | .lam _ t b _ | .forallE _ t b _ => both (uses t i) fun _ => uses b (i + 1)
  | .letE _ t v b _ => both (uses t i) fun _ => both (uses v i) fun _ => uses b (i + 1)
  | .mdata _ e | .proj _ _ e => uses e i
  | _ => 0
where
  both (m : Nat) (n : Unit → Nat) : Nat := if m ≥ 2 then 2 else min 2 (m + n ())

/-- The projections of an unknown pair rewritten, as the generator's `simp only` would have done with the value in
place of its name. -/
def projectNames (g : MVarId) : MetaM MVarId := do
  let mut thms : SimpTheorems := {}
  for l in projectionLemmas (← getEnv) do
    if let some n := generated? l then thms ← thms.addConst n
  let ctx ← Simp.mkContext { zeta := false, failIfUnchanged := false } #[thms]
  -- By definition only: a rewrite below the bindings that are left would rest on `funext`.
  g.replaceTargetDefEq (← dsimp (← instantiateMVars (← g.getType)) ctx).1

/-- `KeyS.share` at a binding: the value's posts get a region of their own, and the rest is proved in a frame that has
the value. Hypotheses about values in the frame are carried over, as `Cleap.Meta.shareGoal` does. -/
def shareStep (go : MVarId → MetaM Bool) (g : MVarId) (goal T v : Expr) (term : Expr → Expr) : MetaM Bool := do
  let args := goal.getAppArgs
  let [L, _, _, σ, K, R, _] := args.toList | return false
  let nd ← synthInstance (mkApp (mkConst ``KicsLean.NonDet) T)
  let ks ← synthInstance (mkApp2 (mkConst ``KicsLean.KeyShape) T nd)
  let Ua ← mkFreshExprMVar (mkConst ``KicsLean.Region)
  let U ← mkFreshExprMVar (mkConst ``KicsLean.Region)
  let share (x : Expr) := mkAppN (mkConst ``KicsLean.KeyS.share)
    #[σ, T, L, nd, ks, args[1]!, args[2]!, K, R, Ua, U, term x, x]
  -- What the rule asks of the rest, for any value `x`.
  let rest ← withLocalDeclD `x T fun x => do
    let .forallE _ hf _ _ ← whnf (← inferType (share x)) | throwError "sharing: unexpected rule"
    mkForallFVars #[x] hf
  let p ← mkFreshExprSyntheticOpaqueMVar rest
  let (fvs, q) ← p.mvarId!.introN 4 [walkName 0, walkName 1, walkName 2, walkName 3]
  let q ← q.withContext do
    let hext := mkFVar fvs[2]!
    let mut q := q
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let dty ← instantiateMVars d.type
      let pr? ← if dty.isAppOfArity ``KicsLean.FrameExt 2 && dty.appArg! == K then
          some <$> mkAppM ``KicsLean.FrameExt.of_ext #[d.toExpr, hext]
        else if dty.isAppOfArity ``KicsLean.KeyS 7 && dty.getAppArgs[5]!.isConstOf ``KicsLean.Region.bot &&
            dty.getAppArgs[4]! == K then
          some <$> mkAppM ``KicsLean.KeyS.frame_mono #[hext, d.toExpr]
        else pure none
      let some pr := pr? | continue
      q := (← (← q.assert (← mkFreshUserName `hfr) (← inferType pr) pr).intro1).2
    pure q
  unless ← go q do return false
  let ha ← mkFreshExprSyntheticOpaqueMVar (← keysExpr σ K Ua v)
  unless ← go ha.mvarId! do return false
  let hd ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``KicsLean.Disj) Ua U)
  let hs ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``KicsLean.Region.Sub)
    (mkApp2 (mkConst ``KicsLean.Region.union) Ua U) R)
  unless ← go hd.mvarId! do return false
  unless ← go hs.mvarId! do return false
  let pf ← withLocalDeclD `x T fun x => do
    withLocalDeclD `hx (← keysExpr σ K (← instantiateMVars Ua) x) fun hx => do
      mkLambdaFVars #[x, hx] (mkAppN (share x) #[(← instantiateMVars p).beta #[x], hx, hd, hs])
  g.assign (mkApp2 (← instantiateMVars pf) v ha)
  return true

/-- **The rule.** `none` where no binding is at the head of the goal's subject; otherwise whether the goal was closed.
The goal is `P (have x := v; b)`:

* `x` is read at most once, or `v` is only a name: the goal is `P b[v]`;
* the generator states a predicate of `v`'s type, and it holds for `v`: that, then `P b` for any `x` that has it;
* key consistency, and `v` posts constraints of its own: `KeyS.share`;
* otherwise, if `v` is a function or nothing is stated of its type, the goal is `P b[v]`, as in production.

A function that is read once keeps its binding, since to put it in place would copy its argument to each use. -/
def bindStep (go : MVarId → MetaM Bool) (m : Mode) (g : MVarId) (goal : Expr) : MetaM (Option Bool) := do
  let some (T, vs, bodies) := bindingOf? m goal | return none
  let term (xs : Array Expr) (i : Nat) : Expr :=
    let (b, as) := bodies[i]!
    (mkAppN (b.instantiate1 xs[i]!) as).headBeta
  let place (xs : Array Expr) : Expr := withSubject m goal (Array.ofFn (n := bodies.size) fun i => term xs i)
  let restate (count : Visits → Visits) (project : Bool := false) : MetaM (Option Bool) := do
    visitsRef.modify count
    let g ← g.replaceTargetDefEq (place vs)
    some <$> go (← if project then projectNames g else pure g)
  if vs.all isName then
    return ← restate (project := T.isAppOf `Prod.L) fun v => { v with named := v.named + 1 }
  if bodies.all (uses ·.1 == 0) || bodies.all (uses ·.1 ≤ 1) && vs.all (!·.consumeMData.isLambda) then
    return ← restate (project := T.isAppOf `Prod.L) fun v => { v with once := v.once + 1 }
  let copy := restate fun v => { v with copied := v.copied + 1 }
  if vs.any (·.hasExprMVar) then return ← copy
  let s ← saveState
  let isFunction := (← whnfR T).isForall
  -- An ordinary failure of a rule is no verdict; a limit or an interrupt is passed on.
  let orElse {α : Type} (x : MetaM α) (y : MetaM α) : MetaM α :=
    try x catch e => if e.isRuntime || e.isInterrupt then throw e else y
  let stated? ← orElse (y := pure none) <| openLemma m goal T fun xs hs => do
    -- The predicate, as a function of the value, and the goal for any value that has it.
    return (← mkLambdaFVars xs (← inferType hs[0]!), ← mkForallFVars (xs ++ hs) (place xs))
  if let some (lemma, rest) := stated? then
    let hv ← mkFreshExprSyntheticOpaqueMVar (lemma.beta vs)
    if ← go hv.mvarId! then
      visitsRef.modify fun v => { v with shared := v.shared + 1 }
      let p ← mkFreshExprSyntheticOpaqueMVar rest
      unless ← go p.mvarId! do return some false
      -- An application, its function written out: that of a metavariable would be reduced when it is instantiated, and the
      -- value copied to its uses. No `have`: its body may not know that the variable is the value, as `hv` does.
      g.assign (mkAppN (← instantiateMVars p) (vs.push hv))
      return some true
    s.restore
  if m == .keys && !isFunction then
    if ← orElse (shareStep go g goal T vs[0]! fun x => term #[x] 0) (pure false) then
      visitsRef.modify fun v => { v with framed := v.framed + 1 }
      return some true
    s.restore
  -- A value without the property doesn't get it where it is used. A function may: its body is met with its arguments.
  if stated?.isSome && !isFunction then return some false
  copy

/-- `Scope.Sub Γ (e :: Γ')` from `Scope.Sub Γ Γ'`, as often as needed, where the generator's closer gives up. That one
knows a scope that is one choice larger. A value with a lemma can be read below several choices; proved again at each use,
as the generator does it, it never needs a larger step. -/
def widen : Nat → MVarId → MetaM Bool
  | 0, _ => return false
  | n + 1, g => do
    if ← subClose 6 g then return true
    let #[small, large] := (← whnfR (← instantiateMVars (← g.getType))).getAppArgs | return false
    let_expr List.cons _ e rest := ← whnfR large | return false
    let h ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``KicsLean.Scope.Sub) small rest)
    g.assign (← mkAppM ``KicsLean.Scope.Sub.trans #[h, ← mkAppM ``KicsLean.Scope.Sub.choice #[rest, e]])
    widen n h.mvarId!

/-! ## The walk -/

/-- `Cleap.Meta.MonoTac.walk` as it is in production, with two additions: the counters, and the rule for a binding if
`bind`. The recursion is on the fuel, so that no keyword of `scripts/check-forbidden.sh` is needed. -/
def walk (bind : Bool) (m : Mode) (lemmas : Array Cand) : Nat → MVarId → MetaM Bool
  | 0, _ => return false
  | fuel + 1, g => do
    if ← g.isAssigned then return true
    -- Key consistency (step S5.2): a region a lemma leaves open is fixed by a later subgoal (a
    -- disjointness or the inclusion of `KeyS.weak`), so it is not a goal of its own (and is not
    -- introduced: `Region` is a predicate).
    if m == .keys && (← instantiateMVars (← g.getType)).isConstOf ``KicsLean.Region then return true
    let g ← introsCarried g (note := m == .keys)
    let ty ← whnfR (← instantiateMVars (← g.getType))
    visitsRef.modify fun v => { v with goals := v.goals + 1 }
    if bind then
      if let some closed ← g.withContext (bindStep (walk bind m lemmas fuel) m g ty) then return closed
    -- Fuel side conditions.
    if ty.isAppOfArity ``LE.le 4 then
      for c in [``Nat.le_refl, ``Nat.zero_le] do
        if ← tryClose g (mkConst c) then return true
    -- Goodness side conditions: scopes, and the trivial argument condition of `Unit` arguments.
    if ty.isAppOfArity ``KicsLean.Scope.Sub 2 then return ← subClose 6 g
    if ty.isConstOf ``True then return ← tryClose g (mkConst ``True.intro)
    if ty.isAppOfArity ``KicsLean.InScope 2 then
      if ← tryClose g (mkConst ``True.intro) then return true
    -- Typing side conditions (step N2d): the type code of an ID of the root supply and the site of
    -- a choice, read off the generated context by computation.
    -- Legality (step S5.1) has the same side conditions: a hole's type code.
    -- Key consistency (step S5.2): regions.
    if m == .keys then
      if ty.isAppOfArity ``KicsLean.Region.Sub 2 then return ← ruleClose subRules 10 g
      if ty.isAppOfArity ``KicsLean.Disj 2 then return ← ruleClose disjRules 14 g
    if (m == .typed || m == .legal || m == .keys) && ty.isAppOfArity ``Eq 3 then
      let s ← saveState
      try g.refl; return true
      catch _ =>
        s.restore
        if m == .legal then recordAtomRefusal (← instantiateMVars ty)
      -- Or a hypothesis: the type code of a typed hole, in a match site's narrowing.
      try g.assumption; return true
      catch _ => s.restore; return false
    -- Key consistency (step S5.2): a hypothesis that is the goal (a match site's scrutinee, whose
    -- copied choice or guard the lemma states at a type it leaves open).
    if m == .keys && ty.isAppOfArity ``KicsLean.KeyS 7 then
      let hs ← g.withContext do
        return (← getLCtx).foldl (init := #[]) fun acc d =>
          if !d.isImplementationDetail && d.type.isAppOfArity ``KicsLean.KeyS 7 then
            acc.push d.toExpr
          else acc
      for h in hs do
        if ← tryClose g h then return true
    -- Hypotheses first: they are the arguments' own monotonicity.
    let hyps ← g.withContext do
      let mut out := #[]
      for d in (← getLCtx) do
        unless d.isImplementationDetail do out := out.push (← candOf m d.toExpr d.type)
      return out
    let keys ← g.withContext do match subject? m ty with
      | some l => keysOf l
      | none => pure #[]
    let matching := (hyps ++ lemmas).filter fun c => c.keys.any keys.contains
    let fallback := (hyps ++ lemmas).filter fun c => c.keys.isEmpty
    for c in matching ++ fallback do
      let s ← saveState
      try
        let subgoals ← applyWalk m g ty c.term
        let mut ok := true
        for sg in subgoals do
          unless ← walk bind m lemmas fuel sg do ok := false; break
        if ok then
          if c.term.isFVar then visitsRef.modify fun v => { v with reused := v.reused + 1 }
          return true
        s.restore
      catch _ => s.restore
    -- Key consistency (step S5.2): the term's lemma gives its own region; the goal's contains it.
    -- Only for a goal whose region is known (a premise's region is the lemma's to choose).
    if m == .keys && ty.isAppOfArity ``KicsLean.KeyS 7 then
      let U ← instantiateMVars ty.getAppArgs[5]!
      unless U.isMVar do
        let s ← saveState
        try
          let gs ← g.apply (← mkConstWithFreshMVarLevels ``KicsLean.KeyS.weak)
          -- `gs` = `h : KeyS ?U t`, `hs : Sub ?U V`: the term first, then the inclusion.
          match gs with
          | h :: hs :: _ =>
            if ← walk bind m lemmas fuel h then
              if ← ruleClose subRules 10 hs then return true
            s.restore
          | _ => s.restore
        catch _ => s.restore
    -- Goodness: a hypothesis about the same subject in a smaller scope, weakened (scopes grow
    -- under a choice and in a continuation).
    -- Legality (step S5.1) weakens the same way, by `LegalS.weaken` (same argument order).
    if m == .good || m == .legal then
      let weakenC := if m == .good then ``KicsLean.GoodS.weaken else ``KicsLean.LegalS.weaken
      let decls ← g.withContext do return (← getLCtx).decls.toList.filterMap id
      for d in decls do
        if d.isImplementationDetail then continue
        -- Only a hypothesis about the goal's subject (by key): unifying with others can unfold
        -- far.
        let dKeys ← g.withContext do
          let dty ← whnfR (← instantiateMVars d.type)
          match subject? .good dty with
          | some l => if dty.getAppFn.isConst then keysOf l else pure #[]
          | none => pure #[]
        unless dKeys.any keys.contains do continue
        let s ← saveState
        try
          let gs ← g.apply (← mkConstWithFreshMVarLevels weakenC)
          -- `gs` = `h : Sub ?Γ Γ'`, `ht : GoodS ?Γ t`: `ht` from the hypothesis, then `h`.
          match gs with
          | h :: ht :: _ =>
            if ← ht.withContext (isDefEq (.mvar ht) d.toExpr) then
              if ← widen 40 h then return true
            s.restore
          | _ => s.restore
        catch _ => s.restore
    -- Step P18.1 (D3): where a key-consistency walk gives up on a `KeyS` goal; step P19.1 (D5):
    -- where any other walk gives up on a goal of its own.
    if m == .keys then
      if ty.isAppOfArity ``KicsLean.KeyS 7 then recordStuck (fuel + 1) g ty.appArg!
    else if isSubjectGoal ty then
      if let some t := subject? m ty then recordStuck (fuel + 1) g t
    return false

/-- The lemmas that the generator gives its tactic. -/
def lemmaCands (m : Mode) (ls : Array Ident) : TacticM (Array Cand) := ls.mapM fun l => do
  let c ← realizeGlobalConstNoOverloadWithInfo l
  let e ← mkConstWithFreshMVarLevels c
  candOf m e (← inferType e)

/-- Whether the goal still has a binding. -/
def hasBinding (g : MVarId) : MetaM Bool := do
  return ((← instantiateMVars (← g.getType)).find? (·.isLet)).isSome

/-- The generator's own tactic of each walk. -/
def generatorsOwn (m : Mode) (stx : Syntax) : TacticM Unit :=
  let ls : Array Ident := stx[2].getSepArgs.map (⟨·⟩)
  match m with
  | .keys => evalKeysShared stx
  | m => runWalk m (match m with
      | .mono => "cleap_mono" | .good => "cleap_good" | .typed => "cleap_typed"
      | .alts => "cleap_alts" | .legal => "cleap_legal" | .keys => "cleap_keys") ls

def Mode.text : Mode → String
  | .mono => "mono" | .good => "good" | .typed => "typed" | .alts => "alts" | .legal => "legal" | .keys => "keys"

/-- Runs a walk on the main goal and writes it down. -/
def recorded (m : Mode) (x : TacticM Bool) : TacticM Bool := do
  let goal ← instantiateMVars (← (← getMainGoal).getType)
  let goals := (← visitsRef.get).goals
  let start ← IO.monoNanosNow
  let closed ← x
  let time := (← IO.monoNanosNow) - start
  let goals := (← visitsRef.get).goals - goals
  walksRef.modify (·.push { proof := Mode.text m, goal, time, goals, closed })
  return closed

/-- The walk with a lemma for each binding. Where it fails, every binding is replaced by its value, and the
generator's own tactic runs on what it would have had. -/
def bindFirst (m : Mode) (stx : Syntax) : TacticM Unit := do
  let ls : Array Ident := stx[2].getSepArgs.map (⟨·⟩)
  let g ← getMainGoal
  unless ← hasBinding g do return ← generatorsOwn m stx
  visitsRef.modify fun v => { v with walks := v.walks + 1 }
  let s ← saveState
  resetWalk
  -- The recursion limit is met at another depth than the generator's, so it is no verdict here.
  let closed ← recorded m <| tryCatchRuntimeEx (walk true m (← lemmaCands m ls) 400 g) fun e => do
    unless e.isMaxRecDepth do throw e
    return false
  if closed then replaceMainGoal []; return
  s.restore
  visitsRef.modify fun v => { v with returned := v.returned + 1 }
  let rewrites ← (projectionLemmas (← getEnv)).mapM fun i => `(Parser.Tactic.simpLemma| $i:ident)
  evalTactic (← `(tactic| simp -failIfUnchanged only [$rewrites,*]))
  generatorsOwn m stx

/-- The generator's walk as it is, counted. -/
def countOnly (m : Mode) (stx : Syntax) : TacticM Unit := do
  let ls : Array Ident := stx[2].getSepArgs.map (⟨·⟩)
  visitsRef.modify fun v => { v with walks := v.walks + 1 }
  let s ← saveState
  resetWalk
  if ← recorded m do walk false m (← lemmaCands m ls) 400 (← getMainGoal) then replaceMainGoal []; return
  s.restore
  visitsRef.modify fun v => { v with returned := v.returned + 1 }
  generatorsOwn m stx

/-! ## The two scopes -/

namespace Binding

/-- The generator's unfolding, keeping the bindings. Only for a `simp only` whose first lemma is a generated program
named by the generator itself (a person's identifier has no resolved declaration in it, `generated?`). -/
@[scoped tactic Lean.Parser.Tactic.simp] def unfold : Tactic := fun stx => do
  let `(tactic| simp only [$ls,*]) := stx | throwUnsupportedSyntax
  let some first := (TSyntaxArray.raw ls.getElems)[0]? | throwUnsupportedSyntax
  let `(Parser.Tactic.simpLemma| $l:ident) := first | throwUnsupportedSyntax
  let some (.str _ last) := generated? l | throwUnsupportedSyntax
  unless last == "L" || last == "G" do throwUnsupportedSyntax
  evalTactic (← `(tactic| simp -zeta only [$ls,*]))

@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_mono[_,,]», no_fallback] def mono : Tactic := bindFirst .mono
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_good[_,,]», no_fallback] def good : Tactic := bindFirst .good
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_typed[_,,]», no_fallback] def typed : Tactic := bindFirst .typed
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_alts[_,,]», no_fallback] def alts : Tactic := bindFirst .alts
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_legal[_,,]», no_fallback] def legal : Tactic := bindFirst .legal
@[scoped tactic Cleap.Meta.keysSharedTac, no_fallback] def keys : Tactic := bindFirst .keys
end Binding

namespace Counting
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_mono[_,,]», no_fallback] def mono : Tactic := countOnly .mono
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_good[_,,]», no_fallback] def good : Tactic := countOnly .good
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_typed[_,,]», no_fallback] def typed : Tactic := countOnly .typed
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_alts[_,,]», no_fallback] def alts : Tactic := countOnly .alts
@[scoped tactic Cleap.Meta.MonoTac.«tacticCleap_legal[_,,]», no_fallback] def legal : Tactic := countOnly .legal
@[scoped tactic Cleap.Meta.keysSharedTac, no_fallback] def keys : Tactic := countOnly .keys
end Counting

end Cleap.Tests.I25Walk
