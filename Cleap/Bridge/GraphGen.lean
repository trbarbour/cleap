import Cleap.Meta.PairGen
import Cleap.Bridge.Graph

/-!
# Cleap.Bridge.GraphGen: the generated graph of one query, in three requests (steps G1.3, G2)

Metaprogram module. doc/TASK-G1.md G1.3, Y1; doc/TASK-G2.md G2.2–G2.4 (A4–A9, B1–B3). For a
number query `q` whose source term begins with unknowns `let x := free; …`, one of which is named
public, three requests (A6):

* **`#logic_graph q public x`: the graph and its typing.** `x` is a binder name of the query's
  definition, one of its leading unknowns (A4: position decides nothing; a name that is not a
  leading unknown, or that two of them carry, is refused). Emits `q.body : Tm [.nat] .nat`, the
  open term (`Cleap.Bridge.Graph.OpenAt`: the query without `x`'s binder, `x` read from the outer
  position); `q.opened : OpenAt (source% q) q.body`, checked by the kernel; `q.pub`, the root the
  translation allocated to `x`; `q.graph := query q.body q.pub`; `q.pubTyped`. A binder that the
  body never reads is accepted (A5): the translation then fixes no root for it, and the first
  root that the typing context types as a number and that nothing else uses is taken. Needs only
  the translation (`q.T`, `q.toRef_eq`, emitted or rechecked as by `#logic_pairing`).
* **`#logic_graph_sound q`: soundness, needing no schedule fact.** Emits `q.sndAt`, the soundness
  half at the public environment, built by the pairing's emitter on the open term; `q.snd`, the
  closed half, *derived* from it by the `let` rule (`snd_of_open`, A7) unless the closed route
  already emitted one; `q.graphSound`; `q.soundAt`, the user's soundness over numerals (B1).
* **`#logic_graph_covers q [at sch]`: coverage, at a schedule** (the query's stated one by
  default). Needs the schedule's resource growth and leaf progress, and refuses by name without
  them, leaving the first two requests' results in place (A6). Emits `q.cmpAt` (shared across
  schedules), `q.cmpF` derived from it (`cmpF_of_open`, with the realisation premise discharged
  for a number root, A9) unless already there, and `q.graphCovers`, `q.coversAt` (B1), named
  `q.graphCovers_at.<sch>`, `q.coversAt_at.<sch>` at another schedule.

The pairing's emitters run once per half, on the hoisted term `let x := free; q.body` with the
translation's roots moved to its positions; the closed halves follow, so `#logic_derive_claims q`
builds `q.sound` and `q.covered` from the open evidence (A7, A8: see the dependencies of `q.snd`
and `q.cmpF`). The closed-only route (`#logic_pairing`) stays for every query without a graph.
-/

namespace Cleap.Bridge.GraphGen

open Lean Meta Elab
open Cleap.Meta.PairGen

/-- The three commands, recorded as the origins of what they emit. -/
def graphCmd : Name := .mkSimple "#logic_graph"
def soundCmd : Name := .mkSimple "#logic_graph_sound"
def coversCmd : Name := .mkSimple "#logic_graph_covers"

/-- A refusal of one of the three commands. -/
def refuseG {α : Type} (cmd : Name) (msg : MessageData) : MetaM α :=
  throwError m!"{cmd}: {msg}"

/-- The names `#logic_graph q` emits. -/
def graphNames (q : Name) : List Name :=
  [`body, `opened, `pub, `graph, `pubTyped].map (q ++ ·)

/-- Adds a generated definition and records it. -/
def addGenDef (cmd n : Name) (ty val : Expr) : MetaM Unit := do
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  if ty.hasMVar || val.hasMVar then refuseG cmd m!"internal: `{n}` is not fully determined"
  addDecl (Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := val, hints := ReducibilityHints.abbrev,
      safety := DefinitionSafety.safe })
  Cleap.Meta.recordGenerated #[n]
  Cleap.Meta.recordDeclOrigin n cmd

/-- Adds a generated theorem and records its origin. -/
def addGenThm (cmd n : Name) (ty val : Expr) : MetaM Unit := do
  addGenTheorem n ty val
  Cleap.Meta.recordDeclOrigin n cmd

/-- Elaborates `stmt` and `val`, checks one against the other, and adds a generated theorem. -/
def addGenClaim (cmd name : Name) (stmt val : Term) : TermElabM Unit := do
  let ty ← Term.withoutErrToSorry do
    let t ← Term.elabType stmt
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let v ← Term.withoutErrToSorry do
    let v ← Term.elabTermEnsuringType val ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  if ty.hasMVar || v.hasMVar || ty.hasSyntheticSorry || v.hasSyntheticSorry then
    refuseG cmd m!"internal: `{name}` is not fully determined"
  addGenThm cmd name ty v

/-! ## G2.2: the public binder by name (A4, A5) -/

/-- The binder names of the leading unknowns of the query's definition, outermost first (its
skeleton, as the reader reads it: `let x : T := free` binders before anything else). -/
def leadingUnknowns (q : Name) : MetaM (Array Name) := do
  let skel := `LogicSkel ++ q
  let some ci := (← getEnv).find? skel
    | throwError "`{q}` has no skeleton `{skel}` (is it a `@[logic]` definition?)"
  let some v := ci.value? | throwError "`{skel}` has no value"
  let mut v := v
  let mut out := #[]
  repeat
    match v with
    | .letE n _ val b _ =>
      if val.getAppFn.isConstOf ``Logic.free then
        out := out.push n
        v := b
      else break
    | _ => break
  return out

/-- The position of the public binder `x` among the leading unknowns (A4). -/
def publicIndex (q x : Name) : MetaM Nat := do
  let names ← leadingUnknowns q
  match names.toList.idxOf? x with
  | none =>
    refuseG graphCmd m!"`{x}` is not a leading unknown of `{q}` (a binder `let {x} := free` \
      before anything else); its leading unknowns are {names.toList}"
  | some i =>
    if (names.toList.filter (· == x)).length > 1 then
      refuseG graphCmd m!"two leading unknowns of `{q}` are named `{x}`: the name does not \
        determine the public binder"
    return i

/-- The open term of the `i`-th leading unknown, and the proof of `OpenAt`. -/
def openTerm (e : Expr) (i : Nat) : MetaM (Expr × Expr) := do
  let (c, args) ← viewTm e
  unless c == ``Cleap.Source.Tm.let_ do
    refuseG graphCmd m!"internal: the source term has fewer leading unknowns than its definition"
  let (c₁, _) ← viewTm args[3]!
  unless c₁ == ``Cleap.Source.Tm.free do
    refuseG graphCmd m!"internal: a leading binder of the source term is not an unknown"
  unless (← whnf args[2]!).isConstOf ``Cleap.Source.Ty.nat do
    refuseG graphCmd m!"a leading unknown is not a number: outside the fragment of step G2"
  let b := args[4]!
  match i with
  | 0 => return (b, ← mkAppM ``Cleap.Bridge.Graph.OpenAt.here #[b])
  | i + 1 =>
    let (_, pf') ← openTerm b i
    let pf ← mkAppM ``Cleap.Bridge.Graph.OpenAt.there #[pf']
    let ty ← whnf (← inferType pf)
    return (ty.appArg!, pf)

/-- The path, innermost position first, of the `j`-th leading unknown. -/
def unknownPath (j : Nat) : Path := 0 :: List.replicate j 1

/-- The roots of the hoisted term `let x := free; q.body`, from the translation's: the public
unknown's position moves to the front, each private one in front of it one place in, everything
else stays; the public root is `pub`. -/
def hoistRoots (roots : Roots) (i : Nat) (pub : Expr) : Roots := Id.run do
  let mut out : Roots := {}
  for (k, v) in roots.toList do
    let k' := if k == unknownPath i then [0]
      else match (List.range i).find? (fun j => k == unknownPath j) with
        | some j => unknownPath (j + 1)
        | none => k
    out := out.insert k' v
  return out.insert [0] pub

/-- A root for an unknown that the program never reads (A5): the first `[k]` that the typing
context types as a number and that is not the root of anything else. -/
def freshPublicRoot (q : Name) (roots : Roots) : MetaM Expr := do
  let natTy := mkConst ``Nat
  let used := (← roots.toList.mapM fun (_, v) => instantiateMVars v).filter (!·.hasMVar)
  for k in List.range 64 do
    let c ← mkListLit natTy [mkNatLit k]
    let mut clash := false
    for u in used do
      if ← withAtLeastTransparency .default <| isDefEq u c then clash := true
    if clash then continue
    let prop ← mkEq (mkApp (mkConst (q ++ `ctx)) c)
      (← mkAppOptM ``Option.some #[none, some (mkApp (mkConst ``KicsLean.Site.data)
        (mkConst ``KicsLean.TypeCode.nat))])
    let ok ← withAtLeastTransparency .default <| whnf (← mkDecide prop)
    if ok.isConstOf ``true then return c
  refuseG graphCmd m!"the public binder is not read by the program, and no root `[k]` (k < 64) \
    is typed as a number and free"

/-! ## The first request: the graph and its typing -/

/-- **`#logic_graph q public x`.** -/
def runGraph (q x : Name) : TermElabM MessageData := do
  for n in graphNames q do
    if (← getEnv).contains n then
      refuseG graphCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let i ← publicIndex q x
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let target ← prepare q src
  let (Q, pf) ← openTerm src i
  -- The open term, in constructor form (the renaming of a later binder evaluated).
  let Qv ← if i == 0 then pure Q else withTransparency .all <| reduce Q
  let gen : Gen := { src, roots := target.roots, log := ← IO.mkRef #[] }
  let p ← instantiateMVars (← rootAt gen (unknownPath i))
  let (pLit, unread) ← if p.hasMVar then pure (← freshPublicRoot q target.roots, true)
    else pure (← withTransparency .all <| reduce p, false)
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let ctx1 ← mkListLit (mkConst ``Cleap.Source.Ty) [natTy]
  let tmTy := mkApp2 (mkConst ``Cleap.Source.Tm) ctx1 natTy
  let pathTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  addGenDef graphCmd (q ++ `body) tmTy Qv
  let openTy ← mkAppM ``Cleap.Bridge.Graph.OpenAt #[src, mkConst (q ++ `body)]
  addGenThm graphCmd (q ++ `opened) openTy pf
  addGenDef graphCmd (q ++ `pub) pathTy pLit
  addGenDef graphCmd (q ++ `graph)
    (← mkAppM ``KicsLean.Graph.Query #[mkApp (mkConst ``Cleap.Source.Val) natTy])
    (mkApp2 (mkConst ``Cleap.Bridge.Graph.query) (mkConst (q ++ `body)) (mkConst (q ++ `pub)))
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  addGenClaim graphCmd (q ++ `pubTyped)
    (← `($(id `ctx) $(id `pub) = some (KicsLean.Site.data KicsLean.TypeCode.nat))) (← `(by decide))
  let note := if unread then m!" (not read by the program: an unconstrained input, A5)" else m!""
  return m!"#logic_graph {q} public {x}: leading unknown {i}, public root {pLit}{note}\n\
    added: {graphNames q}"

/-! ## The shared set-up of the second and third requests -/

/-- What the evidence requests share: the source, the shared target, the public binder's
position (read off `q.opened`), the hoisted term and its roots, and the public root. -/
structure Setup where
  src : Expr
  target : Target
  hoisted : Expr
  roots : Roots
  pub : Expr
  body : Expr

/-- The position of the public binder: the number of `OpenAt.there` steps of `q.opened`. -/
def openedIndex (q : Name) : MetaM Nat := do
  let some v := (← getConstInfo (q ++ `opened)).value? | throwError "internal: no proof"
  let mut e := v
  let mut i := 0
  while e.isAppOf ``Cleap.Bridge.Graph.OpenAt.there do
    e := e.appArg!
    i := i + 1
  unless e.isAppOf ``Cleap.Bridge.Graph.OpenAt.here do
    throwError "internal: `{q ++ `opened}` is not a chain of `OpenAt` steps"
  return i

def setup (cmd q : Name) : MetaM Setup := do
  let missing := (graphNames q).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG cmd m!"missing {missing}: run `#logic_graph {q} public x` first"
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let target ← prepare q src
  let i ← openedIndex q
  let some body := (← getConstInfo (q ++ `body)).value? | throwError "internal: no body"
  let some pub := (← getConstInfo (q ++ `pub)).value? | throwError "internal: no root"
  let free ← mkAppOptM ``Cleap.Source.Tm.free
    #[mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Source.Ty), mkConst ``Cleap.Source.Ty.nat]
  let hoisted ← mkAppM ``Cleap.Source.Tm.let_ #[free, body]
  return { src, target, hoisted, roots := hoistRoots target.roots i pub, pub, body }

/-! ## The second request: soundness (no schedule fact) -/

def soundNames (q : Name) : List Name := [`sndAt, `graphSound, `soundAt].map (q ++ ·)

/-- **`#logic_graph_sound q`.** -/
def runSound (q : Name) : TermElabM MessageData := do
  for n in soundNames q do
    if (← getEnv).contains n then
      refuseG soundCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let st ← setup soundCmd q
  let missing := ([`good, `typed].map (q ++ ·)).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG soundCmd m!"missing {missing}: the query's generated goodness and typing"
  let logS : RuleLog ← IO.mkRef #[]
  let gen : Gen := { src := st.hoisted, roots := st.roots, log := logS }
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let ctx1 ← mkListLit (mkConst ``Cleap.Source.Ty) [natTy]
  let nilCtx := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Source.Ty)
  let t₁ := mkHoleProg st.pub
  let holeP := mkHoleProg (mkConst (q ++ `pub))
  let (sndTy, sndVal) ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ => do
    withLocalDeclD `hσ (← mkAppM ``KicsLean.Coherent #[σ]) fun hσ => do
      let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
      let envNil ← mkAppOptM ``Cleap.Source.Env.nil #[]
      let env₁ ← mkAppOptM ``Cleap.Source.Env.cons
        #[none, some natTy, some (mkApp2 (mkConst ``Cleap.Bridge.PVal.pval) σ t₁), some envNil]
      let goalTy ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some ctx1, some σ, some env₁, some st.body, some (mkApp (mkConst st.target.T) n)]
      let core ← mkFreshExprMVar (some goalTy)
      emitSnd gen hσ [1] [t₁] n core.mvarId!
      let envPub ← mkAppOptM ``Cleap.Source.Env.cons
        #[none, some natTy, some (mkApp2 (mkConst ``Cleap.Bridge.PVal.pval) σ holeP), some envNil]
      let stmt ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some ctx1, some σ, some envPub, some (mkConst (q ++ `body)), some run]
      let val ← mkAppOptM ``Cleap.Bridge.PairGenRules.Snd.of_eq
        #[none, none, none, none, none, none, some (mkApp (mkConst st.target.toRefEq) n), some core]
      return (← mkForallFVars #[n, σ, hσ] stmt, ← mkLambdaFVars #[n, σ, hσ] val)
  addGenThm soundCmd (q ++ `sndAt) sndTy sndVal
  let sndRules ← logS.get
  -- A7: the closed half, by the `let` rule, unless the closed route emitted one.
  let sndDerived := !(← getEnv).contains (q ++ `snd)
  let sndLine ← if !sndDerived then
      pure m!"{q ++ `snd}: present (closed route), kept; not derived"
    else
      let sndTy ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ => do
        withLocalDeclD `hσ (← mkAppM ``KicsLean.Coherent #[σ]) fun hσ => do
          let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
          let envNil ← mkAppOptM ``Cleap.Source.Env.nil #[]
          let stmt ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
            #[some nilCtx, some σ, some envNil, some st.src, some run]
          mkForallFVars #[n, σ, hσ] stmt
      let val ← mkAppM ``Cleap.Bridge.Graph.snd_of_open
        #[mkConst (q ++ `opened), mkConst (q ++ `sndAt)]
      addGenThm soundCmd (q ++ `snd) sndTy val
      pure m!"{q ++ `snd}: derived from {q ++ `sndAt} by the `let` rule (snd_of_open)"
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  addGenClaim soundCmd (q ++ `graphSound)
    (← `(KicsLean.Graph.GraphSound $(id `graph)
      (Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphSound_of_sndAt $(id `good) $(id `typed) $(id `sndAt)))
  addGenClaim soundCmd (q ++ `soundAt)
    (← `(∀ (x : Nat) (σ : KicsLean.Valuation) (v : Cleap.Source.Val .nat),
      Cleap.Bridge.PVal.gval (σ (.prog $(id `pub))) = Cleap.Source.Val.ofNat x →
      Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView σ v →
      Cleap.Bridge.Graph.numGraph $(id `body) x v))
    (← `(fun _ _ _ hx hr => Cleap.Bridge.Graph.soundAt_of_graphSound $(id `graphSound) hx hr))
  return m!"#logic_graph_sound {q}: public root {st.pub}\n\
    {q ++ `sndAt}: {sndRules.size} rule applications: {histogram sndRules}\n{sndLine}\n\
    added: {soundNames q ++ (if sndDerived then [q ++ `snd] else [])}"

/-! ## The third request: coverage, at a schedule -/

/-- The names of the coverage claims at `sched` (B7.1's convention). -/
def coverNames (q sched stated : Name) : Name × Name :=
  if sched == stated then (q ++ `graphCovers, q ++ `coversAt)
  else ((q ++ `graphCovers_at) ++ sched, (q ++ `coversAt_at) ++ sched)

/-- `NatOnly q.ctx`: the query's generated `q.natOnly` when it exists, otherwise proved here by
unfolding the context's tables (as `#logic_derive_claims` proves it), without a declaration. -/
def natOnlyTerm (q : Name) : TermElabM Term := do
  if (← getEnv).contains (q ++ `natOnly) then return mkCIdent (q ++ `natOnly)
  let tables ← ctxTables (q ++ `ctxR) #[]
  let ids : Array Ident := (#[q ++ `ctx] ++ tables).map mkCIdent
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  `((show Cleap.Bridge.PairComplete.NatOnly $(mkCIdent (q ++ `ctx)) from by
      intro p s h
      simp only [$lemmas,*] at h
      repeat' (first | (cases h; done) | (cases h; rfl) | split at h)))

/-- **`#logic_graph_covers q [at sch]`.** -/
def runCovers (q : Name) (sched? : Option Name) : TermElabM MessageData := do
  let stated ← Cleap.Meta.statedSchedule q
  let sched := sched?.getD stated
  let (gcName, caName) := coverNames q sched stated
  for n in [gcName, caName] do
    if (← getEnv).contains n then
      refuseG coversCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let st ← setup coversCmd q
  let missing := ([`R, `good, `typed, `keyCons, `legal, `bbranching].map (q ++ ·)).filter
    (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG coversCmd m!"missing {missing}: the query's generated discovery evidence"
  let (res?, leaf?) ← Cleap.Meta.scheduleFacts sched
  let (some hR, some hP) := (res?, leaf?)
    | let lacks ← Cleap.Meta.scheduleLacks sched
      refuseG coversCmd m!"the schedule `{sched}` has no registered {" and no ".intercalate lacks} \
        (`@[logic_schedule_fact]`): coverage is refused; the graph and its soundness do not need it"
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let ctx1 ← mkListLit (mkConst ``Cleap.Source.Ty) [natTy]
  let nilCtx := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Source.Ty)
  let pathTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let S := mkConst (q ++ `ctx)
  let tnil ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.nil #[]
  -- The completeness half at the public environment, shared across schedules.
  let cmpAtNew := !(← getEnv).contains (q ++ `cmpAt)
  let cmpFNew := !(← getEnv).contains (q ++ `cmpF)
  let cmpLine ← if !cmpAtNew then
      unless Cleap.Meta.findIn Cleap.Meta.declOriginExt (← getEnv) (q ++ `cmpAt) == some coversCmd do
        refuseG coversCmd m!"`{q ++ `cmpAt}` exists and was not generated by this command"
      pure m!"{q ++ `cmpAt}: reused"
    else
      let logC : RuleLog ← IO.mkRef #[]
      let genC : Gen := { src := st.hoisted, roots := st.roots, log := logC }
      let t₁ := mkHoleProg st.pub
      let R₁ ← mkListLit pathTy [st.pub]
      let τ₁ ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.cons #[none, some t₁, some tnil]
      let core ← mkFreshExprMVar (some (← mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some ctx1, some S, some R₁, some τ₁, some st.body, some (mkConst st.target.T)]))
      emitCmpF genC [1] core.mvarId!
      let holeP := mkHoleProg (mkConst (q ++ `pub))
      let cmpTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
        let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
        let Rpub ← mkListLit pathTy [mkConst (q ++ `pub)]
        let τpub ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.cons #[none, some holeP, some tnil]
        mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some ctx1, some S, some Rpub, some τpub, some (mkConst (q ++ `body)),
            some (← mkLambdaFVars #[n] run)]
      let cmpVal ← mkAppOptM ``Cleap.Bridge.PairGenRules.CmpF.of_eq
        #[none, none, none, none, none, none, none, some (mkConst st.target.toRefEq), some core]
      addGenThm coversCmd (q ++ `cmpAt) cmpTy cmpVal
      let rs ← logC.get
      pure m!"{q ++ `cmpAt}: {rs.size} rule applications: {histogram rs}"
  -- A7, A9: the closed half, by the `let` rule, unless the closed route emitted one.
  let cmpFLine ← if !cmpFNew then
      pure m!"{q ++ `cmpF}: present, kept; not derived"
    else
      let rnil := mkApp (mkConst ``List.nil [0]) pathTy
      let cmpTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
        let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
        mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some nilCtx, some S, some rnil, some tnil, some st.src, some (← mkLambdaFVars #[n] run)]
      let hRz ← mkAppM ``Cleap.Bridge.Graph.realizes_nat #[mkConst (q ++ `pubTyped)]
      let val ← mkAppM ``Cleap.Bridge.Graph.cmpF_of_open
        #[mkConst (q ++ `opened), hRz, mkConst (q ++ `cmpAt)]
      addGenThm coversCmd (q ++ `cmpF) cmpTy val
      pure m!"{q ++ `cmpF}: derived from {q ++ `cmpAt} by the `let` rule (cmpF_of_open, realisation \
        premise realizes_nat)"
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let hS ← natOnlyTerm q
  addGenClaim coversCmd gcName
    (← `(KicsLean.Graph.GraphCovers
      (Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub))) $(id `graph)
      (Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphCovers_of_cmpAt $(mkCIdent hR) $(mkCIdent hP) $(id `R) $(id `cmpAt)
      $hS $(id `pubTyped) $(id `good) $(id `typed) $(id `keyCons) $(id `legal)
      $(id `bbranching)))
  addGenClaim coversCmd caName
    (← `(∀ (x : Nat) (v : Cleap.Source.Val .nat), Cleap.Bridge.Graph.numGraph $(id `body) x v →
      ∃ σ, Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub)) σ ∧
        σ (.prog $(id `pub)) = Cleap.Tests.AtomSurface.gn x ∧
        Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $(id `L) Cleap.Bridge.scalarView σ v))
    (← `(fun _ _ hg => Cleap.Bridge.Graph.coversAt_of_graphCovers $hS $(id `pubTyped)
      $(mkCIdent gcName) hg))
  return m!"#logic_graph_covers {q} at {sched}: public root {st.pub}\n{cmpLine}\n{cmpFLine}\n\
    added: {(if cmpAtNew then [q ++ `cmpAt] else []) ++ (if cmpFNew then [q ++ `cmpF] else []) ++
      [gcName, caName]}"

/-! ## The commands -/

/-- `#logic_graph q public x`: the graph of the query `q`, its public binder named (G2.2). -/
syntax (name := logicGraph) "#logic_graph " ident (" public " ident)? : command
/-- `#logic_graph_sound q`: the graph's soundness (G2.3). -/
syntax (name := logicGraphSound) "#logic_graph_sound " ident : command
/-- `#logic_graph_covers q [at sch]`: the graph's coverage at a schedule (G2.3). -/
syntax (name := logicGraphCovers) "#logic_graph_covers " ident (" at " ident)? : command

/-- Runs one request atomically: a refusal restores the environment and the messages. -/
def atomically (act : TermElabM MessageData) : Command.CommandElabM Unit := do
  let env₀ ← getEnv
  let msgs₀ := (← get).messages
  try
    let msg ← Command.liftTermElabM act
    logInfo msg
  catch e =>
    setEnv env₀
    modify fun st => { st with messages := msgs₀ }
    throw e

@[command_elab logicGraph] def elabLogicGraph : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  if stx[2].isNone then
    let names ← Command.liftTermElabM (leadingUnknowns q)
    throwError m!"{graphCmd}: name the public binder: `#logic_graph {q} public x`, `x` one of the \
      leading unknowns {names.toList} (A4 of doc/TASK-G2.md: position decides nothing)"
  atomically (runGraph q stx[2][1].getId)

@[command_elab logicGraphSound] def elabLogicGraphSound : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  atomically (runSound q)

@[command_elab logicGraphCovers] def elabLogicGraphCovers : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  let sched? ← if stx[2].isNone then pure none
    else do
      let n ← Command.liftTermElabM
        (realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := `ident) stx[2][1]))
      pure (some n)
  atomically (runCovers q sched?)

end Cleap.Bridge.GraphGen
