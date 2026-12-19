import Cleap.Meta.PairGen
import Cleap.Bridge.Graph

/-!
# Cleap.Bridge.GraphGen: the generated graph theorem of one query (step G1.3)

Metaprogram module. doc/TASK-G1.md G1.3, Y1. `#logic_graph q`, for a number query `q` whose source
term is `let x := free; body` (`x` is the public number root, X1), after `#logic_pairing q` and
`#logic_derive_claims q`, emits:

* `q.body : Tm [.nat] .nat` and `q.pub : List Nat`, the body and the public root that the pairing's
  translation allocated to `x`; `q.graph : Query (Val .nat)`, the query with its source graph
  (`Cleap.Bridge.Graph.query`, X2, X9);
* `q.sndAt`: the soundness half of the pairing at the public environment,
  `∀ n σ, Coherent σ → Snd σ (.cons (pval σ (hole (prog q.pub))) .nil) q.body (q.L n root).toRef`;
* `q.cmpAt`: the completeness half there, `CmpF q.ctx [q.pub] (.cons (hole (prog q.pub)) .nil)
  q.body fun n => (q.L n root).toRef`;
* `q.pubTyped : q.ctx q.pub = some (.data .nat)`;
* `q.graphSound`, `q.graphCovers`: the two statements of X3 at the query's stated schedule, each one
  application of its universal theorem (`graphSound_of_sndAt`, `graphCovers_of_cmpAt`) to generated
  arguments.

The two halves are built by the pairing's own emitters (`emitSnd`, `emitCmpF`), started below the
`let` that binds the public root instead of at the whole term: the pairing of the whole term proves
the same rules one level up, and its `let` hides which value the public root took. Refused: a query
whose term is not `let x := free; …` over a number, a body that drops `x`, and a request without
the evidence of `#logic_derive_claims` or without the schedule's two facts.
-/

namespace Cleap.Bridge.GraphGen

open Lean Meta Elab
open Cleap.Meta.PairGen

/-- The command, recorded as the origin of what it emits. -/
def graphCmd : Name := .mkSimple "#logic_graph"

/-- A refusal of `#logic_graph`. -/
def refuseG {α : Type} (msg : MessageData) : MetaM α :=
  throwError m!"#logic_graph: {msg}"

/-- The names `#logic_graph q` emits. -/
def graphNames (q : Name) : List Name :=
  [`body, `pub, `graph, `sndAt, `cmpAt, `pubTyped, `graphSound, `graphCovers].map (q ++ ·)

/-- Adds a generated definition and records it. -/
def addGenDef (n : Name) (ty val : Expr) : MetaM Unit := do
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  if ty.hasMVar || val.hasMVar then refuseG m!"internal: `{n}` is not fully determined"
  addDecl (Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := val, hints := ReducibilityHints.abbrev,
      safety := DefinitionSafety.safe })
  Cleap.Meta.recordGenerated #[n]
  Cleap.Meta.recordDeclOrigin n graphCmd

/-- Elaborates `stmt` and `val`, checks one against the other, and adds a generated theorem. -/
def addGenClaim (name : Name) (stmt val : Term) : TermElabM Unit := do
  let ty ← Term.withoutErrToSorry do
    let t ← Term.elabType stmt
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let v ← Term.withoutErrToSorry do
    let v ← Term.elabTermEnsuringType val ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  if ty.hasMVar || v.hasMVar || ty.hasSyntheticSorry || v.hasSyntheticSorry then
    refuseG m!"internal: `{name}` is not fully determined"
  addGenTheorem name ty v
  Cleap.Meta.recordDeclOrigin name graphCmd

/-- **The request.** -/
def runGraph (q : Name) : TermElabM MessageData := do
  for n in graphNames q do
    if (← getEnv).contains n then
      refuseG m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let missing := ([`good, `typed, `keyCons, `legal, `bbranching, `natOnly, `R].map (q ++ ·)).filter
    (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG m!"missing {missing}: run `#logic_pairing {q}` and `#logic_derive_claims {q}` first"
  let sched ← Cleap.Meta.statedSchedule q
  let (res?, leaf?) ← Cleap.Meta.scheduleFacts sched
  let (some hR, some hP) := (res?, leaf?)
    | refuseG m!"the schedule `{sched}` lacks a registered resource growth or leaf progress \
        (`@[logic_schedule_fact]`)"
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let target ← prepare q src
  -- The shape `let x := free; body`, `x` a number.
  let (c, args) ← viewTm src
  unless c == ``Cleap.Source.Tm.let_ do
    refuseG m!"the source term is not `let x := free; …`: its head is `{c}`"
  let (c₁, _) ← viewTm args[3]!
  unless c₁ == ``Cleap.Source.Tm.free do
    refuseG m!"the first `let` binds `{c₁}`, not an unknown: no public root"
  unless (← whnf args[2]!).isConstOf ``Cleap.Source.Ty.nat do
    refuseG m!"the public root is not a number"
  if ← isNZero args[4]! then refuseG m!"the body drops the public root"
  let body ← instantiateMVars args[4]!
  let logS : RuleLog ← IO.mkRef #[]
  let gen : Gen := { src, roots := target.roots, log := logS }
  let p ← rootAt gen [0]
  -- The public root as a literal path, for `q.pub` and the report.
  let pLit ← withTransparency .all <| reduce p
  let some t₁ ← fuelFree gen [0] args[3]! []
    | refuseG m!"internal: the public root's target depends on the fuel"
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let ctx1 ← mkListLit (mkConst ``Cleap.Source.Ty) [natTy]
  let tmTy := mkApp2 (mkConst ``Cleap.Source.Tm) ctx1 natTy
  let pathTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  addGenDef (q ++ `body) tmTy body
  addGenDef (q ++ `pub) pathTy pLit
  addGenDef (q ++ `graph)
    (← mkAppM ``KicsLean.Graph.Query #[mkApp (mkConst ``Cleap.Source.Val) natTy])
    (mkApp2 (mkConst ``Cleap.Bridge.Graph.query) (mkConst (q ++ `body)) (mkConst (q ++ `pub)))
  let holeP := mkApp (mkConst ``KicsLean.N.L.hole) (mkApp (mkConst ``KicsLean.ID.prog) (mkConst (q ++ `pub)))
  -- Soundness at the public environment.
  let (sndTy, sndVal) ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ => do
    withLocalDeclD `hσ (← mkAppM ``KicsLean.Coherent #[σ]) fun hσ => do
      let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
      let envNil ← mkAppOptM ``Cleap.Source.Env.nil #[]
      let env₁ ← mkAppOptM ``Cleap.Source.Env.cons
        #[none, some natTy, some (mkApp2 (mkConst ``Cleap.Bridge.PVal.pval) σ t₁), some envNil]
      let goalTy ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some ctx1, some σ, some env₁, some body, some (mkApp (mkConst target.T) n)]
      let core ← mkFreshExprMVar (some goalTy)
      emitSnd gen hσ [1] [t₁] n core.mvarId!
      let envPub ← mkAppOptM ``Cleap.Source.Env.cons
        #[none, some natTy, some (mkApp2 (mkConst ``Cleap.Bridge.PVal.pval) σ holeP), some envNil]
      let stmt ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some ctx1, some σ, some envPub, some (mkConst (q ++ `body)), some run]
      let val ← mkAppOptM ``Cleap.Bridge.PairGenRules.Snd.of_eq
        #[none, none, none, none, none, none, some (mkApp (mkConst target.toRefEq) n), some core]
      return (← mkForallFVars #[n, σ, hσ] stmt, ← mkLambdaFVars #[n, σ, hσ] val)
  addGenTheorem (q ++ `sndAt) sndTy sndVal
  Cleap.Meta.recordDeclOrigin (q ++ `sndAt) graphCmd
  let sndRules ← logS.get
  -- Completeness at the public environment.
  let logC : RuleLog ← IO.mkRef #[]
  let genC : Gen := { src, roots := target.roots, log := logC }
  let S := mkConst (q ++ `ctx)
  let R₁ ← mkListLit pathTy [p]
  let tnil ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.nil #[]
  let τ₁ ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.cons #[none, some t₁, some tnil]
  let core ← mkFreshExprMVar (some (← mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
      #[some ctx1, some S, some R₁, some τ₁, some body, some (mkConst target.T)]))
  emitCmpF genC [1] core.mvarId!
  let cmpTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
    let Rpub ← mkListLit pathTy [mkConst (q ++ `pub)]
    let τpub ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.cons #[none, some holeP, some tnil]
    mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
      #[some ctx1, some S, some Rpub, some τpub, some (mkConst (q ++ `body)),
        some (← mkLambdaFVars #[n] run)]
  let cmpVal ← mkAppOptM ``Cleap.Bridge.PairGenRules.CmpF.of_eq
    #[none, none, none, none, none, none, none, some (mkConst target.toRefEq), some core]
  addGenTheorem (q ++ `cmpAt) cmpTy cmpVal
  Cleap.Meta.recordDeclOrigin (q ++ `cmpAt) graphCmd
  let cmpRules ← logC.get
  -- The public root's type, and the two statements.
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  addGenClaim (q ++ `pubTyped)
    (← `($(id `ctx) $(id `pub) = some (KicsLean.Site.data KicsLean.TypeCode.nat))) (← `(by decide))
  addGenClaim (q ++ `graphSound)
    (← `(KicsLean.Graph.GraphSound $(id `graph)
      (Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphSound_of_sndAt $(id `good) $(id `typed) $(id `sndAt)))
  addGenClaim (q ++ `graphCovers)
    (← `(KicsLean.Graph.GraphCovers
      (Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub))) $(id `graph)
      (Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphCovers_of_cmpAt $(mkCIdent hR) $(mkCIdent hP) $(id `R) $(id `cmpAt)
      $(id `natOnly) $(id `pubTyped) $(id `good) $(id `typed) $(id `keyCons) $(id `legal)
      $(id `bbranching)))
  return m!"#logic_graph {q} at {sched}: public root {pLit}\n\
    {q ++ `sndAt}: {sndRules.size} rule applications: {histogram sndRules}\n\
    {q ++ `cmpAt}: {cmpRules.size} rule applications: {histogram cmpRules}\n\
    added: {graphNames q}"

/-- `#logic_graph q`: the graph of the query `q` and its two theorems (G1.3). Atomic. -/
syntax (name := logicGraph) "#logic_graph " ident : command

@[command_elab logicGraph] def elabLogicGraph : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  let env₀ ← getEnv
  let msgs₀ := (← get).messages
  try
    let msg ← Command.liftTermElabM (runGraph q)
    logInfo msg
  catch e =>
    setEnv env₀
    modify fun st => { st with messages := msgs₀ }
    throw e

end Cleap.Bridge.GraphGen
