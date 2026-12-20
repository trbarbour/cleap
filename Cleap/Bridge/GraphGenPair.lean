import Cleap.Bridge.GraphGen
import Cleap.Bridge.GraphPair
import Cleap.Bridge.Binder
import Cleap.Meta.PairEnvEmit

/-!
# Cleap.Bridge.GraphGenPair: the graph requests for a public pair (step G4.1, G4.2)

doc/TASK-G4.md M2–M4; Fable's ruling on G4 (1f); doc/TASK-G6.md U5. The three requests of
`Cleap.Bridge.GraphGen` (`#logic_graph`, `#logic_graph_sound`, `#logic_graph_covers`) for a query whose
one public binder is a pair, read by the joint readers of step V11, and **the commands' only
elaborators** (step G6.3): `#logic_graph` takes the pair route when a public binder has pair type
(`pairRoute?`) and the number route of `GraphGen` otherwise, and records the route
(`graphRouteExt`); the other two follow the recorded route. Since step G6.3 the joint readers are
reusable-bridge modules of the library; this module stays apart from `GraphGen` only because it builds
on them.

* `#logic_graph q public p`, `p` the query's first leading unknown, of pair type, and its only
  public binder: `q.sel`, `q.body`, `q.opened` (kernel-checked), `q.pub`, `q.env` (the pair binder's
  decoder `pairAt`, the realisation of `#logic_pair_source` by `rfl`), `q.envReads`, `q.graph` (`envQuery`), `q.pubTyped`. A pair among
  several public binders is refused by name (G4.6).
* `#logic_graph_sound q`: `q.graphSound` (`graphSound_of_readers`), the user's `q.soundAt` (`soundAt_binders`, D2), and the
  closed `q.soundOfGraph` by hiding the input (V11's statement).
* `#logic_graph_covers q [at sch]`: `q.graphCovers` (`graphCovers_of_readers`, with `Keeps` from the
  readers), the user's `q.coversAt` (`coversAt_pair`, D2), and the closed `q.coveredOfGraph`.

The readers are built once, by `Cleap.Meta.PairEnvEmit.jointPartsOf`, from the same parts as the
query's registered source theorem (`q.guard_shape` must exist: run `#logic_pair_source q` first).
-/

namespace Cleap.Bridge.GraphGenPair

open Lean Meta Elab
open Cleap.Meta.PairGen
open Cleap.Bridge.GraphGen
open Cleap.Meta.Messages (Report)

/-! ## G4: a public pair, read by the joint readers (G4.1, G4.2; Fable's ruling 1f)

A query `let p : N × N := free; c &> e` whose one binding is public and is the pair: the joint
route of `#logic_pair_source` (V11) reads it, and the graph requests build the same readers
(`Cleap.Meta.PairEnvEmit.jointPartsOf`) and instantiate the reader theorems of
`Cleap.Bridge.GraphPair`. Nothing about the query is proved by hand. -/

/-- The names of the first request for a public pair. -/
def pairGraphNames (q : Name) : List Name :=
  [`sel, `body, `opened, `pub, `env, `envReads, `graph, `pubTyped, `real, `realTyped, `realNodup,
    `envReal].map (q ++ ·)

/-- **The route of a query's graph** (step G6.3), recorded by `#logic_graph` with its declarations
(so a rolled-back request leaves none), read by `#logic_graph_sound` and `#logic_graph_covers`. The
route is decided by the public binders' types, not by which declarations exist. -/
inductive GraphRoute where
  /-- Named number inputs (`NumSel`, steps G2, G3). -/
  | numbers
  /-- One public pair (step G4). -/
  | pair
  deriving Inhabited, BEq, Repr

initialize graphRouteExt : Cleap.Meta.MapExt GraphRoute ←
  Cleap.Meta.registerMapExt `Cleap.Bridge.GraphGenPair.graphRouteExt

/-- Records the route of `q`'s graph. -/
def recordRoute (q : Name) (r : GraphRoute) : CoreM Unit :=
  modifyEnv (graphRouteExt.addEntry · (q, r))

/-- The route `#logic_graph` recorded for `q`, if any. -/
def routeOf? (q : Name) : CoreM (Option GraphRoute) :=
  return Cleap.Meta.findIn graphRouteExt (← getEnv) q

/-- **What a graph record's public input is** (step M1): one public pair (the joint route, G4), or
one public number, the query's first leading unknown (the number route). -/
inductive RecordKind where
  | pair
  | number
  deriving Inhabited, BEq, Repr

/-- **The record of a query's graph** (step R2, B12 of doc/TASK-R2.md): the names of the generated
declarations a consumer of the graph reads, so that it does not rebuild the joint readers. The
graph's meaning (context, public root, environment, body, opening) is kept apart from the evidence
the consumer's proofs depend on (the environment reads the interface, the root's typing, the
realisation of the binder). Written by `#logic_graph` in the same atomic step as its declarations,
so a rolled-back request leaves no record; read by `#logic_neg_table`. -/
structure GraphRecord where
  /-- Meaning: the typing context of the program. -/
  ctx : Name
  /-- Meaning: the public root. -/
  pub : Name
  /-- Meaning: the environment of the body. -/
  env : Name
  /-- Meaning: the opened body. -/
  body : Name
  /-- Meaning: the opening of the source at the public binder. -/
  opened : Name
  /-- Evidence: the environment reads only the interface. -/
  envReads : Name
  /-- Evidence: the public root's typing. -/
  pubTyped : Name
  /-- Evidence: the realisation of the binder, its typing, its roots without duplicates, and the
  environment as the realisation's. -/
  real : Name
  realTyped : Name
  realNodup : Name
  envReal : Name
  /-- The kind of the public input (step M1). For a number the realisation is one free number at
  the public root, derived by the consumer (`Real.free` with `decide`/`rfl` evidence), so the
  realisation's fields are not named (`Name.anonymous`): there are no joint readers to rebuild. -/
  kind : RecordKind := .pair
  deriving Inhabited, BEq, Repr

initialize graphRecordExt : Cleap.Meta.MapExt GraphRecord ←
  Cleap.Meta.registerMapExt `Cleap.Bridge.GraphGenPair.graphRecordExt

/-- The record `#logic_graph` wrote for `q`'s public pair. -/
def pairRecord (q : Name) : GraphRecord :=
  { ctx := q ++ `ctx, pub := q ++ `pub, env := q ++ `env, body := q ++ `body, opened := q ++ `opened,
    envReads := q ++ `envReads, pubTyped := q ++ `pubTyped, real := q ++ `real,
    realTyped := q ++ `realTyped, realNodup := q ++ `realNodup, envReal := q ++ `envReal }

/-- The record `#logic_graph` writes for `q`'s one public number (step M1): the meaning fields name
the number route's declarations; the realisation is derived by the consumer. -/
def numberRecord (q : Name) : GraphRecord :=
  { ctx := q ++ `ctx, pub := q ++ `pub, env := .anonymous, body := q ++ `body, opened := q ++ `opened,
    envReads := .anonymous, pubTyped := q ++ `pubTyped, real := .anonymous,
    realTyped := .anonymous, realNodup := .anonymous, envReal := .anonymous, kind := .number }

/-- Records the graph of `q`. -/
def writeRecord (q : Name) (r : GraphRecord) : CoreM Unit :=
  modifyEnv (graphRecordExt.addEntry · (q, r))

/-- The record of `q`'s graph, if `#logic_graph` wrote one (and it was kept). -/
def recordOf? (q : Name) : CoreM (Option GraphRecord) :=
  return Cleap.Meta.findIn graphRecordExt (← getEnv) q

/-- Is this query on the public-pair route (its `#logic_graph` recorded the pair route)? Used by
step R1's `#logic_neg_table`. -/
def isPairRoute (q : Name) : CoreM Bool :=
  return (← routeOf? q) matches some .pair

/-- **The joint readers for a graph request** (step G6.4, T3): `jointPartsOf`, whose refusals carry
the graph command's name, not `#logic_pair_source`'s: a recognised request fails with its own
command's error. -/
def jointPartsFor (cmd q : Name) : TermElabM Cleap.Meta.PairEnvEmit.JointParts := do
  try Cleap.Meta.PairEnvEmit.jointPartsOf q
  catch
    | .error ref msg =>
      let s ← msg.toString
      let pre := "#logic_pair_source: "
      let body := if s.startsWith pre then s.drop pre.length else s
      throw (.error ref m!"{cmd}: the pair's joint readers (as for `#logic_pair_source`) refuse: {body}")
    | e => throw e

/-- The input of the user's statement: the pair `(k, j)`. -/
def pairInput : TermElabM Term :=
  `(Cleap.Source.Val.pair (Cleap.Source.Val.ofNat k) (Cleap.Source.Val.ofNat j))

/-- **`#logic_graph q public p`, for a public pair.** -/
def runGraphPair (q : Name) (x : Name) (j : Nat) (src : Expr) : TermElabM Report := do
  for n in pairGraphNames q do
    if (← getEnv).contains n then
      refuseG graphCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let jp ← jointPartsFor graphCmd q
  unless jp.nb == 1 && j == 0 do
    refuseG graphCmd m!"a public pair is read only as the one shared binding of the query (step G4): \
      `{q}` has {jp.nb} shared binding(s)"
  let root ← allocRoot q j x
  unless root == jp.root do
    refuseG graphCmd m!"the joint route reads the pair at {jp.root}, but the lifted program allocated \
      `{x}` at {root}"
  let (c, args) ← viewTm src
  unless c == ``Cleap.Source.Tm.let_ do refuseG graphCmd m!"internal: no leading binder"
  let B := args[4]!
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let pairTy : Term ← `(Cleap.Source.Ty.pair Cleap.Source.Ty.nat Cleap.Source.Ty.nat)
  addGenDefT graphCmd (q ++ `sel) (← `(Cleap.Bridge.Graph.Sel)) (← `([⟨0, $pairTy⟩]))
  addGenDefT graphCmd (q ++ `body) (← `(Cleap.Source.Tm [$pairTy] $pairTy)) (← Lean.Elab.Term.exprToSyntax B)
  addGenClaim graphCmd (q ++ `opened)
    (← `(Cleap.Bridge.Graph.OpenAt $(id `sel) $(← Lean.Elab.Term.exprToSyntax src) $(id `body)))
    (← `(Cleap.Bridge.Graph.OpenAt.pub (Cleap.Bridge.Graph.OpenAt.done _)))
  addGenDef graphCmd (q ++ `pub) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) (toExpr root)
  -- `q.env` and `q.graph` are bundles: the pair hole's reading carries the pair's `Faithful` instance
  -- (whose injectivity proof uses `propext`), and the query carries its invariance proof. Since step
  -- G6.3 (Fable's ruling on the owner scan) `q.env` is stated by the pair binder's decoder `pairAt`,
  -- not by the realisation `Real.env` of the joint readers: the class `HoleScalar` (whose pair
  -- instance lives in the owner's bridge part) stays out of every registered statement. The joint
  -- readers' environment is the same by `rfl` (the proofs below rely on it).
  addGenDefT graphCmd (q ++ `env)
    (← `(Nat → KicsLean.Valuation → Cleap.Source.Env [$pairTy]))
    (← `(fun _ σ => Cleap.Source.Env.cons (Cleap.Bridge.Graph.pairAt σ $(id `pub)) Cleap.Source.Env.nil))
    (bundle := true)
  addGenClaim graphCmd (q ++ `envReads)
    (← `(Cleap.Bridge.Graph.EnvReads (Cleap.Bridge.Graph.iface $(id `pub)) $(id `env)))
    (← `(Cleap.Bridge.Graph.envReads_real $(jp.real) (by decide)))
  addGenDefT graphCmd (q ++ `graph) (← `(KicsLean.Graph.Query (Cleap.Source.Val $pairTy)))
    (← `(Cleap.Bridge.Graph.envQuery (Cleap.Bridge.Graph.iface $(id `pub)) $(id `env)
      $(id `envReads) $(id `body))) (bundle := true)
  addGenClaim graphCmd (q ++ `pubTyped)
    (← `($(id `ctx) $(id `pub) = some (KicsLean.Site.data (.prod .nat .nat)))) (← `(by decide))
  -- R2.5 (B12): the realisation of the binder, generated here so that the graph's record names it
  -- and no consumer rebuilds the joint readers.
  addGenDefT graphCmd (q ++ `real)
    (← `(Cleap.Bridge.PairEnvKit.Real
      (Cleap.Bridge.PairEnv.Binds.nil.snoc (Cleap.Source.Tm.free : Cleap.Source.Tm [] $pairTy))))
    jp.real (bundle := true)
  addGenClaim graphCmd (q ++ `realTyped) (← `($(id `real).Typed $(id `ctx))) (← `(by decide))
  addGenClaim graphCmd (q ++ `realNodup) (← `($(id `real).roots.Nodup)) (← `(by decide))
  addGenClaim graphCmd (q ++ `envReal) (← `(∀ σ, $(id `env) 0 σ = $(id `real).env σ))
    (← `(fun _ => rfl))
  -- U1.4: the readable graph at the decoded pair `(k, j)`, when the body is in the fragment.
  let k := mkIdent `k
  let jj := mkIdent `j
  let why? ← emitGraphIff graphCmd q #[k, jj]
    (← `((Cleap.Source.Val.pair (Cleap.Source.Val.ofNat $k) (Cleap.Source.Val.ofNat $jj), ())))
    [SVal.pair (.num ⟨k.raw⟩) (.num ⟨jj.raw⟩)] (← bodyResTy q)
  let iffLine ← graphIffLine q "(k, j)" why?
  return {
    short := (← graphShort q [(x, j)]) ++ m!"\n" ++ iffLine, long := m!"#logic_graph {q}: 1 public binder, a pair (step G4; the joint route):\n  \
    {x}: leading unknown 0, root {root}, read by the pair hole (`Cleap.Bridge.Graph.pairAt`)\n\
    private leading unknowns: []\n\
    readers: the joint readers of `#logic_pair_source`, keyed by `{q ++ `guard_shape}`; the \
    environment reads only the public root (`{q ++ `envReads}`)\n\
    {iffLine}\n\
    added: {pairGraphNames q ++ (if why?.isNone then [q ++ `graph_iff] else [])}" }

/-- **`#logic_graph_sound q`, for a public pair.** -/
def runSoundPair (q : Name) : TermElabM Report := do
  let names := [`graphSound, `soundAt, `soundOfGraph].map (q ++ ·)
  for n in names do
    if (← getEnv).contains n then
      refuseG soundCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let missing := ([`good, `typed].map (q ++ ·)).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do refuseG soundCmd m!"missing {missing}: the query's generated evidence"
  let jp ← jointPartsFor soundCmd q
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  addGenClaim soundCmd (q ++ `graphSound)
    (← `(KicsLean.Graph.GraphSound $(id `graph)
      (Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphSound_of_readers $(id `envReads) $(id `good) $(id `typed)
      $(jp.hP) $(jp.sG) $(jp.sR)))
  let u ← pairInput
  addGenClaim soundCmd (q ++ `soundAt)
    (← `(∀ (k j : Nat) (σ : KicsLean.Valuation) v, Cleap.Bridge.Graph.pairAt σ $(id `pub) = $u →
      Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView σ v →
      Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) ($u, ()) v))
    (← `(fun k j σ v h => Cleap.Bridge.Graph.soundAt_binders $(id `envReads) (s := $(id `sel))
      (Cleap.Bridge.Graph.pairBinders $(id `pub)) (fun _ => rfl) $(id `graphSound)
      _ σ v (congrArg (·, ()) h)))
  addGenClaim soundCmd (q ++ `soundOfGraph)
    (← `(Cleap.Bridge.SourceSound $(id `ctx) $(← Lean.Elab.Term.exprToSyntax src) Cleap.Bridge.scalarView $(id `L)))
    (← `(Cleap.Bridge.Graph.sourceSound_of_graphSound_real $(jp.real) $(id `envReads) $(id `graphSound)))
  let read? ← emitReadIf soundCmd q (q ++ `soundAt) "the same"
  let readLine := match read? with | some (_, l) => l | none => m!""
  return {
    short := m!"#logic_graph_sound {q}:\n  {← declText (q ++ `soundAt)}: at each public \
      input, every result the search represents is in the graph; it holds at every schedule\n  \
      {← declText (q ++ `soundOfGraph)}: the closed soundness, by hiding the input" ++ readLine,
    long := m!"#logic_graph_sound {q}: a public pair at {jp.root}; one application of \
    `Cleap.Bridge.Graph.graphSound_of_readers` to the joint readers\n\
    {q ++ `soundOfGraph}: the closed source soundness, by hiding the input \
    (`sourceSound_of_graphSound_real`)\n\
    added: {names ++ (read?.map (·.1)).toList}" }

/-- **`#logic_graph_covers q [at sch]`, for a public pair.** -/
def runCoversPair (q : Name) (sched? : Option Name) : TermElabM Report := do
  let stated ← Cleap.Meta.statedSchedule q
  let sched := sched?.getD stated
  let (gcName, caName) := coverNames q sched stated
  let cgName := if sched == stated then q ++ `coveredOfGraph else (q ++ `coveredOfGraph_at) ++ sched
  for n in [gcName, caName, cgName] do
    if (← getEnv).contains n then
      refuseG coversCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let missing := ([`R, `good, `typed, `keyCons, `legal, `bbranching].map (q ++ ·)).filter
    (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG coversCmd m!"missing {missing}: the query's generated discovery evidence"
  let (res?, leaf?) ← Cleap.Meta.scheduleFacts sched
  let some hR := res?
    | refuseG coversCmd m!"the schedule `{sched}` has no registered resource growth \
        (`Cleap.Bridge.ResourceProgress`, `@[logic_schedule_fact]`): coverage is refused; the graph \
        and its soundness do not need it"
  let some hL := leaf?
    | refuseG coversCmd m!"the schedule `{sched}` has no registered progress of its solver along a \
        leaf (`@[logic_schedule_fact]`), and the program posts an atom: coverage is refused; the \
        graph and its soundness do not need it"
  let jp ← jointPartsFor coversCmd q
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let schS := mkCIdent sched
  -- Step G6.4 (T3): a failure of the coverage proof from the readers is this request's error, named
  -- as such; the checkpoint `"readers"` injects one there (doc/TASK-E9.md W2's mechanism).
  try
    Cleap.Meta.Atomic.checkpoint "readers"
    addGenClaim coversCmd gcName
      (← `(KicsLean.Graph.GraphCovers
        (Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub))) $(id `graph)
        (Cleap.Bridge.Graph.LateRep $(id `ctx) $schS $(id `L) Cleap.Bridge.scalarView)))
      (← `(Cleap.Bridge.Graph.graphCovers_of_readers $(id `envReads) $schS $(mkCIdent hR) $(mkCIdent hL)
        $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
        $(jp.hP)
        $(jp.sG) $(jp.sR) (Cleap.Bridge.PairEnvJoint.Keeps.of $(jp.cG) $(jp.cR))))
  catch
    | .error ref msg => throw (.error ref
        m!"{coversCmd}: the coverage of `{q}` from the joint readers (`{gcName}`) failed:{indentD msg}")
    | e => throw e
  let u ← pairInput
  addGenClaim coversCmd caName
    (← `(∀ (k j : Nat) v, Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) ($u, ()) v →
      ∃ σ, Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub)) σ ∧
        Cleap.Bridge.Graph.pairAt σ $(id `pub) = $u ∧
        Cleap.Bridge.Graph.LateRep $(id `ctx) $schS $(id `L) Cleap.Bridge.scalarView σ v))
    (← `(fun k j v hg => Cleap.Bridge.Graph.coversAt_pair $(id `envReads) (fun _ => rfl)
      $(id `pubTyped) $(mkCIdent gcName)
      (Cleap.Source.Total.pair (Cleap.Source.Total.ofNat k) (Cleap.Source.Total.ofNat j)) v hg))
  addGenClaim coversCmd cgName
    (← `(Cleap.Bridge.Covered $(id `ctx) $schS $(← Lean.Elab.Term.exprToSyntax src) Cleap.Bridge.scalarView $(id `L)))
    (← `(Cleap.Bridge.Graph.covered_of_graphCovers_real $(jp.real) (by decide) (by decide)
      $(id `envReads) $(mkCIdent gcName)))
  let read? ← emitReadIf coversCmd q caName "the same"
  let readLine := match read? with | some (_, l) => l | none => m!""
  return {
    short := m!"#logic_graph_covers {q} at `{sched}`:\n  {← declText caName}: at each public \
      input, every result in the graph is represented, assuming the schedule's resource growth and \
      its solver's progress along a leaf\n  \
      {← declText cgName}: the closed coverage, by hiding the input" ++ readLine,
    long := m!"#logic_graph_covers {q} at {sched}: a public pair at {jp.root}; one application of \
    `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation \
    (`Keeps`, M1), from the schedule facts `{hR}` and `{hL}`\n\
    {cgName}: the closed coverage, by hiding the input (`covered_of_graphCovers_real`)\n\
    added: {[gcName, caName, cgName] ++ (read?.map (·.1)).toList}" }

/-- Whether the `j`-th leading `let` of a source term binds a pair. -/
def leadingIsPair (src : Expr) (j : Nat) : MetaM Bool := do
  let mut e := src
  for _ in [0:j] do
    let (c, args) ← viewTm e
    unless c == ``Cleap.Source.Tm.let_ do return false
    e := args.back!
  let (c, args) ← viewTm e
  unless c == ``Cleap.Source.Tm.let_ do return false
  -- `Tm.let_ {Γ} {a b} e₁ e₂`: the binder's type is `a`.
  return (← whnf args[1]!).isAppOf ``Cleap.Source.Ty.pair

/-- The pair route of `#logic_graph`: `some (p, source)` for one public pair, the first leading
unknown; `none` when no public binder is a pair (the library's route); a refusal otherwise. -/
def pairRoute? (q : Name) (xs : Array Name) : TermElabM (Option (Name × Expr)) := do
  let named ← publicPositions q xs
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let mut pairs : List Name := []
  for (x, j) in named do
    if ← leadingIsPair src j then pairs := pairs ++ [x]
  if pairs.isEmpty then return none
  if let [(x, 0)] := named then
    if pairs == [x] then return some (x, src)
  refuseG graphCmd m!"the public binder(s) {pairs} have pair type: step G4 reads one public pair, \
    the query's first leading unknown and its only public binder (several named inputs with a pair \
    among them are G4.6, not done)"

/-! ## The elaborators: one per command (step G6.3, U5)

Each request is recognised once, by one elaborator: `#logic_graph` by the public binders' types
(`pairRoute?`), the other two by the route `#logic_graph` recorded. A recognised request that can't be
proved gives its own error; nothing falls through to another elaborator. -/

/-- `#logic_graph q public x …`: a public pair, or named numbers. -/
@[command_elab Cleap.Bridge.GraphGen.logicGraph]
def elabLogicGraph : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  if stx[2].isNone then Command.liftTermElabM (refuseUnnamed q)
  let xs := stx[2][1].getArgs.map (·.getId)
  match ← Command.liftTermElabM (pairRoute? q xs) with
  | some (x, src) => atomically do
      let m ← runGraphPair q x 0 src
      recordRoute q .pair
      writeRecord q (pairRecord q)
      pure m
  | none => atomically do
      let m ← runGraph q xs
      recordRoute q .numbers
      -- M1 (Fable's ruling): one public number, the first leading unknown, has a record.
      if (← publicPositions q xs) matches [(_, 0)] then
        writeRecord q (numberRecord q)
      pure m

/-- `#logic_graph_sound q`, on the route of `q`'s graph. -/
@[command_elab Cleap.Bridge.GraphGen.logicGraphSound]
def elabLogicGraphSound : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  match ← Command.liftTermElabM (routeOf? q) with
  | some .pair => atomically (runSoundPair q)
  | _ => atomically (runSound q)

/-- `#logic_graph_covers q [at sch]`, on the route of `q`'s graph. -/
@[command_elab Cleap.Bridge.GraphGen.logicGraphCovers]
def elabLogicGraphCovers : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  let sched? ← if stx[2].isNone then pure none
    else do
      let n ← Command.liftTermElabM
        (realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := `ident) stx[2][1]))
      pure (some n)
  match ← Command.liftTermElabM (routeOf? q) with
  | some .pair => atomically (runCoversPair q sched?)
  | _ => atomically (runCovers q sched?)

end Cleap.Bridge.GraphGenPair
