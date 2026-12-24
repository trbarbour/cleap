import Cleap.Std.Prod
import Cleap.Bridge.GraphGen
import Cleap.Bridge.GraphPair
import Cleap.Bridge.GraphPrivs
import Cleap.Bridge.GraphTele
import Cleap.Bridge.Binder
import Cleap.Meta.PairEnvEmit
import Cleap.Bridge.DetTrack
library_module bridge

/-!
# Cleap.Bridge.GraphGenPair: the graph requests for a public pair (step G4.1, G4.2)

doc/TASK-G4.md M2–M4; Fable's ruling on G4 (1f); doc/TASK-G6.md U5. The three requests of
`Cleap.Bridge.GraphGen` (`#logic_graph`, `#logic_graph_sound`, `#logic_graph_covers`) for a query whose
one public binder is a pair, read by the joint readers of step V11, and **the commands' only
elaborators** (step G6.3): `#logic_graph` takes the pair route when a public binder has pair type
(`pairRoute?`) and the number route of `GraphGen` otherwise, and records the route
(`graphRouteExt`); the other two follow the recorded route. Since step G6.3 the joint readers are
reusable-bridge modules of the library; this module stays apart from `GraphGen` only because it builds
on them. Since step G7 a third route, the **joint route** (section G7 below), reads several public
binders (pairs and numbers) and at most one private binder after them.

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

initialize graphRouteExt : Cleap.Meta.MapExt GraphRoute ←
  Cleap.Meta.registerMapExt `Cleap.Bridge.GraphGenPair.graphRouteExt

/-- Records the route of `q`'s graph. -/
def recordRoute (q : Name) (r : GraphRoute) : CoreM Unit :=
  modifyEnv (graphRouteExt.addEntry · (q, r))

/-- The route `#logic_graph` recorded for `q`, if any. -/
def routeOf? (q : Name) : CoreM (Option GraphRoute) :=
  return Cleap.Meta.findIn graphRouteExt (← getEnv) q

/-- **What a graph record's public input is**: one public pair (the joint route, G4), or a non-empty
selection of public numbers (`selection`, steps M2 and R4: the record names the selection and the
opened body; step M1's one-number record is served by it since step R4.2). -/
inductive RecordKind where
  | pair
  | selection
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
  /-- Step M2 (a selection of public numbers): the selection, its roots' typing and distinctness;
  `Name.anonymous` on the other kinds. -/
  pubs : Name := .anonymous
  pubsTyped : Name := .anonymous
  pubsNodup : Name := .anonymous
  deriving Inhabited, BEq, Repr

initialize graphRecordExt : Cleap.Meta.MapExt GraphRecord ←
  Cleap.Meta.registerMapExt `Cleap.Bridge.GraphGenPair.graphRecordExt

/-- The record `#logic_graph` wrote for `q`'s public pair. -/
def pairRecord (q : Name) : GraphRecord :=
  { ctx := q ++ `ctx, pub := q ++ `pub, env := q ++ `env, body := q ++ `body, opened := q ++ `opened,
    envReads := q ++ `envReads, pubTyped := q ++ `pubTyped, real := q ++ `real,
    realTyped := q ++ `realTyped, realNodup := q ++ `realNodup, envReal := q ++ `envReal }

/-- The record `#logic_graph` writes for a non-empty selection of public numbers (steps M2, R4.1;
Fable's ruling 1 on M2, Q2): the selection and the opened body, from which the negative
request builds its query (`NegQuery.ofNumSel`); no realisation is named. -/
def selectionRecord (q : Name) : GraphRecord :=
  { ctx := q ++ `ctx, pub := .anonymous, env := .anonymous, body := q ++ `body,
    opened := q ++ `opened, envReads := .anonymous, pubTyped := .anonymous, real := .anonymous,
    realTyped := .anonymous, realNodup := .anonymous, envReal := .anonymous, kind := .selection,
    pubs := q ++ `pubs, pubsTyped := q ++ `pubsTyped, pubsNodup := q ++ `pubsNodup }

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
  -- Step G15.2: the pair's root by its binding, not by the guard, which may read no pair.
  let some pRoot := jp.binds[0]?.map (·.root) | refuseG graphCmd m!"internal: no realised binding"
  unless root == pRoot do
    refuseG graphCmd m!"the joint route reads the pair at {pRoot}, but the lifted program allocated \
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
  let iffR ← emitGraphIff graphCmd q .pair #[k, jj]
    (← `((Cleap.Source.Val.pair (Cleap.Source.Val.ofNat $k) (Cleap.Source.Val.ofNat $jj), ())))
    [SVal.pair (.num ⟨k.raw⟩) (.num ⟨jj.raw⟩)] (← bodyResTy q)
  let iffLine ← graphIffLine q "(k, j)" iffR
  return {
    short := (← graphShort q [(x, j)]) ++ m!"\n" ++ iffLine, long := m!"#logic_graph {q}: 1 public binder, a pair (step G4; the joint route):\n  \
    {x}: leading unknown 0, root {root}, read by the pair hole (`Cleap.Bridge.Graph.pairAt`)\n\
    private leading unknowns: []\n\
    readers: the joint readers of `#logic_pair_source`, keyed by `{q ++ `guard_shape}`; the \
    environment reads only the public root (`{q ++ `envReads}`)\n\
    {iffLine}\n\
    added: {pairGraphNames q ++ (if iffR matches .ok _ then [q ++ `graph_iff] else [])}" }

/-- **`#logic_graph_sound q`, for a public pair.** -/
def runSoundPair (q : Name) : TermElabM Report := do
  let names := [`graphSound, `soundAt, `soundOfGraph].map (q ++ ·)
  for n in names do
    if (← getEnv).contains n then
      refuseG soundCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let missing := ([`good, `typed].map (q ++ ·)).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do refuseG soundCmd m!"missing {missing}: the query's generated evidence{← ownerHint q}"
  let jp ← jointPartsFor soundCmd q
  let g ← jp.needGuard
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  addGenClaim soundCmd (q ++ `graphSound)
    (← `(KicsLean.Graph.GraphSound $(id `graph)
      (Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphSound_of_readers $(id `envReads) $(id `good) $(id `typed)
      $(jp.hP) $(g.sG) $(jp.sR)))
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
  let read? ← emitReadIf soundCmd q .pair (q ++ `soundAt) "the same"
  let readLine := match read? with | some (_, l) => l | none => m!""
  return {
    short := m!"#logic_graph_sound {q}:\n  {← declText (q ++ `soundAt)}: at each public \
      input, every result the search represents is in the graph; it holds at every schedule\n  \
      {← declText (q ++ `soundOfGraph)}: the closed soundness, by hiding the input" ++ readLine,
    long := m!"#logic_graph_sound {q}: a public pair at {jp.binds[0]?.map (·.root) |>.getD []}; one application of \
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
    refuseG coversCmd m!"missing {missing}: the query's generated discovery evidence{← ownerHint q}"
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
  let g ← jp.needGuard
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
      (← if let some sc := jp.scope? then do
          let T : Term ← `(Cleap.Bridge.Graph.Tele.nil)
          `(Cleap.Bridge.Graph.graphCovers_of_tele_scoped $(id `envReads) $T $schS $(mkCIdent hR) $(mkCIdent hL)
            $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
            (fun n₀ σ₀ ρ _ h₀ ho _ => Cleap.Bridge.Graph.realise_tele $(id `envReads) $T (by decide)
              (by decide) (by decide) n₀ σ₀ ρ h₀ ho)
            (Y := $(sc.roots)) (by decide) $(← jp.lateScoped g sc))
        else `(Cleap.Bridge.Graph.graphCovers_of_readers $(id `envReads) $schS $(mkCIdent hR) $(mkCIdent hL)
          $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
          $(jp.hP)
          $(g.sG) $(jp.sR) (Cleap.Bridge.PairEnvJoint.Keeps.of $(g.cG) $(jp.cR))))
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
  let read? ← emitReadIf coversCmd q .pair caName "the same"
  let readLine := match read? with | some (_, l) => l | none => m!""
  return {
    short := m!"#logic_graph_covers {q} at `{sched}`:\n  {← declText caName}: at each public \
      input, every result in the graph is represented, assuming the schedule's resource growth and \
      its solver's progress along a leaf\n  \
      {← declText cgName}: the closed coverage, by hiding the input" ++ readLine,
    long := m!"#logic_graph_covers {q} at {sched}: a public pair at {jp.binds[0]?.map (·.root) |>.getD []}; one application of \
    `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation \
    (`Keeps`, M1), from the schedule facts `{hR}` and `{hL}`\n\
    {cgName}: the closed coverage, by hiding the input (`covered_of_graphCovers_real`)\n\
    added: {[gcName, caName, cgName] ++ (read?.map (·.1)).toList}" }

/-! ## G7: the joint route (mixed public binders, one private binder)

doc/TASK-G7.md G7.2, G7.3, H1–H3, H7; Fable's ruling on the G7 plan (C, D). A query
`let x₁ := free; …; let xₘ := free; [let y := free;] c &> e` whose first `m` leading unknowns are
public (each a pair of numbers or a number), with at most one private binder after them (a pair or a
number, I2), read by the joint readers of `#logic_pair_source` (one operand representation, H3).
Soundness and coverage are one application of the reader theorems of `Cleap.Bridge.GraphPair`:
`graphSound_of_readers`/`graphCovers_of_readers` with no private binder, the extension rule's
`graphSound_of_readers_priv`/`graphCovers_of_readers_ext` with `realises_priv` (E2's three conditions,
`PubExt`) with one. The user's statements are D2's (`soundAt_binders`, `coversAt_binders_dec`), over
one decoded input per binder in source order: `pairAt` for a pair, `numAt` for a number. -/

/-- The names of the first request on the joint route. -/
def jointGraphNames (q : Name) : List Name :=
  [`sel, `body, `opened, `iface, `env, `envReads, `graph, `pubTyped].map (q ++ ·)

/-- A root as a literal list. -/
def rootTerm (r : List Nat) : TermElabM Term :=
  `([$((r.map fun k => (Syntax.mkNumLit (toString k) : Term)).toArray),*])

/-- The source type of a binding of the joint route. -/
def jrSrcTy (jr : Cleap.Meta.PairEnvEmit.JRoot) : TermElabM Term :=
  if jr.isPair then `(Cleap.Source.Ty.pair Cleap.Source.Ty.nat Cleap.Source.Ty.nat)
  else `(Cleap.Source.Ty.nat)

/-- The decoder of a public binder of the joint route, at the valuation `σ`. -/
def jrDec (jr : Cleap.Meta.PairEnvEmit.JRoot) : TermElabM Term := do
  let r ← rootTerm jr.root
  let σI := mkIdent `σ
  if jr.isPair then `(Cleap.Bridge.Graph.pairAt $σI $r) else `(Cleap.Bridge.Graph.numAt $σI $r)

/-- The binder (D1) of a public binder of the joint route. -/
def jrBinder (jr : Cleap.Meta.PairEnvEmit.JRoot) : TermElabM Term := do
  let r ← rootTerm jr.root
  if jr.isPair then `(Cleap.Bridge.Graph.pairB $r) else `(Cleap.Bridge.Graph.holeB Cleap.Std.N.L $r)

/-- The names the joint route's statements and proofs bind themselves: the valuation `σ`, the result
`v`, the hypotheses `h` and `h0`, `h1`, …. A user variable never takes one of them. -/
def jrReserved (n : Name) : Bool :=
  match n with
  | .str .anonymous s => s == "σ" || s == "v" || s == "h" ||
      (s.startsWith "h" && s.length > 1 && (s.drop 1).all Char.isDigit)
  | _ => false

/-- A user variable's name: the source name, primed until it is neither reserved (`jrReserved`) nor
one of `used` (Codex on PR 242: a public binder named `σ` was shadowed by the valuation). -/
def jrFresh (used : List Name) (n : Name) : Name :=
  -- The candidates `n`, `n'`, `n''`, … are distinct and only the first can be reserved (no reserved
  -- name ends in a prime), so among the first `used.length + 2` one is free.
  go (used.length + 2) n
where
  go : Nat → Name → Name
    | 0, n => n
    | k + 1, n => if jrReserved n || used.contains n then go k (Name.mkSimple (n.toString ++ "'")) else n

/-- The user's variables for a public binder: two numerals for a pair (`x₁ x₂`), one for a number,
the input value, and its totality proof. The names avoid `used` and the reserved ones. -/
def jrInput (used : List Name) (x : Name) (jr : Cleap.Meta.PairEnvEmit.JRoot) :
    TermElabM (Array Ident × Term × Term) := do
  let x := x.eraseMacroScopes
  if jr.isPair then
    let an := jrFresh used (Name.mkSimple s!"{x}₁")
    let a := mkIdent an
    let b := mkIdent (jrFresh (an :: used) (Name.mkSimple s!"{x}₂"))
    return (#[a, b], ← `(Cleap.Source.Val.pair (Cleap.Source.Val.ofNat $a) (Cleap.Source.Val.ofNat $b)),
      ← `(Cleap.Source.Total.pair (Cleap.Source.Total.ofNat $a) (Cleap.Source.Total.ofNat $b)))
  else
    let a := mkIdent (jrFresh used x)
    return (#[a], ← `(Cleap.Source.Val.ofNat $a), ← `(Cleap.Source.Total.ofNat $a))

/-- A right-nested tuple ending in `()`, or a conjunction ending in `True`, of terms. -/
def tupleT (ts : List Term) : TermElabM Term := do ts.foldrM (fun t acc => `(($t, $acc))) (← `(()))
def conjT (ts : List Term) : TermElabM Term := do ts.foldrM (fun t acc => `($t ∧ $acc)) (← `(True))
def andIntroT (ts : List Term) : TermElabM Term := do
  ts.foldrM (fun t acc => `(⟨$t, $acc⟩)) (← `(trivial))
/-- `⟨t₁, …, tₙ, last⟩`. -/
def andIntroLast (ts : List Term) (last : Term) : TermElabM Term :=
  ts.foldrM (fun t acc => `(⟨$t, $acc⟩)) last

/-- **The extension of the private binders** (step G8.3, H6): `Cleap.Bridge.Graph.privChoice`,
the library's function of the source term, evaluated by reduction (so the generator and the tests
in `Cleap/Bridge/G8Privs.lean`, by `decide`, decide by the same definition). -/
def privChoiceOf (m : Nat) (src : Expr) : TermElabM Cleap.Bridge.Graph.PrivChoice := do
  let e ← mkAppM ``Cleap.Bridge.Graph.privChoice #[mkNatLit m, src]
  let r ← withTransparency .all (whnf e)
  match r.constName? with
  | some ``Cleap.Bridge.Graph.PrivChoice.none => return .none
  | some ``Cleap.Bridge.Graph.PrivChoice.one => return .one
  | some ``Cleap.Bridge.Graph.PrivChoice.simultaneous => return .simultaneous
  | some ``Cleap.Bridge.Graph.PrivChoice.sequential => return .sequential
  | some ``Cleap.Bridge.Graph.PrivChoice.many => return .many
  | _ => refuseG graphCmd m!"internal: the private binders' extension does not reduce:{indentExpr r}"

/-- The joint route of `#logic_graph`, when it applies: `some m` (the number of public binders) for a
query some of whose leading unknowns or whose result has pair type, other than G4's exact case;
`none` otherwise (the number route). Refuses by name what the route recognises but does not read: a
public binder after a private one. Decided by types only; the private bindings are the joint
readers' to read or refuse (step G9). -/
def jointRoute? (_q : Name) (named : List (Name × Nat)) (src : Expr) : TermElabM (Option Nat) := do
  -- The leading unknowns' types, outermost first, and the result type.
  let mut e := src
  let mut tys : Array Expr := #[]
  repeat
    let (c, args) ← viewTm e
    unless c == ``Cleap.Source.Tm.let_ do break
    let (bc, _) ← viewTm args[args.size - 2]!
    unless bc == ``Cleap.Source.Tm.free do break
    tys := tys.push (← whnf args[1]!)
    e := args.back!
  let resTy ← whnf (← inferType src).appArg!
  let anyPair := tys.any (·.isAppOf ``Cleap.Source.Ty.pair) || resTy.isAppOf ``Cleap.Source.Ty.pair
  unless anyPair do return none
  let pos := named.map (·.2)
  let m := pos.length
  unless pos == List.range m do
    refuseG graphCmd m!"the public binders {named.map (·.1)} are not the query's first leading \
      unknowns: on the joint route (step G7) a public binder after a private one is not read"
  -- Step G8.3 (H6, Fable's ruling): the extension is chosen from the term, before the readers.
  -- Step G9 (D2, D6): neither a dependent binding nor a third private binder is refused here. The
  -- joint readers decide: they read `free` bindings and the deterministic ones they recognise, and
  -- refuse anything else as "not recognised" (a refusal is no proof of dependence).
  let _ ← privChoiceOf m src
  return some m

/-- The user's statement pieces: binders, decoding equations, input tuple, totality. -/
def userPieces (pubs : List Cleap.Meta.PairEnvEmit.JRoot) (named : List (Name × Nat)) :
    TermElabM (Array Ident × List Term × Term × List Term) := do
  let mut vars : Array Ident := #[]
  let mut eqs : List Term := []
  let mut ins : List Term := []
  let mut tots : List Term := []
  for ((x, _), jr) in named.zip pubs do
    let (vs, u, t) ← jrInput (vars.toList.map (·.getId)) x jr
    vars := vars ++ vs
    eqs := eqs ++ [← `($(← jrDec jr) = $u)]
    ins := ins ++ [u]
    tots := tots ++ [t]
  return (vars, eqs, ← tupleT ins, tots)

/-- The symbolic public environment of the joint route (step G8.4, H8), innermost first: a number
binder's variable, a pair binder's two, from the user's variables in source order (`userPieces`). -/
def jointEnv (pubs : List Cleap.Meta.PairEnvEmit.JRoot) (vars : Array Ident) :
    TermElabM (List SVal) := do
  let mut i := 0
  let mut out : List SVal := []
  for jr in pubs do
    if jr.isPair then
      let (some a, some b) := (vars[i]?, vars[i + 1]?)
        | throwError "internal: the joint route's input has too few variables"
      out := .pair (.num ⟨a.raw⟩) (.num ⟨b.raw⟩) :: out
      i := i + 2
    else
      let some a := vars[i]? | throwError "internal: the joint route's input has too few variables"
      out := .num ⟨a.raw⟩ :: out
      i := i + 1
  return out

/-- Step G9 (D6): whether the private bindings take the telescope route: a deterministic binding,
a shared choice (step G10.1), or three or more. -/
def useTele (privs : List Cleap.Meta.PairEnvEmit.JRoot) : Bool :=
  privs.any (fun jr => jr.det || jr.choiceTm.isSome) || privs.length ≥ 3

/-- Whether the request takes the telescope route: by its private bindings (`useTele`), or because the
program opens a pair first (step G15.1: its coverage is stated at some fuel, `graphCovers_of_tele_fuel`). -/
def _root_.Cleap.Meta.PairEnvEmit.JointParts.teleRoute (jp : Cleap.Meta.PairEnvEmit.JointParts)
    (privs : List Cleap.Meta.PairEnvEmit.JRoot) : Bool :=
  !jp.opened.isEmpty || useTele privs

/-- Step G9 (D6): the telescope of the private bindings (`Cleap.Bridge.Graph.Tele`), in binding
order. -/
def teleTerm (privs : List Cleap.Meta.PairEnvEmit.JRoot) : TermElabM Term := do
  let mut T ← `(Cleap.Bridge.Graph.Tele.nil)
  for jr in privs do
    match jr.detTm, jr.choiceTm with
    | some (e, pf), _ => T ← `(Cleap.Bridge.Graph.Tele.det $T $e _ $pf)
    | none, some (e, alts) => T ← `(Cleap.Bridge.Graph.Tele.tree $T (e := $e) $alts)
    | none, none => T ← `(Cleap.Bridge.Graph.Tele.free (α := $(jr.ty)) $T $(← rootTerm jr.root))
  return T

/-- **`#logic_graph q public x …`, on the joint route** (G7.2, G7.3). -/
def runGraphJoint (q : Name) (named : List (Name × Nat)) (src : Expr) : TermElabM Report := do
  for n in jointGraphNames q do
    if (← getEnv).contains n then
      refuseG graphCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let jp ← jointPartsFor graphCmd q
  let m := named.length
  unless m ≤ jp.nb do
    refuseG graphCmd m!"internal: the joint readers realise {jp.nb} binding(s) for {m} public binder(s)"
  -- Step G8.3 (H5), G9.4 (D6): the private `free` binders are independent only on pairwise
  -- distinct roots; checked here, by name, before anything is declared.
  let privJ := jp.binds.toList.drop m
  -- Step G10.1 (Y1): the table of roots holds the `free` roots and the choices' decision roots.
  let freeRoots := (privJ.filter (!·.det)).flatMap fun jr =>
    if jr.choiceTm.isSome then jr.reserved else [jr.root]
  for (r, i) in freeRoots.zipIdx do
    if (freeRoots.drop (i + 1)).contains r then
      refuseG graphCmd m!"two private binders of `{q}` share the root {r}: the simultaneous \
        extension (steps G8.3, G9.4, G10.1) needs distinct roots"
  let privs : PrivExt :=
    if jp.teleRoute privJ then .telescope (privJ.map fun jr =>
      if jr.det then "det" else if jr.choiceTm.isSome then "choice" else "free")
    else if jp.nb == m then .none else if jp.nb == m + 1 then .one else .simultaneous
  for ((x, j), jr) in named.zip (jp.binds.toList.take m) do
    let root ← allocRoot q j x
    unless root == jr.root do
      refuseG graphCmd m!"the joint route reads `{x}` at {jr.root}, but the lifted program allocated \
        it at {root}"
  let pubs := jp.binds.toList.take m
  -- The open term: the source without its `m` public binders.
  let mut B := src
  for _ in [0:m] do
    let (c, args) ← viewTm B
    unless c == ``Cleap.Source.Tm.let_ do refuseG graphCmd m!"internal: no leading binder"
    B := args.back!
  let resTy ← whnf (← inferType B).appArg!
  let resTyS ← Lean.Elab.Term.exprToSyntax resTy
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let picks ← pubs.mapM fun jr => do `(⟨0, $(← jrSrcTy jr)⟩)
  addGenDefT graphCmd (q ++ `sel) (← `(Cleap.Bridge.Graph.Sel)) (← `([$(picks.toArray),*]))
  addGenDefT graphCmd (q ++ `body)
    (← `(Cleap.Source.Tm (Cleap.Bridge.Graph.Sel.ctx $(id `sel) []) $resTyS))
    (← Lean.Elab.Term.exprToSyntax B)
  let mut opened ← `(Cleap.Bridge.Graph.OpenAt.done _)
  for _ in [0:m] do opened ← `(Cleap.Bridge.Graph.OpenAt.pub $opened)
  addGenClaim graphCmd (q ++ `opened)
    (← `(Cleap.Bridge.Graph.OpenAt $(id `sel) $(← Lean.Elab.Term.exprToSyntax src) $(id `body)))
    opened
  let roots ← pubs.mapM fun jr => rootTerm jr.root
  addGenDefT graphCmd (q ++ `iface) (← `(KicsLean.NegProjection.Interface))
    (← `(⟨[$(roots.toArray),*]⟩))
  -- `q.env` is stated by the binders' decoders (`pairAt`, `numAt`), innermost first, as in step
  -- G6.3 (F5): no bridge class in a registered statement. The joint readers' realisation of the
  -- public prefix is the same environment by `rfl`.
  let mut envV ← `(Cleap.Source.Env.nil)
  for jr in pubs do envV ← `(Cleap.Source.Env.cons $(← jrDec jr) $envV)
  addGenDefT graphCmd (q ++ `env)
    (← `(Nat → KicsLean.Valuation → Cleap.Source.Env (Cleap.Bridge.Graph.Sel.ctx $(id `sel) [])))
    (← `(fun _ $(mkIdent `σ):ident => $envV)) (bundle := true)
  -- Step G11.1 (Y2): with no public binder the public realisation is the empty one.
  let realPub ← if m == 0 then
      `((Cleap.Bridge.PairEnvKit.Real.nil : Cleap.Bridge.PairEnvKit.Real Cleap.Bridge.PairEnv.Binds.nil))
    else pure jp.realPrefix[m - 1]!
  addGenClaim graphCmd (q ++ `envReads)
    (← `(Cleap.Bridge.Graph.EnvReads $(id `iface) $(id `env)))
    (← `(Cleap.Bridge.Graph.envReads_real $realPub (by decide)))
  addGenDefT graphCmd (q ++ `graph) (← `(KicsLean.Graph.Query (Cleap.Source.Val $resTyS)))
    (← `(Cleap.Bridge.Graph.envQuery $(id `iface) $(id `env) $(id `envReads) $(id `body)))
    (bundle := true)
  let typedFacts ← pubs.mapM fun jr => do
    let r ← rootTerm jr.root
    if jr.isPair then `($(id `ctx) $r = some (KicsLean.Site.data (.prod .nat .nat)))
    else `($(id `ctx) $r = some (KicsLean.Site.data .nat))
  addGenClaim graphCmd (q ++ `pubTyped) (← conjT typedFacts)
    (← andIntroT (← typedFacts.mapM fun _ => `(by decide)))
  recordRoute q (.joint m privs)
  -- Step G8.4 (H8): the readable graph, its input derived from the public binders' data in source
  -- order (`userPieces`), by U3's `emitGraphIff`; where there is no arithmetic restatement, the
  -- claims stay over the joint form `q.graph`, labelled so.
  let (vars, _, input, _) ← userPieces pubs named
  let env ← jointEnv pubs vars
  -- Step G10.2: every leading binding's name (a shared choice included), after the public ones.
  let privNames := (← leadingBinders q).toList.drop m
  let privName := privNames.head?.map (·.eraseMacroScopes) |>.getD `y
  -- Step G9.1: the joint route passes every private binder's name (nested existentials, D1).
  let iffR ← emitGraphIff graphCmd q (.joint m privs) vars input env (← bodyResTy q) privName
    privNames
  let iffLine ← match iffR with
    | .ok _ => graphIffLine q (", ".intercalate (vars.toList.map (toString ·.getId))) iffR
    | .error why => pure m!"{MessageData.ofConstName (q ++ `graph)}: the joint form (no arithmetic \
        restatement: {why}); the claims are stated over it"
  let iffNames := if iffR matches .ok _ then [q ++ `graph_iff] else []
  let holeText (jr : Cleap.Meta.PairEnvEmit.JRoot) : MessageData :=
    m!"the {if jr.isPair then "pair" else "number"} hole on {jr.root}"
  let teleText : MessageData := MessageData.joinSep (privJ.map fun jr =>
    if jr.det then m!"a deterministic binding (its one value, `Real.det`)"
    else if jr.reserved.length > 1 then
      m!"a shared choice among {jr.reserved.length + 1} (a tree of {jr.reserved.length} decisions on {jr.reserved} for every read, `Tele.tree`; step G11.4)"
    else if jr.choiceTm.isSome then
      m!"a shared choice (one decision on {jr.root} for every read, `Tele.choice`; step G10.1)"
    else holeText jr) ", "
  let privText := if jp.teleRoute privJ then
      m!"{privJ.length} bindings, as one telescope in binding order: {teleText} (realised by \
        `realises_tele`: the free values on distinct roots in one merge; step G9)"
    else match jp.binds[m]?, jp.binds[m + 1]? with
    | none, _ => m!"none"
    | some jr, none => m!"one, {holeText jr} (realised by the extension rule, `realises_priv`)"
    | some j₁, some j₂ => m!"two, independent (both `free`, distinct roots): {holeText j₁}, \
      {holeText j₂} (realised together by the simultaneous extension, `realises_privs`; step G8.3)"
  let bText := MessageData.joinSep ((named.zip pubs).map fun ((x, j), jr) =>
    m!"{x.eraseMacroScopes} (leading unknown {j}, the {if jr.isPair then "pair" else "number"} hole on \
      {jr.root}, read by `{if jr.isPair then "pairAt" else "numAt"}`)") ", "
  return {
    short := (← graphShort q named) ++ m!"\n" ++ iffLine,
    long := m!"#logic_graph {q}: {m} public binder(s), in source order (step G7; the joint route): \
      {bText}\nprivate binder: {privText}\n\
      readers: the joint readers of `#logic_pair_source`, keyed by `{q ++ `guard_shape}`; the \
      environment reads only the public roots (`{q ++ `envReads}`)\n{iffLine}\n\
      added: {jointGraphNames q ++ iffNames}" }

/-- The pieces the later requests of the joint route rebuild: the readers, the public binders and
the private ones (none, one, or two: step G8.3). -/
def jointPieces (cmd q : Name) (m : Nat) :
    TermElabM (Cleap.Meta.PairEnvEmit.JointParts × List Cleap.Meta.PairEnvEmit.JRoot ×
      List Cleap.Meta.PairEnvEmit.JRoot × List (Name × Nat)) := do
  let jp ← jointPartsFor cmd q
  let names ← leadingUnknowns q
  let named := (List.range m).map fun j => (names[j]!, j)
  return (jp, jp.binds.toList.take m, jp.binds.toList.drop m, named)

/-- The source theorem that serves the closed claims when the graph's request states none, and why it
states none. -/
def closedText (jp : Cleap.Meta.PairEnvEmit.JointParts) (noPriv : Bool) : Name × String :=
  (if jp.guard?.isSome then `sourceA else `source, if noPriv then "" else "a private binder: ")

/-- **`#logic_graph_sound q`, on the joint route.** -/
def runSoundJoint (q : Name) (m : Nat) : TermElabM Report := do
  let (jp, pubs, privs, named) ← jointPieces soundCmd q m
  let closed := privs.isEmpty && jp.guard?.isSome
  let names := ([`graphSound, `soundAt] ++ (if closed then [`soundOfGraph] else [])).map (q ++ ·)
  for n in names do
    if (← getEnv).contains n then
      refuseG soundCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let missing := ([`good, `typed].map (q ++ ·)).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do refuseG soundCmd m!"missing {missing}: the query's generated evidence{← ownerHint q}"
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  -- Step G14.2 (Y4): the program, also for a query without a supply.
  let P ← claimProgram q
  let gsPf ← match jp.guard? with
    -- Step G11.1 (Y1): no guard, for any private bindings (none included).
    | none => `(Cleap.Bridge.Graph.graphSound_of_tele $(id `envReads) $(← teleTerm privs) $(id `good)
        $(id `typed) $(jp.hP) $(jp.sR))
    | some g =>
      if jp.teleRoute privs then
          `(Cleap.Bridge.Graph.graphSound_of_readers_tele $(id `envReads) $(← teleTerm privs) $(id `good)
            $(id `typed) $(jp.hP) $(g.sG) $(jp.sR))
        else match privs with
        | [] => `(Cleap.Bridge.Graph.graphSound_of_readers $(id `envReads) $(id `good) $(id `typed)
            $(jp.hP) $(g.sG) $(jp.sR))
        | [jr] => `(Cleap.Bridge.Graph.graphSound_of_readers_priv (α' := $(jr.ty))
            (py := $(← rootTerm jr.root)) $(id `envReads) $(id `good) $(id `typed) $(jp.hP) $(g.sG) $(jp.sR))
        | [j₁, j₂] => `(Cleap.Bridge.Graph.graphSound_of_readers_privs (α₁ := $(j₁.ty)) (α₂ := $(j₂.ty))
            (py₁ := $(← rootTerm j₁.root)) (py₂ := $(← rootTerm j₂.root)) $(id `envReads) $(id `good)
            $(id `typed) $(jp.hP) $(g.sG) $(jp.sR))
        | _ => refuseG soundCmd m!"internal: {privs.length} private binders on the joint route"
  addGenClaim soundCmd (q ++ `graphSound)
    (← `(KicsLean.Graph.GraphSound $(id `graph)
      (Cleap.Bridge.Graph.CandRep $(id `ctx) $P Cleap.Bridge.scalarView)))
    gsPf
  let (vars, eqs, u, _) ← userPieces pubs named
  let σI := mkIdent `σ
  let vI := mkIdent `v
  let mut stmt ← `(Cleap.Bridge.Graph.CandRep $(id `ctx) $P Cleap.Bridge.scalarView $σI $vI →
      Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $u $vI)
  for eq in eqs.reverse do stmt ← `($eq → $stmt)
  stmt ← `(∀ ($vars* : Nat) ($σI : KicsLean.Valuation) $vI:ident, $stmt)
  let hs := (List.range eqs.length).map fun i => mkIdent (Name.mkSimple s!"h{i}")
  let bs ← tupleT (← pubs.mapM jrBinder)
  let decs ← tupleT (← pubs.mapM jrDec)
  let rws : Array (TSyntax `Lean.Parser.Tactic.rwRule) ← hs.toArray.mapM fun h =>
    `(Lean.Parser.Tactic.rwRule| $h:term)
  -- `rw` closes the goal by a reflexivity that unfolds nothing, and the tuples' types differ by an
  -- unfolding (`Sel.PEnv` against a product): on Lean 4.36 the goal can stay, and `rfl` closes it.
  let pf ← `(fun $vars* $σI $vI $(hs.toArray)* hr => Cleap.Bridge.Graph.soundAt_binders $(id `envReads)
      (s := $(id `sel)) $bs (fun _ => rfl) $(id `graphSound) _ $σI $vI
      (show $decs = _ by rw [$rws,*] <;> rfl) hr)
  addGenClaim soundCmd (q ++ `soundAt) stmt pf
  -- Step G8.4 (H8): read through the recorded readable theorem, if any (E10's record).
  let some route ← routeOf? q | refuseG soundCmd m!"internal: `{q}` has no recorded route"
  let read? ← emitReadIf soundCmd q route (q ++ `soundAt) "the same"
  let readLine := match read? with | some (_, l) => l | none => m!""
  if closed then
    let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
    addGenClaim soundCmd (q ++ `soundOfGraph)
      (← `(Cleap.Bridge.SourceSound $(id `ctx) $(← Lean.Elab.Term.exprToSyntax src) Cleap.Bridge.scalarView $P))
      (← `(Cleap.Bridge.Graph.sourceSound_of_graphSound_real $(jp.real) $(id `envReads) $(id `graphSound)))
  let sgText ← declText (q ++ `soundOfGraph)
  let (closedSrc, closedWhy) := closedText jp privs.isEmpty
  let closedLine := if closed then m!"\n  {sgText}: the closed soundness, by hiding the input"
    else m!"\n  the closed soundness is `{q ++ closedSrc}` ({closedWhy}no closed claim from the graph)"
  return {
    short := m!"#logic_graph_sound {q}:\n  {← declText (q ++ `soundAt)}: {eachInput pubs.isEmpty}\
      every result the search represents is in the graph; it holds at every schedule" ++ readLine ++ closedLine,
    long := m!"#logic_graph_sound {q}: the joint route, {m} public binder(s); one application of \
    `Cleap.Bridge.Graph.{if jp.guard?.isNone then "graphSound_of_tele" else if jp.teleRoute privs then "graphSound_of_readers_tele" else match privs.length with | 0 => "graphSound_of_readers" | 1 => "graphSound_of_readers_priv" | _ => "graphSound_of_readers_privs"}` \
    to the joint readers; the user's statement by D2 (`soundAt_binders`)" ++ readLine ++ closedLine ++
    m!"\nadded: {names ++ (read?.map (·.1)).toList}" }

/-- **`#logic_graph_covers q [at sch]`, on the joint route.** -/
def runCoversJoint (q : Name) (m : Nat) (sched? : Option Name) : TermElabM Report := do
  let stated ← Cleap.Meta.statedSchedule q
  let sched := sched?.getD stated
  let (gcName, caName) := coverNames q sched stated
  let (jp, pubs, privs, named) ← jointPieces coversCmd q m
  let closed := privs.isEmpty && jp.guard?.isSome
  let cgName := if sched == stated then q ++ `coveredOfGraph else (q ++ `coveredOfGraph_at) ++ sched
  let names := [gcName, caName] ++ (if closed then [cgName] else [])
  for n in names do
    if (← getEnv).contains n then
      refuseG coversCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let missing := ([`R, `good, `typed, `keyCons, `legal, `bbranching].map (q ++ ·)).filter
    (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG coversCmd m!"missing {missing}: the query's generated discovery evidence{← ownerHint q}"
  let (res?, leaf?) ← Cleap.Meta.scheduleFacts sched
  let some hR := res?
    | refuseG coversCmd m!"the schedule `{sched}` has no registered resource growth \
        (`Cleap.Bridge.ResourceProgress`, `@[logic_schedule_fact]`): coverage is refused; the graph \
        and its soundness do not need it"
  let some hL := leaf?
    | refuseG coversCmd m!"the schedule `{sched}` has no registered progress of its solver along a \
        leaf (`@[logic_schedule_fact]`), and the program posts an atom: coverage is refused; the \
        graph and its soundness do not need it"
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  -- Step G14.2 (Y4): the program, also for a query without a supply.
  let P ← claimProgram q
  let schS := mkCIdent sched
  let gcPf ← if let (some sc, some g) := (jp.scope?, jp.guard?) then do
    -- Step G17.2: an unknown behind a guard gets the source's value on its own root, so the roots in scope are kept
    -- and not the valuation.
    let T ← teleTerm privs
    `(Cleap.Bridge.Graph.graphCovers_of_tele_scoped $(id `envReads) $T $schS $(mkCIdent hR) $(mkCIdent hL)
        $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
        (fun n₀ σ₀ ρ _ h₀ ho _ => Cleap.Bridge.Graph.realise_tele $(id `envReads) $T (by decide)
          (by decide) (by decide) n₀ σ₀ ρ h₀ ho)
        (Y := $(sc.roots)) (by decide) $(← jp.lateScoped g sc))
  else if !jp.opened.isEmpty then do
    -- Step G15.1: the program has its values from fuel 1 on.
    let T ← teleTerm privs
    let hk ← match jp.guard? with
      | none => `(Cleap.Bridge.G15Open.late_result $(jp.hP) $(jp.cR))
      | some g => `(Cleap.Bridge.G15Open.late_guard (G := fun σ => _) $(jp.hP)
          $(g.cG) $(jp.cR))
    `(Cleap.Bridge.Graph.graphCovers_of_tele_fuel $(id `envReads) $T $schS $(mkCIdent hR) $(mkCIdent hL)
        $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
        (fun n₀ σ₀ ρ _ h₀ ho _ => Cleap.Bridge.Graph.realise_tele $(id `envReads) $T (by decide)
          (by decide) (by decide) n₀ σ₀ ρ h₀ ho)
        $hk)
  else match jp.guard? with
    -- Step G11.1 (Y1): no guard, for any private bindings (none included).
    | none => do
      let T ← teleTerm privs
      `(Cleap.Bridge.Graph.graphCovers_of_tele $(id `envReads) $T $schS $(mkCIdent hR) $(mkCIdent hL)
        $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching) $(jp.hP)
        (fun n₀ σ₀ ρ _ h₀ ho _ => Cleap.Bridge.Graph.realise_tele $(id `envReads) $T (by decide)
          (by decide) (by decide) n₀ σ₀ ρ h₀ ho)
        $(jp.cR))
    | some g =>
      if jp.teleRoute privs then do
          let T ← teleTerm privs
          `(Cleap.Bridge.Graph.graphCovers_of_readers_tele $(id `envReads) $T $schS $(mkCIdent hR)
            $(mkCIdent hL) $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
            $(jp.hP)
            (Cleap.Bridge.Graph.realises_tele $(id `envReads) $T (by decide) (by decide) (by decide) _ _)
            (Cleap.Bridge.PairEnvJoint.Keeps.of $(g.cG) $(jp.cR)))
        else match privs with
        | [] => `(Cleap.Bridge.Graph.graphCovers_of_readers $(id `envReads) $schS $(mkCIdent hR) $(mkCIdent hL)
            $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
            $(jp.hP) $(g.sG) $(jp.sR) (Cleap.Bridge.PairEnvJoint.Keeps.of $(g.cG) $(jp.cR)))
        | [jr] => `(Cleap.Bridge.Graph.graphCovers_of_readers_ext (α' := $(jr.ty))
            (py := $(← rootTerm jr.root)) $(id `envReads) $schS $(mkCIdent hR) $(mkCIdent hL)
            $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching) $(jp.hP)
            (Cleap.Bridge.Graph.realises_priv (α' := $(jr.ty)) $(id `envReads) (by decide) (by decide)
              _ _)
            (Cleap.Bridge.PairEnvJoint.Keeps.of $(g.cG) $(jp.cR)))
        | [j₁, j₂] => `(Cleap.Bridge.Graph.graphCovers_of_readers_ext₂ (α₁ := $(j₁.ty)) (α₂ := $(j₂.ty))
            (py₁ := $(← rootTerm j₁.root)) (py₂ := $(← rootTerm j₂.root)) $(id `envReads) $schS
            $(mkCIdent hR) $(mkCIdent hL)
            $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching) $(jp.hP)
            (Cleap.Bridge.Graph.realises_privs (α₁ := $(j₁.ty)) (α₂ := $(j₂.ty)) $(id `envReads)
              (by decide) (by decide) (by decide) (by decide) (by decide) _ _)
            (Cleap.Bridge.PairEnvJoint.Keeps.of $(g.cG) $(jp.cR)))
        | _ => refuseG coversCmd m!"internal: {privs.length} private binders on the joint route"
  -- Step G6.4 (T3): a failure of the coverage proof from the readers is this request's error.
  try
    Cleap.Meta.Atomic.checkpoint "readers"
    addGenClaim coversCmd gcName
      (← `(KicsLean.Graph.GraphCovers
        (Cleap.Bridge.Graph.Dom $(id `ctx) $(id `iface)) $(id `graph)
        (Cleap.Bridge.Graph.LateRep $(id `ctx) $schS $P Cleap.Bridge.scalarView)))
      gcPf
  catch
    | .error ref msg => throw (.error ref
        m!"{coversCmd}: the coverage of `{q}` from the joint readers (`{gcName}`) failed:{indentD msg}")
    | e => throw e
  let (vars, eqs, u, tots) ← userPieces pubs named
  let vI := mkIdent `v
  let σI := mkIdent `σ
  let mut concl ← `(Cleap.Bridge.Graph.LateRep $(id `ctx) $schS $P Cleap.Bridge.scalarView $σI $vI)
  for eq in eqs.reverse do concl ← `($eq ∧ $concl)
  let stmt ← `(∀ ($vars* : Nat) $vI:ident, Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $u $vI →
      ∃ $σI:ident, Cleap.Bridge.Graph.Dom $(id `ctx) $(id `iface) $σI ∧ $concl)
  let bs ← tupleT (← pubs.mapM jrBinder)
  let typedP ← andIntroT (← pubs.mapM fun jr => do
    let r ← rootTerm jr.root
    if jr.isPair then `((by decide : $(id `ctx) $r = some (KicsLean.Site.data (.prod .nat .nat))))
    else `((by decide : $(id `ctx) $r = some (KicsLean.Site.data .nat))))
  let totP ← andIntroT tots
  -- The composition condition (disjoint footprints), one decided conjunct per binder.
  let rootsL ← pubs.mapM fun jr => rootTerm jr.root
  let disjFacts ← (List.range rootsL.length).mapM fun i => do
    let rest := (rootsL.drop (i + 1)).toArray
    `((by decide : ∀ r ∈ ([$(rootsL[i]!)] : List (List Nat)), r ∉ ([$rest,*] : List (List Nat))))
  let disjP ← andIntroT disjFacts
  let usHole ← tupleT (← pubs.mapM fun _ => `(_))
  -- The decoded equations, one per binder, from the decoded tuple.
  let mut projs : List Term := []
  let hI := mkIdent `h
  let mut acc : Term ← `($hI.2.1)
  for _ in pubs do
    projs := projs ++ [← `(congrArg Prod.fst $acc)]
    acc ← `(congrArg Prod.snd $acc)
  let pf ← `(fun $vars* $vI hg => Exists.elim
      (Cleap.Bridge.Graph.coversAt_binders_dec $(id `envReads) (s := $(id `sel)) $bs (fun _ => rfl)
        (by decide) (show Cleap.Bridge.Graph.Binders.Typed $(id `ctx) $(id `sel) $bs from $typedP)
        (show Cleap.Bridge.Graph.Binders.Disjoint $(id `sel) $bs from $disjP) $(mkCIdent gcName)
        (us := $usHole)
        (show Cleap.Bridge.Graph.PEnvTotal $(id `sel) _ from $totP) $vI hg)
      (fun $σI $hI => ⟨$σI, $hI.1, $(← andIntroLast projs (← `($hI.2.2)))⟩))
  addGenClaim coversCmd caName stmt pf
  -- Step G8.4 (H8): read through the recorded readable theorem, if any (E10's record).
  let some route ← routeOf? q | refuseG coversCmd m!"internal: `{q}` has no recorded route"
  let read? ← emitReadIf coversCmd q route caName "the same"
  let readLine := match read? with | some (_, l) => l | none => m!""
  if closed then
    let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
    addGenClaim coversCmd cgName
      (← `(Cleap.Bridge.Covered $(id `ctx) $schS $(← Lean.Elab.Term.exprToSyntax src) Cleap.Bridge.scalarView $P))
      (← `(Cleap.Bridge.Graph.covered_of_graphCovers_real $(jp.real) (by decide) (by decide)
        $(id `envReads) $(mkCIdent gcName)))
  let cgText ← declText cgName
  let (closedSrc, closedWhy) := closedText jp privs.isEmpty
  let closedLine := if closed then m!"\n  {cgText}: the closed coverage, by hiding the input"
    else m!"\n  the closed coverage is `{q ++ closedSrc}` ({closedWhy}no closed claim from the graph)"
  return {
    short := m!"#logic_graph_covers {q} at `{sched}`:\n  {← declText caName}: {eachInput pubs.isEmpty}\
      every result in the graph is represented, assuming the schedule's resource growth and \
      its solver's progress along a leaf" ++ readLine ++ closedLine,
    long := m!"#logic_graph_covers {q} at {sched}: the joint route, {m} public binder(s); one \
    application of `Cleap.Bridge.Graph.{if !jp.opened.isEmpty then "graphCovers_of_tele_fuel" else if jp.guard?.isNone then "graphCovers_of_tele" else if jp.teleRoute privs then "graphCovers_of_readers_tele" else match privs.length with | 0 => "graphCovers_of_readers" | 1 => "graphCovers_of_readers_ext" | _ => "graphCovers_of_readers_ext₂"}` \
    to the joint readers, which keep the valuation (`Keeps`){if !jp.opened.isEmpty then ", with the realisation `realise_tele` of the private bindings and the program's value at fuel 1 (it opens a pair; step G15.1)" else if jp.guard?.isNone then ", with the realisation `realise_tele` of the private bindings" else if jp.teleRoute privs then ", with the telescope extension `realises_tele` (`PubExt`: agreement, earlier observations, the domain at the end)" else match privs.length with
      | 0 => ""
      | 1 => ", with the extension `realises_priv` (`PubExt`: agreement, earlier observations, the domain at the end)"
      | _ => ", with the simultaneous extension `realises_privs` (`PubExt`: agreement, earlier observations, the domain at the end)"}, \
    from the schedule facts `{hR}` and `{hL}`; the user's statement by D2 (`coversAt_binders_dec`)" ++
    readLine ++ closedLine ++ m!"\nadded: {names ++ (read?.map (·.1)).toList}" }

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
  -- G4's exact case: one public pair, the first leading unknown, and nothing after it but the guard.
  if let [(x, 0)] := named then
    if pairs == [x] then
      -- Step G10.1: any binding after the pair (a `free` one, or since step G10 a shared choice)
      -- leaves G4's exact case for the joint route.
      let (_, args) ← viewTm src
      let some rest := args.back? | return some (x, src)
      let (c, _) ← viewTm rest
      -- Step G11.1: a body without a guard is not G4's case either (its readers read the guard).
      if c == ``Cleap.Source.Tm.guard then return some (x, src)
  -- Otherwise the joint route (step G7) or the number route decides.
  return none

/-! ## A user's readable theorem, by registration (step E10.1, A2 of doc/TASK-E10.md)

`@[logic_graph_read q]` on a theorem registers it as the readable theorem of `q`'s graph, read by
`#logic_graph_sound` and `#logic_graph_covers` exactly as a generated `q.graph_iff` would be. It is the
only way a user's theorem is used: a theorem under the name `q.graph_iff` without the attribute is
not. At registration the theorem must have the generator's shape, on the route `#logic_graph`
recorded: `∀ (x₁ … xₙ : Nat) (v : Val τ), selGraph q.sel q.body input v ↔ P`, with `input` the
decoded public input of the route (`(Val.ofNat x₁, …, ())`, or `(Val.pair (Val.ofNat k) (Val.ofNat j), ())`
for a public pair) and `τ` the body's result type. Anything else is refused with the generator's
error. A query with a readable theorem already recorded (generated or registered) is refused. -/

/-- The decoded public input of a route, at the binders `xs` (the statement of `q.graph_iff`). -/
def routeInput (route : GraphRoute) (xs : Array Expr) : MetaM Expr := do
  let ofNat (x : Expr) : MetaM Expr := mkAppM ``Cleap.Source.Val.ofNat #[x]
  match route with
  | .numbers =>
    let mut t := mkConst ``Unit.unit
    for x in xs.reverse do t ← mkAppM ``Prod.mk #[← ofNat x, t]
    return t
  | .pair =>
    let (k, j) := (xs[0]!, xs[1]!)
    mkAppM ``Prod.mk #[← mkAppM ``Cleap.Source.Val.pair #[← ofNat k, ← ofNat j], mkConst ``Unit.unit]
  | .joint .. => throwError "internal: the joint route (step G7) has no readable theorem's input"

/-- **Registers `thm` as the readable theorem of `q`** (A2), after checking its shape. -/
def registerRead (thm q : Name) : TermElabM Unit := do
  let refuse {α : Type} (msg : MessageData) : TermElabM α :=
    refuseG graphCmd m!"`{thm}` can't be registered as the readable theorem of `{q}`: {msg}"
  let some route ← routeOf? q
    | refuse m!"`{q}` has no graph (run `#logic_graph {q} public …` first)"
  if let some r ← readRecord? q then
    refuse m!"`{q}` already has a readable theorem, `{r.thm}` ({if r.generated then "generated" else "registered"})"
  let some ci := (← getEnv).find? thm | refuse m!"no such declaration"
  unless ci matches .thmInfo _ do refuse m!"it is not a theorem"
  let axs ← Lean.collectAxioms thm
  -- A proof by the placeholder axiom is refused: a read claim must rest on a proof.
  if axs.contains ``sorryAx then refuse m!"its proof uses the placeholder axiom `sorryAx`"
  let n ← match route with
    | .numbers => pure (← readPubs q).length
    | .pair => pure 2
    | .joint .. =>
      refuse m!"`{q}` is on the joint route (step G7), whose requests read no readable theorem"
  let resTy ← bodyResTy q
  let ok ← forallBoundedTelescope ci.type (some (n + 1)) fun ys body => do
    unless ys.size == n + 1 do
      return some m!"it quantifies over {ys.size} variable(s); the generator's statement quantifies \
        over {n} input number(s) and the result value"
    let xs := ys.pop
    for x in xs do
      unless ← isDefEq (← inferType x) (mkConst ``Nat) do
        return some m!"its input binder `{← ppExpr x}` is not a `Nat`"
    let v := ys.back!
    unless ← isDefEq (← inferType v) (mkApp (mkConst ``Cleap.Source.Val) resTy) do
      return some m!"its last binder is not a value of the result type {← ppExpr resTy}"
    let some (lhs, _) := body.iff?
      | return some m!"its conclusion is not an equivalence"
    let expected ← mkAppM ``Cleap.Bridge.Graph.selGraph
      #[mkConst (q ++ `sel), mkConst (q ++ `body), ← routeInput route xs, v]
    unless ← isDefEq lhs expected do
      return some m!"the left side of its equivalence is not the graph at the decoded input{indentD (toString (← ppExpr expected))}"
    return none
  if let some why := ok then refuse why
  recordRead q { thm, route, stmt := ci.type, generated := false }

syntax (name := logic_graph_read) "logic_graph_read " ident : attr

initialize registerBuiltinAttribute {
  name := `logic_graph_read
  descr := "registers a user's theorem as the readable theorem of a query's graph, read by the graph's evidence requests (TASK-E10, A2)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => Cleap.Meta.Atomic.atomically do
    unless kind == .global do throwError "logic: `logic_graph_read` must be global"
    let qId : Ident := ⟨stx[1]⟩
    -- As `logic_view`: a query is found by its lift `q.L` (the query's own name may not be a constant).
    let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))
    let q := l.getPrefix
    discard <| (registerRead decl q).run'.run' }

/-! ## The elaborators: one per command (step G6.3, U5)

Each request is recognised once, by one elaborator: `#logic_graph` by the public binders' types
(`pairRoute?`), the other two by the route `#logic_graph` recorded. A recognised request that can't be
proved gives its own error; nothing falls through to another elaborator. -/

/-- `#logic_graph q public x …`: a public pair, or named numbers. `#logic_graph q`, with no `public`
clause, is the closed request: every leading binding is private (step G11, Y2). -/
@[command_elab Cleap.Bridge.GraphGen.logicGraph]
def elabLogicGraph : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  -- Step G11.1 (Y2): no `public` clause is the closed request, the empty public telescope.
  let xs := if stx[2].isNone then #[] else stx[2][1].getArgs.map (·.getId)
  match ← Command.liftTermElabM (pairRoute? q xs) with
  | some (x, src) => atomically do
      let m ← runGraphPair q x 0 src
      recordRoute q .pair
      writeRecord q (pairRecord q)
      pure m
  | none =>
    -- Step G7: the joint route, decided by types only (no attempt and fall-back, H2).
    let joint? ← Command.liftTermElabM do
      let named ← publicPositions q xs
      let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
      return (← jointRoute? q named src).map (named, src, ·)
    match joint? with
    | some (named, src, _) => atomically (runGraphJoint q named src)
    | none => atomically do
        let m ← runGraph q xs
        recordRoute q .numbers
        -- R4.1 (S1; Fable's ruling 1 on R4): every non-empty selection of public numbers has a
        -- selection record (the syntax requires at least one public name).
        writeRecord q (selectionRecord q)
        pure m

/-- `#logic_graph_sound q`, on the route of `q`'s graph. -/
@[command_elab Cleap.Bridge.GraphGen.logicGraphSound]
def elabLogicGraphSound : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  match ← Command.liftTermElabM (routeOf? q) with
  | some .pair => atomically (runSoundPair q)
  | some (.joint m _) => atomically (runSoundJoint q m) (discard <| emitNoSupplyEvidence q)
  | some .numbers | none => atomically (runSound q) (discard <| emitNoSupplyEvidence q)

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
  | some (.joint m _) => atomically (runCoversJoint q m sched?) (discard <| emitNoSupplyEvidence q)
  | some .numbers | none => atomically (runCovers q sched?) (discard <| emitNoSupplyEvidence q)

end Cleap.Bridge.GraphGenPair
