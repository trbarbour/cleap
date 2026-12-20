import Cleap.Bridge.GraphGen
import Cleap.Bridge.GraphPair
import Cleap.Meta.PairEnvEmit

/-!
# Cleap.Bridge.GraphGenPair: the graph requests for a public pair (step G4.1, G4.2)

doc/TASK-G4.md M2–M4; Fable's ruling on G4 (1f). The three requests of `Cleap.Bridge.GraphGen`
(`#logic_graph`, `#logic_graph_sound`, `#logic_graph_covers`) for a query whose one public binder is
a pair, read by the joint readers of step V11. This module adds a second elaborator to each of the
three commands: it takes the request when the query is on the pair route and otherwise leaves it
to the library's elaborator (`throwUnsupportedSyntax`). It lives apart from `GraphGen` because the
joint readers (`Cleap.Bridge.PairEnvJoint`, `Cleap.Meta.PairEnvEmit`) are not in the library's
reusable bridge (the module inventory classifies them with the examples).

* `#logic_graph q public p`, `p` the query's first leading unknown, of pair type, and its only
  public binder: `q.sel`, `q.body`, `q.opened` (kernel-checked), `q.pub`, `q.env` (the realisation
  of `#logic_pair_source`), `q.envReads`, `q.graph` (`envQuery`), `q.pubTyped`. A pair among
  several public binders is refused by name (G4.6).
* `#logic_graph_sound q`: `q.graphSound` (`graphSound_of_readers`), the user's `q.soundAt`, and the
  closed `q.soundOfGraph` by hiding the input (V11's statement).
* `#logic_graph_covers q [at sch]`: `q.graphCovers` (`graphCovers_of_readers`, with `Keeps` from the
  readers), the user's `q.coversAt`, and the closed `q.coveredOfGraph`.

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
  [`sel, `body, `opened, `pub, `env, `envReads, `graph, `pubTyped].map (q ++ ·)

/-- Is this query on the public-pair route (its first request emitted `q.env`)? -/
def isPairRoute (q : Name) : MetaM Bool := do
  let env ← getEnv
  return env.contains (q ++ `env) && env.contains (q ++ `envReads)

/-- The input of the user's statement: the pair `(k, j)`. -/
def pairInput : TermElabM Term :=
  `(Cleap.Source.Val.pair (Cleap.Source.Val.ofNat k) (Cleap.Source.Val.ofNat j))

/-- **`#logic_graph q public p`, for a public pair.** -/
def runGraphPair (q : Name) (x : Name) (j : Nat) (src : Expr) : TermElabM Report := do
  for n in pairGraphNames q do
    if (← getEnv).contains n then
      refuseG graphCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let jp ← Cleap.Meta.PairEnvEmit.jointPartsOf q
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
  -- `q.env` and `q.graph` are bundles: the realisation carries the pair's `Faithful` instance (whose
  -- injectivity proof uses `propext`), and the query carries its invariance proof.
  addGenDefT graphCmd (q ++ `env)
    (← `(Nat → KicsLean.Valuation → Cleap.Source.Env [$pairTy])) jp.env (bundle := true)
  addGenClaim graphCmd (q ++ `envReads)
    (← `(Cleap.Bridge.Graph.EnvReads (Cleap.Bridge.Graph.iface $(id `pub)) $(id `env)))
    (← `(Cleap.Bridge.Graph.envReads_real $(jp.real) (by decide)))
  addGenDefT graphCmd (q ++ `graph) (← `(KicsLean.Graph.Query (Cleap.Source.Val $pairTy)))
    (← `(Cleap.Bridge.Graph.envQuery (Cleap.Bridge.Graph.iface $(id `pub)) $(id `env)
      $(id `envReads) $(id `body))) (bundle := true)
  addGenClaim graphCmd (q ++ `pubTyped)
    (← `($(id `ctx) $(id `pub) = some (KicsLean.Site.data (.prod .nat .nat)))) (← `(by decide))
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
  let jp ← Cleap.Meta.PairEnvEmit.jointPartsOf q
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
    (← `(fun k j σ v h => Cleap.Bridge.Graph.soundAt_env $(id `envReads)
      (s := $(id `sel)) (dec := fun σ => (Cleap.Bridge.Graph.pairAt σ $(id `pub), ())) (fun _ => rfl) $(id `graphSound)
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
  let jp ← Cleap.Meta.PairEnvEmit.jointPartsOf q
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let schS := mkCIdent sched
  addGenClaim coversCmd gcName
    (← `(KicsLean.Graph.GraphCovers
      (Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub))) $(id `graph)
      (Cleap.Bridge.Graph.LateRep $(id `ctx) $schS $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphCovers_of_readers $(id `envReads) $schS $(mkCIdent hR) $(mkCIdent hL)
      $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
      $(jp.hP)
      $(jp.sG) $(jp.sR) (Cleap.Bridge.PairEnvJoint.Keeps.of $(jp.cG) $(jp.cR))))
  let u ← pairInput
  addGenClaim coversCmd caName
    (← `(∀ (k j : Nat) v, Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) ($u, ()) v →
      ∃ σ, Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub)) σ ∧
        Cleap.Bridge.Graph.pairAt σ $(id `pub) = $u ∧
        Cleap.Bridge.Graph.LateRep $(id `ctx) $schS $(id `L) Cleap.Bridge.scalarView σ v))
    (← `(fun k j v hg => Exists.elim
      (Cleap.Bridge.Graph.coversAt_env $(id `envReads)
        (s := $(id `sel)) (dec := fun σ => (Cleap.Bridge.Graph.pairAt σ $(id `pub), ())) (fun _ => rfl)
        (Cleap.Bridge.Graph.dec_agree $(id `envReads) (fun σ => Cleap.Bridge.Graph.pairAt σ $(id `pub))
          (fun _ => rfl))
        $(mkCIdent gcName)
        (Cleap.Bridge.Graph.dom_of_total $(jp.real) (by decide) (by decide) _
          (fun σ => Cleap.Bridge.Graph.pairAt σ $(id `pub)) (fun _ => rfl)
          (Cleap.Source.Total.pair (Cleap.Source.Total.ofNat k) (Cleap.Source.Total.ofNat j)))
        v hg)
      (fun σ h => ⟨σ, h.1, congrArg Prod.fst h.2.1, h.2.2⟩)))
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

/-! ## The elaborators: the pair route, else the library's -/

/-- `#logic_graph q public p` for a public pair; any other request goes to
`Cleap.Bridge.GraphGen.elabLogicGraph`. -/
@[command_elab Cleap.Bridge.GraphGen.logicGraph]
def elabLogicGraphPair : Command.CommandElab := fun stx => do
  if stx[2].isNone then throwUnsupportedSyntax
  let q ← Command.liftTermElabM (queryOf stx[1])
  let xs := stx[2][1].getArgs.map (·.getId)
  let some (x, src) ← Command.liftTermElabM (pairRoute? q xs) | throwUnsupportedSyntax
  atomically (runGraphPair q x 0 src)

/-- `#logic_graph_sound q` on the pair route; otherwise `Cleap.Bridge.GraphGen.elabLogicGraphSound`. -/
@[command_elab Cleap.Bridge.GraphGen.logicGraphSound]
def elabLogicGraphSoundPair : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  unless ← Command.liftTermElabM (isPairRoute q) do throwUnsupportedSyntax
  atomically (runSoundPair q)

/-- `#logic_graph_covers q [at sch]` on the pair route; otherwise
`Cleap.Bridge.GraphGen.elabLogicGraphCovers`. -/
@[command_elab Cleap.Bridge.GraphGen.logicGraphCovers]
def elabLogicGraphCoversPair : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  unless ← Command.liftTermElabM (isPairRoute q) do throwUnsupportedSyntax
  let sched? ← if stx[2].isNone then pure none
    else do
      let n ← Command.liftTermElabM
        (realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := `ident) stx[2][1]))
      pure (some n)
  atomically (runCoversPair q sched?)

end Cleap.Bridge.GraphGenPair
