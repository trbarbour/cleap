import Lean
import Cleap.Meta.Atomic

/-!
# Step E8: a failed generator leaves nothing (the test command, T1)

doc/TASK-E8.md H1, H2, T1. **`#e8_rollback k E in cmd`** runs `cmd`, an invocation of the generator
entry point `E` of kind `k` (`command`, `attribute`, `deriving`), with `cleap.test.injectFailure` set:
the generator's shared wrapper (`Cleap.Meta.Atomic.atomically`) then injects a kernel error after the
generator's own work, after its last declaration and registration, and must roll all of it back. The
check fails unless:

1. the injected failure fired (so `E` runs under the shared wrapper);
2. the module gained no declaration: none of the generator's, and no recovery axiom (Lean adds the
   kernel-rejected declaration's name as an axiom before the error is raised);
3. no environment extension gained an entry the module would export: no claim slot, no origin record,
   no audit record, no registration of any kind (counted over every persistent extension, as the
   module's `.olean` would hold them);
4. a retry under the same names, without injection, succeeds with no error (run in a dry run, so the
   fixture that follows can make the same request again).

It prints how many declarations the retry adds: the work the failed attempt had done before the
injection. **`#e8_rollback_complete`** fails, naming it, on a generator of `multiDeclarationGenerators`
(E8.1's list) with no passing check in the environment.
-/

open Lean Elab Command

namespace Cleap.Bridge.E8Rollback

/-- **E8.1: the generators that emit more than one declaration**, by entry point (kind and name), with
what they emit. Found by reading every generator entry point (`#registration_entry_points`) and the
registration fixtures' pinned outputs. -/
def multiDeclarationGenerators : List (String × Name × String) := [
  ("deriving", `Cleap.Lifted, "the lifted type group, its predicates, instances and lemmas"),
  ("command", `Cleap.Meta.elabLogicDef, "`@[logic] def`: the skeleton, the lift and its evidence"),
  ("command", `Cleap.Meta.elabLogicMutual, "a `mutual` block of `@[logic]` definitions"),
  ("attribute", `logic_narrowing, "the tier 1 lift of an existing definition and its evidence"),
  ("command", `Cleap.Meta.PairGen.elabLogicPairing, "`q.T`, `q.toRef_eq`, `q.cmpF`, `q.snd`"),
  ("command", `Cleap.Meta.PairGen.elabLogicPairingSnd, "`q.T`, `q.toRef_eq`, `q.snd`"),
  ("command", `Cleap.Meta.PairGen.elabLogicPairingCmpF, "`q.T`, `q.toRef_eq`, `q.cmpF`"),
  ("command", .str `Cleap.Meta.PairGen "_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_target__1",
    "`q.T`, `q.toRef_eq`"),
  ("command", `Cleap.Meta.PairGen.elabLogicDeriveClaims, "the claims, `q.natOnly`, `q.noAtom`"),
  -- Step G6.3: one elaborator per graph command, for both routes (named numbers, and the public pair
  -- of step G4, whose rollback checks are step E9.2's, T2).
  ("command", `Cleap.Bridge.GraphGenPair.elabLogicGraph,
    "the graph, its parts and their typing; for a public pair `q.sel` … `q.pubTyped`, two of them bundles (`q.env`, `q.graph`)"),
  ("command", `Cleap.Bridge.GraphGenPair.elabLogicGraphSound, "the closed halves and the soundness"),
  ("command", `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers, "the closed halves and the coverage"),
  ("command", `Cleap.Meta.PairEnvEmit.elabLogicPairSource, "`q.source`, `q.sourceA`"),
  ("command", `Cleap.Meta.PairGen.elabLogicSummary,
    "`u.summary`, `u.origins`, `u.lam<i>.summary`, `u.lam<i>.origins` per unit"),
  ("command", `Cleap.Bridge.REP6Follows.elabLogicFollowsMatch,
    "for a query with a `match`: that its function reads one field, and that the query follows a term (step REP6)"),
  -- Step R1 (doc/TASK-R1.md P11): the declared rule table of a query.
  ("command", `Cleap.Bridge.NegTableGen.elabLogicNegTable,
    "`q.negChecker` … `q.reply`, the table's specification, rules, run, two registered claims"),
  ("command", `Cleap.Bridge.REP7Read.elabLogicWritten,
    "the logic definitions of a block, and `q.written`, their text (step REP7)"),
  ("command", `Cleap.Bridge.REP8Read.elabLogicWrittenMatch,
    "the logic definitions of a block with one `match`, `q.written`, and that `q` follows its text (step REP8)")]

/-- **E9: the generators that emit one declaration** (W1 and criterion 1 of doc/TASK-E9.md: every
command that emits a declaration owes a rollback test as well as a registration test), by entry point,
with what they emit. Found from the registration fixtures' pinned outputs (`recorded 1`). -/
def singleDeclarationGenerators : List (String × Name × String) := [
  ("command", .str `Cleap.Meta "_aux_Cleap_Meta_Admissible___elabRules_Cleap_Meta_command#logic_witness__1",
    "the witness of a lifted type's admissibility"),
  ("command", .str `Cleap.Meta.PairGen "_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_rec_supply__1",
    "`f.recSupply`"),
  ("command", `Cleap.Bridge.M19Confirm.elabLogicNegConfirm,
    "the theorem that one certificate excludes a value, or every value (step M19)"),
  ("command", `Cleap.Bridge.REP2Follows.elabLogicFollows,
    "the theorem that a query follows a supplied term (step REP2)"),
  ("command", `Cleap.Meta.elabCountGate, "the count gate's declaration")]

/-- **E9.2: the injection points inside a generator** (W2 of doc/TASK-E9.md), by entry point: after
the first declaration (`"decl"`) for each, and after the first bundle is registered (`"bundle"`) where
the generator emits one. These are checked besides E8's injection after the generator's own work.
Only the graph request for a public pair emits bundles (`q.env`, `q.graph`); its two later requests
and the pair-source emitter emit theorems only. Step G6.4 (T3) adds `"readers"` to the covers request:
before the coverage claim proved from the joint readers' completeness. -/
def injectionPoints : List (String × Name × List String) := [
  ("command", `Cleap.Meta.PairEnvEmit.elabLogicPairSource, ["decl"]),
  ("command", `Cleap.Bridge.GraphGenPair.elabLogicGraph, ["decl", "bundle"]),
  ("command", `Cleap.Bridge.GraphGenPair.elabLogicGraphSound, ["decl"]),
  ("command", `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers, ["decl", "readers"]),
  ("command", `Cleap.Bridge.M19Confirm.elabLogicNegConfirm, ["decl"]),
  ("command", `Cleap.Bridge.REP6Follows.elabLogicFollowsMatch, ["decl"]),
  ("command", `Cleap.Bridge.REP8Read.elabLogicWrittenMatch, ["decl", "reads"]),
  ("command", `Cleap.Bridge.NegTableGen.elabLogicNegTable, ["decl", "bundle"])]

/-- The entry points a passing `#e8_rollback` checked in this environment. -/
initialize rollbackCheckedExt : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- What the module would export: its declarations, and the number of entries of every persistent
environment extension (as `Lean.mkModuleData` computes them). -/
structure Exported where
  decls : Array Name
  entries : Array (Name × Nat)

/-- The module's exported state now. -/
def exported : CommandElabM Exported := do
  let env ← getEnv
  let decls := env.constants.foldStage2 (fun s n _ => s.push n) #[]
  let pExts ← persistentEnvExtensionsRef.get
  let entries := pExts.map fun pExt => Id.run do
    let mut asyncMode := pExt.toEnvExtension.asyncMode
    if asyncMode matches .async _ then asyncMode := .sync
    let st := pExt.getState (asyncMode := asyncMode) env
    (pExt.name, (pExt.exportEntriesFn env st).private.size)
  return { decls, entries }

/-- What `now` has that `before` hadn't: declarations, and extensions whose entries changed. -/
def gained (before now : Exported) : List Name × List (Name × Nat × Nat) :=
  let old : NameSet := before.decls.foldl (·.insert ·) {}
  let decls := now.decls.filter (!old.contains ·) |>.qsort Name.lt |>.toList
  let exts := now.entries.toList.filterMap fun (n, k) =>
    match before.entries.find? (·.1 == n) with
    | some (_, k0) => if k == k0 then none else some (n, k0, k)
    | none => if k == 0 then none else some (n, 0, k)
  (decls, exts)

/-- The entry points and injection points a passing `#e8_rollback … at p` checked (step E9.2). -/
initialize injectionCheckedExt : SimplePersistentEnvExtension (String × Name × String)
    (Array (String × Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- `#e8_rollback k E in cmd` injects after the generator's own work (step E8);
`#e8_rollback k E at "p" in cmd` injects at the generator's checkpoint `p` instead (step E9.2,
`cleap.test.injectAt`): `"decl"` after its first declaration, `"bundle"` after its first bundle. -/
syntax (name := e8Rollback) "#e8_rollback " (&"command" <|> "attribute" <|> "deriving") ident
  (" at " str)? " in " command : command

@[command_elab e8Rollback] def elabE8Rollback : CommandElab := fun stx => do
  let kind := if stx[1].isAtom then stx[1].getAtomVal else stx[1][0].getAtomVal
  let entry := stx[2].getId
  let point? := if stx[3].isNone then none else stx[3][1].isStrLit?
  let cmd := stx[5]
  let msgs0 := (← get).messages
  let before ← exported
  -- 1–3: the injected failure, after the generator's own work, or at its checkpoint.
  let inject (o : Options) : Options :=
    let o := Elab.async.set o false
    match point? with
    | none => Cleap.Meta.Atomic.cleap.test.injectFailure.set o true
    | some p => Cleap.Meta.Atomic.cleap.test.injectAt.set o p
  let whereText := match point? with
    | none => "after its own work"
    | some "decl" => "after its first declaration"
    | some "bundle" => "after its first bundle"
    | some p => s!"at its checkpoint \"{p}\""
  withScope (fun sc => { sc with opts := inject sc.opts }) (elabCommand cmd)
  let new := (← get).messages.toList.drop msgs0.toList.length
  let texts ← new.mapM fun m => return (m.severity, ← m.data.toString)
  let after ← exported
  modify fun st => { st with messages := msgs0 }
  let fired := texts.any fun (sev, t) =>
    sev == .error && (t.splitOn Cleap.Meta.Atomic.injectedMarker).length > 1
  unless fired do
    throwError m!"rollback: the injected failure did not fire, so `{entry}` does not run under the shared wrapper (`Cleap.Meta.Atomic.atomically`), or it failed first:\n{"\n".intercalate (texts.map (·.2))}"
  let (decls, exts) := gained before after
  unless decls.isEmpty && exts.isEmpty && !(← getEnv).contains Cleap.Meta.Atomic.injectedName do
    let ds := decls.map fun n => s!"  declaration {n}"
    let es := exts.map fun (n, k0, k) => s!"  extension {n}: {k0} entries before, {k} after"
    throwError m!"rollback: {kind} `{entry}`: the failed request left something behind (H2 of doc/TASK-E8.md):\n{"\n".intercalate (ds ++ es)}"
  -- 4: the retry, under the same names, in a dry run.
  let (n, errs) ← Cleap.Meta.Atomic.dryRun do
    let msgs1 := (← get).messages
    let b ← exported
    elabCommand cmd
    let errs ← ((← get).messages.toList.drop msgs1.toList.length).filterMapM fun m =>
      if m.severity == .error then some <$> m.data.toString else pure none
    let (ds, _) := gained b (← exported)
    return (ds.length, errs)
  unless errs.isEmpty do
    throwError m!"rollback: {kind} `{entry}`: the retry under the same names failed:\n{"\n".intercalate errs}"
  match point? with
  | none => modifyEnv fun env => rollbackCheckedExt.addEntry env (kind, entry)
  | some p => modifyEnv fun env => injectionCheckedExt.addEntry env (kind, entry, p)
  logInfo m!"rollback: {kind} `{entry}`: the injected kernel failure {whereText} left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds {n} declarations"

/-- The report of what a command added: its declarations, and the entries of the project's
extensions (`Cleap.*`), by extension. -/
def gainsText (before now : Exported) : String :=
  let (decls, exts) := gained before now
  -- By name: the order in which the extensions were registered is Lean's own business.
  let exts := (exts.filter fun (n, _, _) => (`Cleap).isPrefixOf n).mergeSort fun a b =>
    a.1.toString ≤ b.1.toString
  let ds := if decls.isEmpty then "  declarations: none" else
    "  declarations:\n" ++ "\n".intercalate (decls.map (s!"    {·}"))
  let es := if exts.isEmpty then "  extension entries: none" else
    "  extension entries:\n" ++ "\n".intercalate (exts.map fun (n, k0, k) =>
      s!"    {n}: {if k ≥ k0 then "+" else "-"}{if k ≥ k0 then k - k0 else k0 - k}")
  s!"{ds}\n{es}"

syntax (name := e8Gains) "#e8_gains " " in " command : command

/-- `#e8_gains in cmd`: runs `cmd`, keeping what it does, then reports what the module gained:
declarations and entries of the project's extensions (T2, T3: what a request committed, and that it
disturbed nothing else). -/
@[command_elab e8Gains] def elabE8Gains : CommandElab := fun stx => do
  let before ← exported
  elabCommand stx[2]
  logInfo m!"gained:\n{gainsText before (← exported)}"

syntax (name := e8Dry) "#e8_dry" (ppLine command)* ppLine "#e8_dry_end" : command

/-- `#e8_dry cmd* #e8_dry_end`: runs the commands in order, then restores the environment, keeping
their messages: a fixture that leaves no declaration behind. -/
@[command_elab e8Dry] def elabE8Dry : CommandElab := fun stx =>
  Cleap.Meta.Atomic.restoringEnv do
    for c in stx[1].getArgs do elabCommand c

/-- The generators of `multiDeclarationGenerators` with no passing `#e8_rollback` in `checked`. -/
def missingRollbackChecks (checked : Array (String × Name)) : List String :=
  (multiDeclarationGenerators.filterMap fun (k, e, _) =>
    if checked.contains (k, e) then none
    else some s!"E8.1: the generator {k} `{e}` emits several declarations and has no passing rollback check (`#e8_rollback`)") ++
  (singleDeclarationGenerators.filterMap fun (k, e, _) =>
    if checked.contains (k, e) then none
    else some s!"E9: the generator {k} `{e}` emits a declaration and has no passing rollback check (`#e8_rollback`)")

/-- The injection points of `injectionPoints` with no passing `#e8_rollback … at p` in `checked`. -/
def missingInjectionChecks (checked : Array (String × Name × String)) : List String :=
  injectionPoints.flatMap fun (k, e, ps) => ps.filterMap fun p =>
    if checked.contains (k, e, p) then none
    else some s!"E9.2: the generator {k} `{e}` has no passing rollback check with a failure injected at \"{p}\" (`#e8_rollback … at \"{p}\"`)"

/-- `#e9_injection_complete`: every injection point of `injectionPoints` has a passing check. -/
elab "#e9_injection_complete" : command => do
  let missing := missingInjectionChecks (injectionCheckedExt.getState (← getEnv))
  unless missing.isEmpty do throwError ("\n".intercalate missing)
  -- Count-free (integration rule I1, doc/CHECKS.md); non-vacuous by the guard.
  if injectionPoints.isEmpty then throwError "rollback: no injection points listed"
  logInfo m!"rollback: every injection point inside a generator leaves nothing after an injected failure, and a retry succeeds"

elab "#e8_rollback_complete" : command => do
  let checked := rollbackCheckedExt.getState (← getEnv)
  let missing := missingRollbackChecks checked
  unless missing.isEmpty do throwError ("\n".intercalate missing)
  -- Count-free (integration rule I1, doc/CHECKS.md); non-vacuous by the guard.
  if multiDeclarationGenerators.isEmpty || singleDeclarationGenerators.isEmpty then
    throwError "rollback: a generator list is empty"
  logInfo m!"rollback: every generator, whether it emits several declarations or one, leaves nothing after an injected failure, and a retry succeeds"

end Cleap.Bridge.E8Rollback
