import Audit.Inventory
import Cleap.Meta.Body
import Cleap.Meta.Ext
import Cleap.Meta.Capability
import Cleap.Meta.CountGate
import Cleap.Meta.Keys
import Cleap.Meta.Provider
import Cleap.Meta.PairTarget

/-!
# `lake exe coverage`: expected against checked (step E4.3, doc/TASK-E4.md H6–H8; step E6.1)

Usage: `lake exe coverage [--job MODULE]... [--expect MODULE]... [--repin]` (default jobs:
`Audit.Inventory.auditJobs`). Run after `lake build`. The unit is **a pair of audit kind and
declaration name** (doc/TASK-E6.md Q1): kinds `decl` (`generatedExt`), `proof` (`generatedProofExt`),
`gate` (`gateDeclExt`) and `type` (`generatedTypeExt`). It

1. checks that every module of the inventory that is not a fixture has been built (its `.olean`
   exists): a module in no build target fails here, named, so the expected set below really is
   "every production module from the build targets";
2. loads one environment from every such module except those in `separateModules`, and collects,
   per module, the pairs its recording extensions hold: **expected**; a fixture in that environment
   fails;
3. loads each module of `separateModules` on its own and checks it records nothing, of any kind;
4. loads each audit job, checks that no fixture is in its imports (C6) and that the job itself records
   nothing to audit, and takes the pairs **the audit commands run in the job's own module** report
   having checked (`auditRunExt`): **checked**. A job that imports a module and doesn't run the
   audit on it contributes nothing for it (Q2), whatever that module's own audit commands recorded;
5. with the ordinary jobs, requires that there is **no** count-gate bypass (`Cleap.Meta.gateBypasses`)
   in the main environment or in a module loaded on its own, and that no job's gate audit reported one
   (step E7.2): the deliberate bypasses are a fixture's. With jobs named by `--job` (a test
   configuration), requires each such bypass to be among those a run of `#count_gate_audit` in a job's
   own module reported when it ran (`auditBypassExt`), which its pinned output lists; a bypass declared
   after the audit command is not counted (step E6.1);
6. runs **the owner scan** (step E5.2, `Cleap.Meta.ownerScan`) in the main environment and in each
   module loaded separately, and reports the union (J6): an instance of a library class on an owned
   lift, exported from a module outside its owner's, fails, named with its module;
6b. refuses **competing providers** of a derived lemma in the main environment (step E13.2,
   `Cleap.Meta.Provider.providerConflicts`): a provided name that another module also derived or
   registered fails, naming the modules, read from each module's own entries;
6c. refuses **a name derived in two modules with no provider** (step E14.1), unless
   `derivedTwiceExceptions` lists the name with exactly those modules; an entry that names a module
   other than a test's, or that nothing matches any more, fails too;
7. compares expected and checked **by pair**, both ways (`coverageDiff`): an expected pair no job
   checked fails, naming it and its module, even when the totals agree (C4, C5); so does a checked
   pair nothing expects. It prints, per kind, the three states (step E7.6): expected, examined and
   verdict met (`countsLine`);
8. with the ordinary jobs, compares **the per-module pins** (integration step I2, `pinTable`): the
   counts per profile that the jobs computed, summed per declaring module, against the files under
   `Audit/pins/`; a missing, stale or different file fails. `--repin` rewrites them instead.
   Family `keys` (step P17.3, doc/TASK-P17.md S6, S7): each module's **local facts** of programs
   without keys (`Cleap.Meta.keysPinTable`: *inapplicable*, or *missing proof* with its cause, one
   line per declaration). The *dependent* class is never pinned: it is recomputed here from the
   callees' facts (`keysClassify`), and the check fails, count-free, on a dependent whose chain
   ends at no local fact and on a generator fault. The totals per class and cause, and per proof
   form (step P17.1), are printed, never pinned. Family `records` (step V19.1, doc/TASK-V19.md J1):
   each keyed body's outcome under the record-guided validator, one line per body in the file of
   the module that wrote its key (`recordsPinTable`): validated, failed, or no record with its
   typed cause; no total is pinned. Family `knots` (step P19.5, doc/TASK-P19.md R6, T5): the knot
   table of each module's future-form key proofs, one line per lift (`Cleap.Meta.knotsPinTable`:
   the internal hypotheses over future frames, the public obligation after the wrapper, and whether
   a call site uses a proper extension); no total is pinned. `--pin-root DIR` compares against `DIR`.

`--expect M...` is a test configuration (T2): the expected pairs come from the environment of `M...`
instead of the main environment, steps 1, 3 and the fixture rules for `M...` are skipped.
`lake exe coverage --owner-scan M...` runs only the owner scan, on the environment of `M...` (C10).

Exit code 0 when the two sets are equal and nothing else failed, 1 otherwise, 2 on bad arguments.
-/

open Lean

namespace Audit.Coverage

open Cleap.Meta Audit.Inventory Cleap.Meta.Inventory

/-- The pairs of audit kind and declaration name a module's recording extensions hold, by module
index (step E6.1: *expected*). -/
def contributed (env : Environment) (i : Nat) : Array (AuditKind × Name) :=
  (Cleap.Meta.generatedExt.getModuleEntries env i).map (.decl, ·) ++
  (Cleap.Meta.generatedProofExt.getModuleEntries env i).map (.proof, ·) ++
  (Cleap.Meta.gateDeclExt.getModuleEntries env i).map (fun (_, g) => (.gate, g)) ++
  (Cleap.Meta.generatedTypeExt.getModuleEntries env i).map (.type, ·)

/-- The pairs the audit commands run in a module report having checked, by module index (step
E6.1: *checked*, Q2: a module's own entries only). -/
def checkedBy (env : Environment) (i : Nat) : Array (AuditKind × Name) :=
  Cleap.Meta.auditRunExt.getModuleEntries env i

/-- The bypasses the gate audit run in a module reported, by module index (its own entries only). -/
def bypassesCheckedBy (env : Environment) (i : Nat) : Array Name :=
  Cleap.Meta.auditBypassExt.getModuleEntries env i

/-- Loads an environment from modules, with every body (step I15, N5). -/
def load (mods : Array Name) : IO Environment := do
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  if let .error e := requireBodies env then throw <| .userError s!"coverage: {e}"
  return env

/-- The command line: audit jobs (`--job M`) and, for a test configuration, the modules whose
recording extensions give the expected pairs (`--expect M`, step E6 T2) instead of the main
environment. -/
structure Args where
  jobs : List Name := []
  expect : List Name := []
  /-- `--repin`: rewrite the per-module pin files instead of comparing them (step I2). -/
  repin : Bool := false
  /-- `--pin-root DIR`: compare against (or rewrite) the pins under `DIR` instead of `Audit/pins`
  (step P17.3: the self-test's doctored copy). -/
  pinRoot : Option String := none

/-- Reads the command line, in order. -/
def argsOf (args : List String) : Except String Args :=
  go args {}
where
  go : List String → Args → Except String Args
    | [], a => .ok { a with jobs := a.jobs.reverse, expect := a.expect.reverse }
    | "--job" :: m :: rest, a => go rest { a with jobs := m.toName :: a.jobs }
    | "--expect" :: m :: rest, a => go rest { a with expect := m.toName :: a.expect }
    | "--repin" :: rest, a => go rest { a with repin := true }
    | "--pin-root" :: d :: rest, a => go rest { a with pinRoot := some d }
    | x :: _, _ => .error s!"unknown argument {x}"

#guard (argsOf ["--expect", "A", "--job", "B", "--job", "C"]).toOption.map (fun a => (a.expect, a.jobs)) ==
  some ([`A], [`B, `C])
#guard (argsOf ["--bogus"]).toOption.isNone
#guard (argsOf ["--repin"]).toOption.map (·.repin) == some true
#guard (argsOf ["--pin-root", "/tmp/p"]).toOption.map (·.pinRoot) == some (some "/tmp/p")

/-- A name as JSON, one element per component (a string, or a number for a numeric component),
so that any component, `«two words»` included, survives the child process exactly. -/
def nameToJson (n : Name) : Json :=
  .arr (n.componentsRev.reverse.toArray.map fun
    | .str _ s => Json.str s
    | .num _ k => Json.num (JsonNumber.fromNat k)
    | .anonymous => Json.null)

/-- The inverse of `nameToJson`; anything else is an error. -/
def nameOfJson : Json → Except String Name
  | .arr cs => cs.foldlM (init := Name.anonymous) fun n c => match c with
    | .str s => pure (.str n s)
    | .num ⟨k, 0⟩ => if k ≥ 0 then pure (.num n k.toNat) else throw s!"bad name component {c}"
    | _ => throw s!"bad name component {c}"
  | j => throw s!"bad name {j}"

-- The encoding round-trips names a space-separated format would split or merge (Codex, PR 181).
#guard (nameOfJson (nameToJson `«two words».L)).toOption == some `«two words».L
#guard (nameOfJson (nameToJson (.num `x 1))).toOption == some (.num `x 1)
#guard (nameOfJson (nameToJson `x.«1»)).toOption == some `x.«1»
#guard (nameOfJson (nameToJson `x.«1»)).toOption != some (.num `x 1)

/-- A module name as a command-line argument of the child process: module names are plain
dotted identifiers (the inventory's, and file names), so `toString` and `String.toName` agree. -/
def nameArg (m : Name) : String := m.toString (escape := false)

/-- The owner scan of an environment (step E5.2). -/
def ownerScanOf (env : Environment) : IO (Array OwnerFinding) := do
  let (fs, _, _) ← (Cleap.Meta.ownerScan).toIO { fileName := "<coverage>", fileMap := default } { env }
  return fs

/-- A finding as a JSON record. -/
def ownerRecord (f : OwnerFinding) : Json :=
  .arr #[.str "owner", nameToJson f.inst, nameToJson f.cls, nameToJson f.lift,
    nameToJson (f.module.getD .anonymous), .str f.scope.describe, .bool f.flagged]

/-- The count gate's bypasses in an environment (`Cleap.Meta.gateBypasses`). -/
def bypassesOf (env : Environment) : IO (Array Name) := do
  -- Without the gate's home module no gate exists, and the audit has nothing to read.
  if (env.getModuleIdx? `KicsLean.CapsuleCount).isNone then return #[]
  let (bs, _) ← (Cleap.Meta.gateBypasses.run').toIO { fileName := "<coverage>", fileMap := default } { env }
  return bs

/-- The local facts of programs without keys in an environment, each with the module that
recorded it (step P17.3). -/
def keysFactsOf (env : Environment) : Array KeysFact :=
  keysFacts env (keysRecords env (current := false))

/-- Every keyed body's outcome in an environment (step V19.1, `Cleap.Meta.PairGen.recordOutcomes`). -/
def recordOutcomesOf (env : Environment) : IO (Array (Name × Name × Cleap.Meta.PairGen.Verdict)) := do
  let (rs, _, _) ← (Cleap.Meta.PairGen.recordOutcomes).toIO
    { fileName := "<coverage>", fileMap := default, maxHeartbeats := 0 } { env }
  return rs

/-- **The records pin family (step V19.1, doc/TASK-V19.md J1)**: one file `records/M.pin` per module
that wrote a record key, one line per keyed body, `<declaration>: <outcome>` (validated, failed, or
no record with its cause), sorted. The outcomes are pinned apart per module; no total is pinned. -/
def recordsPinTable (rows : Array (Name × Name × String)) : List (String × String) := Id.run do
  let mut byFile : Std.HashMap String (Array String) := {}
  for (m, d, t) in rows do
    let p := s!"records/{m.toString (escape := false)}.pin"
    byFile := byFile.insert p ((byFile.getD p #[]).push s!"{d.toString (escape := false)}: {t}")
  return (byFile.toList.map fun (p, ls) => (p, "\n".intercalate (ls.qsort (· < ·)).toList ++ "\n")).mergeSort
    (fun a b => a.1 ≤ b.1)

#guard recordsPinTable #[(`M, `b.G, "validated"), (`M, `a.L, "no record: no key"), (`N, `c.G, "failed")] ==
  [("records/M.pin", "a.L: no record: no key\nb.G: validated\n"), ("records/N.pin", "c.G: failed\n")]

/-- **One load, in its own process** (`--load M...`): prints a JSON record `["module", M]` for each
module of the environment loaded from `M...`; `["exp", K, M, N]` for each pair of audit kind `K` and
declaration `N` that module `M`'s recording extensions hold; `["chk", K, M, N]` for each pair the
audit commands run in `M` report having checked; `["chkbypass", M, N]` for each count-gate bypass
`N` the gate audit run in `M` reported; an owner-scan record per instance on an owned lift;
and `["bypass", N, M]` per count-gate bypass `N` in the environment, declared in `M` (names as component arrays, `nameToJson`).
Each environment is loaded in a child process, so memory is returned to the system between loads (an
environment's memory-mapped files are released only when its process ends). -/
def dumpLoad (mods : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← load mods.toArray
  let out ← IO.getStdout
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    out.putStrLn (Json.compress (.arr #[.str "module", nameToJson m]))
    for (k, n) in contributed env i do
      out.putStrLn (Json.compress (.arr #[.str "exp", .str k.name, nameToJson m, nameToJson n]))
      -- Step E11 (Fable's ruling): the module that declares a generated name, which a pin counts it
      -- under; a generator may record a name another module declared.
      if k == .decl || k == .proof then
        if let some h := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?) then
          out.putStrLn (Json.compress (.arr #[.str "home", nameToJson n, nameToJson h]))
    for (k, n) in checkedBy env i do
      out.putStrLn (Json.compress (.arr #[.str "chk", .str k.name, nameToJson m, nameToJson n]))
    for n in bypassesCheckedBy env i do
      out.putStrLn (Json.compress (.arr #[.str "chkbypass", nameToJson m, nameToJson n]))
    for (k, n, pr) in Cleap.Meta.auditProfileExt.getModuleEntries env i do
      out.putStrLn (Json.compress (.arr #[.str "prof", .str k.name, nameToJson m, nameToJson n, .str pr]))
  -- Step P17.3: each module's recorded facts of programs without keys, classified locally, and
  -- the form of each generated key proof (step P17.1).
  -- Step P18: the reasons and records travel typed (`ToJson`), never as message text.
  for f in keysFactsOf env do
    out.putStrLn (Json.compress (.arr #[.str "keysfact", nameToJson f.module, nameToJson f.name,
      toJson f.reason, .arr (f.evidence.map .bool)]))
  for (m, n, r) in keysRecordEntries env (current := false) do
    out.putStrLn (Json.compress (.arr #[.str "keysform", nameToJson m, nameToJson n, toJson r]))
  for f in ← ownerScanOf env do
    out.putStrLn (Json.compress (ownerRecord f))
  for b in ← bypassesOf env do
    let m := (env.getModuleIdxFor? b).bind (env.header.moduleNames[·.toNat]?) |>.getD .anonymous
    out.putStrLn (Json.compress (.arr #[.str "bypass", nameToJson b, nameToJson m]))
  -- Step E13.2: competing providers of a derived lemma, from each module's own entries.
  for (n, ps, ds) in Cleap.Meta.Provider.providerConflicts env do
    out.putStrLn (Json.compress (.arr #[.str "provider", nameToJson n,
      .arr (ps.map nameToJson), .arr (ds.map nameToJson)]))
  -- Step V19.1: each keyed body's outcome, by the module that wrote its key.
  for (m, d, v) in ← recordOutcomesOf env do
    out.putStrLn (Json.compress (.arr #[.str "record", nameToJson m, nameToJson d, .str v.pinText]))

/-- What one load reported: its modules, the expected and checked pairs by module, owner-scan
findings and count-gate bypasses. -/
structure Loaded where
  modules : Array Name := #[]
  /-- Expected pairs: kind, name, recording module. -/
  exps : Array (AuditKind × Name × Name) := #[]
  /-- Checked pairs: kind, name, the module whose audit command checked it. -/
  chks : Array (AuditKind × Name × Name) := #[]
  /-- Bypasses a gate audit reported when it ran: name, the module that ran it. -/
  chkBypasses : Array (Name × Name) := #[]
  /-- Owner-scan findings, each as written (instance, module, scope, flagged). -/
  owners : Array (Name × Name × String × Bool) := #[]
  /-- The count gate's bypasses in the environment, each with the module that declares it. -/
  bypasses : Array (Name × Name) := #[]
  /-- Profiles an audit command computed (step I2): kind, name, profile, the module that ran it. -/
  profs : Array (AuditKind × Name × String × Name) := #[]
  /-- Local facts of programs without keys (step P17.3). -/
  keysFacts : Array KeysFact := #[]
  /-- The record of every lift's key proof (steps P17.1, P18.2): module, lift, record. -/
  keysForms : Array (Name × Name × KeysRecord) := #[]
  /-- The declaring module of each recorded generated definition or proof (step E11). -/
  homes : Array (Name × Name) := #[]
  /-- Competing providers (step E13.2): a provided name, its registering modules, its deriving modules. -/
  providers : Array (Name × Array Name × Array Name) := #[]
  /-- Each keyed body's outcome (step V19.1): writing module, declaration, pin text. -/
  records : Array (Name × Name × String) := #[]

/-- An audit kind as written in a record. -/
def kindOf (s : String) : Except String AuditKind :=
  match AuditKind.ofName? s with
  | some k => pure k
  | none => throw s!"unknown audit kind {s}"

/-- Reads one record of `dumpLoad`'s output; a malformed record is an error, never dropped. -/
def parseRecord (l : Loaded) (line : String) : Except String Loaded := do
  match Json.parse line with
  | .ok (.arr #[.str "module", m]) => return { l with modules := l.modules.push (← nameOfJson m) }
  | .ok (.arr #[.str "exp", .str k, m, n]) =>
    return { l with exps := l.exps.push (← kindOf k, ← nameOfJson n, ← nameOfJson m) }
  | .ok (.arr #[.str "chk", .str k, m, n]) =>
    return { l with chks := l.chks.push (← kindOf k, ← nameOfJson n, ← nameOfJson m) }
  | .ok (.arr #[.str "chkbypass", m, n]) =>
    return { l with chkBypasses := l.chkBypasses.push (← nameOfJson n, ← nameOfJson m) }
  | .ok (.arr #[.str "owner", i, _, _, m, .str sc, .bool fl]) =>
    return { l with owners := l.owners.push (← nameOfJson i, ← nameOfJson m, sc, fl) }
  | .ok (.arr #[.str "prof", .str k, m, n, .str pr]) =>
    return { l with profs := l.profs.push (← kindOf k, ← nameOfJson n, pr, ← nameOfJson m) }
  | .ok (.arr #[.str "keysfact", m, n, r, .arr ev]) =>
    let ev ← ev.mapM fun | .bool b => pure b | _ => throw "malformed evidence in a keys fact"
    let f : KeysFact := { name := ← nameOfJson n, module := ← nameOfJson m,
                          reason := ← fromJson? r, evidence := ev }
    return { l with keysFacts := l.keysFacts.push f }
  | .ok (.arr #[.str "keysform", m, n, r]) =>
    return { l with keysForms := l.keysForms.push (← nameOfJson m, ← nameOfJson n, ← fromJson? r) }
  | .ok (.arr #[.str "home", n, m]) =>
    return { l with homes := l.homes.push (← nameOfJson n, ← nameOfJson m) }
  | .ok (.arr #[.str "provider", n, .arr ps, .arr ds]) =>
    return { l with providers := l.providers.push (← nameOfJson n, ← ps.mapM nameOfJson, ← ds.mapM nameOfJson) }
  | .ok (.arr #[.str "record", m, d, .str t]) =>
    return { l with records := l.records.push (← nameOfJson m, ← nameOfJson d, t) }
  | .ok (.arr #[.str "bypass", n, m]) =>
    return { l with bypasses := l.bypasses.push (← nameOfJson n, ← nameOfJson m) }
  | _ => throw s!"malformed record from a child load: {line.take 200}"

-- A record in the old space-separated format is refused, not dropped; so is an unknown kind.
#guard (parseRecord {} "gen a b").toOption.isNone
#guard ((parseRecord {} "[\"chkbypass\",[\"J\"],[\"b\"]]").toOption.map (·.chkBypasses)) == some #[(`b, `J)]
#guard (parseRecord {} "[\"exp\",\"bogus\",[\"M\"],[\"n\"]]").toOption.isNone
#guard ((parseRecord {} "[\"chk\",\"gate\",[\"M\"],[\"q\",\"countGate\"]]").toOption.map (·.chks)) ==
  some #[(.gate, `q.countGate, `M)]

/-- **The three states** per audit kind (step E7.6, doc/TASK-E7.md M8): a pair is *expected* (a
production module recorded it), *examined* (an audit command run in a job's own module reports having
checked it), and its *verdict met* policy. For `decl`, `proof` and `type` the audit commands record a
pair only after every check on it passed, so a recorded examination is a met verdict, and the third
count is the second. For `gate`, `#count_gate_audit` records every declared gate whatever it finds;
its verdict is its output, which the job pins (`#guard_msgs`), so the third count rests on that pin
and is marked so. -/
def countsLine (expected : Array (AuditKind × Name × Name)) (checked : Array (AuditKind × Name)) : String :=
  ", ".intercalate <| AuditKind.all.map fun k =>
    let x := (checked.filter (·.1 == k)).size
    let met := if k == .gate then s!"{x} met (by the job's pinned output)" else s!"{x} met"
    s!"{k.name} {(expected.filter (·.1 == k)).size} expected / {x} examined / {met}"

#guard countsLine #[(.decl, `a, `M), (.gate, `g, `M)] #[(.decl, `a), (.gate, `g)] =
  "decl 1 expected / 1 examined / 1 met, proof 0 expected / 0 examined / 0 met, \
   gate 1 expected / 1 examined / 1 met (by the job's pinned output), type 0 expected / 0 examined / 0 met"

/-! ## Names derived twice on purpose (step E14.1, doc/TASK-E14.md S1) -/

/-- **An allowed repetition**: test modules that each derive the same names, because the test is that
they do. Never a way for production modules to share a lemma: that takes one provider
(`Cleap.Meta.Provider`). -/
structure DerivedTwice where
  /-- The deriving modules, all of them, sorted: at least two. -/
  modules : List Name
  /-- The names they derive. -/
  names : List Name
  /-- Why one provider would remove what the modules test. -/
  reason : String

/-- **The exceptions** (S1). Each names its modules and its names; nothing else is allowed. -/
def derivedTwiceExceptions : List DerivedTwice := [
  { modules := [`Cleap.Bridge.B7Names, `Cleap.Bridge.B7NamesOne]
    names := [`Cleap.Bridge.B7Base.b7q.certified, `Cleap.Bridge.B7Base.b7q.sound,
      `Cleap.Bridge.B7Base.b7q.natOnly,
      `Cleap.Bridge.B7Base.b7q.covered_at.Cleap.Bridge.B7FastA.fast,
      `Cleap.Bridge.B7Base.b7q.correct_at.Cleap.Bridge.B7FastA.fast]
    reason := "step B7 (O1, O2): the claims get the same names whichever schedules are in scope; one imported proof would leave nothing to compare" },
  { modules := [`Cleap.Bridge.E12NoProvA, `Cleap.Bridge.E12NoProvB]
    names := [`Cleap.Bridge.E12NoProvBase.thr.toRef_rec]
    reason := "step E12.1 (T1b): what happens to a derived lemma that no module provides" }]

/-- The names recorded as generated (definitions and proofs) in more than one module, each with its
modules, sorted. -/
def derivedTwice (expected : Array (AuditKind × Name × Name)) : List (Name × List Name) := Id.run do
  let mut homes : NameMap (List Name) := {}
  for (k, n, m) in expected do
    if k == .decl || k == .proof then
      let ms := (homes.find? n).getD []
      unless ms.contains m do homes := homes.insert n (m :: ms)
  return homes.toList.filterMap fun (n, ms) =>
    if ms.length > 1 then some (n, ms.mergeSort (fun a b => !b.lt a)) else none

/-- What is wrong with the names `twice` derived in several modules, given the exceptions: a name no
exception lists, a name whose modules aren't exactly the listed ones, an entry that names a module
which isn't a test (`isTest`) or gives fewer than two modules or no reason, and, when the environment
is the `whole` one, an entry nothing matches. -/
def derivedTwiceErrors (exceptions : List DerivedTwice) (isTest : Name → Bool) (whole : Bool)
    (twice : List (Name × List Name)) : List String :=
  (exceptions.flatMap fun e =>
    ((e.modules.filter (!isTest ·)).map fun m =>
      s!"E14: the exception for {e.names} names `{m}`, which is not a test module; a production module imports the provider") ++
    (if e.modules.length < 2 || e.reason.isEmpty then
      [s!"E14: the exception for {e.names} needs two modules and a reason"] else []) ++
    (if whole then (e.names.filter fun n => !twice.any (·.1 == n)).map fun n =>
      s!"E14: stale exception: `{n}` is no longer derived in two modules" else [])) ++
  (twice.flatMap fun (n, ms) =>
    match exceptions.find? (·.names.contains n) with
    | none => [s!"E14: `{n}` is derived in {ms}; a derived name has one provider, which the others import"]
    | some e => if e.modules == ms then [] else
        [s!"E14: `{n}` is derived in {ms}, but the exception lists {e.modules} only; a module that needs it imports one provider"])

-- T1 of doc/TASK-E14.md, on a small list: accepted; a third module; a production module; no
-- exception; a stale entry, reported on the whole environment only.
#guard
  let e : DerivedTwice := { modules := [`A, `B], names := [`n], reason := "r" }
  let test (m : Name) : Bool := m != `P
  let run (es : List DerivedTwice) (whole : Bool) (t : List (Name × List Name)) :=
    (derivedTwiceErrors es test whole t).length
  run [e] true [(`n, [`A, `B])] == 0 && run [e] true [(`n, [`A, `B, `C])] == 1 &&
    run [{ e with modules := [`A, `P] }] true [(`n, [`A, `P])] == 1 &&
    run [] true [(`n, [`A, `B])] == 1 && run [e] true [] == 1 && run [e] false [] == 0
#guard derivedTwice #[(.decl, `n, `B), (.proof, `n, `A), (.proof, `k, `A), (.proof, `k, `A)] ==
  [(`n, [`A, `B])]
-- The real list: a library module put on it is refused.
#guard
  let withLibrary := derivedTwiceExceptions.map fun e =>
    { e with modules := `Cleap.Bridge.AddRefRec :: e.modules }
  (derivedTwiceErrors withLibrary (exampleModules.map (·.1)).contains false []).length ==
    derivedTwiceExceptions.length
#guard derivedTwiceErrors derivedTwiceExceptions (exampleModules.map (·.1)).contains false [] == []

/-- The key proofs per form that succeeded (steps P17.1, P18.3), with how many used a frame
extension: printed, never pinned. -/
def keysFormLine (forms : Array (Name × Name × KeysRecord)) : String :=
  let ok := forms.filterMap fun (_, _, r) => r.succeeded.map (·, r)
  let labels := (ok.map (·.1)).toList.eraseDups
  ", ".intercalate <| labels.map fun f =>
    let of := ok.filter (·.1 == f)
    let ext := (of.filter (·.2.extended)).size
    s!"{f.label} {of.size} ({ext} using a frame extension)"

#guard keysFormLine #[(`M, `a, { attempts := #[{ form := .fixed }] }),
    (`M, `b, { attempts := #[{ form := .future }], extended := true, futureHyps := 1 })] =
  "fixed frame 1 (0 using a frame extension), future frames 1 (1 using a frame extension)"

/-! ## Per-module pins (integration step I2, doc/CHECKS.md "Integration rules")

No checked-in text states a fact about the whole tree. The audit's counts are pinned per declaring
module, one file per module and family under `Audit/pins/`: `generated/M.pin` (kinds `decl`,
`proof`) and `types/M.pin` (kind `type`). Each line is `kind count profile` (for types also
`types count`), sorted. The files form a grow-only set: a branch that adds generated code adds or
changes only its own modules' files, so two branches never edit the same pin unless they change the
same module's output, which is a real interaction. `lake exe coverage` computes the table from what
the audit jobs report (`auditProfileExt`) and fails unless the set of files equals the set of
contributing modules and each file is equal; `--repin` rewrites them. -/

/-- The pin files, as relative path ↦ content, sorted by path, and the inconsistencies found. A generated
definition or proof (`decl`, `proof`) is counted **once**, under the module that **declares** it
(`homes`), whichever modules recorded it and however many audit entries name it (step E11, Fable's
ruling: a generator may record a name another module declared, and until then the pin of the last
recording module counted it once per record, so a new client could change another module's pin). One
name with two different profiles is an inconsistency, reported, never resolved by picking one. A type
(`type`) keeps one entry per constant of its group, under the group's recording module (`exps`). -/
def pinTable (exps : Array (AuditKind × Name × Name)) (homes : Array (Name × Name))
    (profs : Array (AuditKind × Name × String)) : List (String × String) × List String := Id.run do
  let key (k : AuditKind) (n : Name) : String := s!"{k.name} {n}"
  let modOf : Std.HashMap String Name := exps.foldl (fun h (k, n, m) => h.insert (key k n) m) {}
  let homeOf : Std.HashMap Name Name := homes.foldl (fun h (n, m) => h.insert n m) {}
  -- (path, line key) ↦ count
  let mut counts : Std.HashMap (String × String) Nat := {}
  let mut seen : Std.HashMap String String := {}
  let mut errs : Array String := #[]
  let file (fam : String) (m : Name) : String := s!"{fam}/{m.toString (escape := false)}.pin"
  for (k, n, pr) in profs do
    let some m := modOf.get? (key k n) | continue
    match k with
    | .type =>
      let (path, line) := (file "types" m, s!"constants|{pr}")
      counts := counts.insert (path, line) (counts.getD (path, line) 0 + 1)
    | _ =>
      match seen.get? (key k n) with
      | some pr' =>
        unless pr' == pr do
          errs := errs.push s!"I2: `{n}` ({k.name}) was audited with two profiles, {pr'} and {pr}"
      | none =>
        seen := seen.insert (key k n) pr
        let (path, line) := (file "generated" (homeOf.getD n m), s!"{k.name}|{pr}")
        counts := counts.insert (path, line) (counts.getD (path, line) 0 + 1)
  for (k, _, m) in exps do
    if k == .type then
      counts := counts.insert (file "types" m, "types|") (counts.getD (file "types" m, "types|") 0 + 1)
  let mut byFile : Std.HashMap String (Array String) := {}
  for ((path, line), c) in counts.toList do
    let (k, pr) := match line.splitOn "|" with
      | [k, pr] => (k, pr)
      | _ => (line, "")
    let text := if pr.isEmpty then s!"{k} {c}" else s!"{k} {c} {pr}"
    byFile := byFile.insert path ((byFile.getD path #[]).push text)
  return ((byFile.toList.map fun (p, ls) => (p, "\n".intercalate (ls.qsort (· < ·)).toList ++ "\n")).mergeSort
    (fun a b => a.1 ≤ b.1), errs.toList)

/-- Differences between the wanted pin files and those on disk, each a message. -/
def pinDiff (want onDisk : List (String × String)) : List String :=
  let missing := want.filterMap fun (p, c) => match onDisk.lookup p with
    | none => some s!"I2: the pin Audit/pins/{p} is missing; it should read:\n{c}"
    | some c' => if c == c' then none else
        some s!"I2: the pin Audit/pins/{p} differs; this module's audited output changed. Expected:\n{c}found:\n{c'}"
  let stale := onDisk.filterMap fun (p, _) =>
    if (want.lookup p).isSome then none
    else some s!"I2: the pin Audit/pins/{p} names a module that contributes nothing of its family"
  missing ++ stale

-- The table: one file per module and family, sorted lines, counts per profile.
#guard pinTable #[(.decl, `a, `M), (.decl, `b, `M), (.proof, `p, `N), (.type, `T, `M)] #[]
    #[(.decl, `a, "none"), (.decl, `b, "none"), (.proof, `p, "propext"), (.type, `T, "none"),
      (.type, `T, "none")] ==
  ([("generated/M.pin", "decl 2 none\n"), ("generated/N.pin", "proof 1 propext\n"),
   ("types/M.pin", "constants 2 none\ntypes 1\n")], [])
-- Step E11: a proof declared in `D` and recorded by `D`, `R1` and `R2` (so audited three times) counts
-- once, in `D`'s pin, whatever the order of the records.
#guard pinTable #[(.proof, `p, `D), (.proof, `p, `R1), (.proof, `p, `R2)] #[(`p, `D)]
    #[(.proof, `p, "propext"), (.proof, `p, "propext"), (.proof, `p, "propext")] ==
  ([("generated/D.pin", "proof 1 propext\n")], [])
-- Two profiles for one name: reported.
#guard (pinTable #[(.proof, `p, `D)] #[(`p, `D)] #[(.proof, `p, "none"), (.proof, `p, "propext")]).2.length == 1
-- Self-test of the comparison: equal passes; an altered, a missing and an extra pin each fail.
#guard pinDiff [("generated/M.pin", "decl 2 none\n")] [("generated/M.pin", "decl 2 none\n")] == []
#guard (pinDiff [("generated/M.pin", "decl 2 none\n")] [("generated/M.pin", "decl 3 none\n")]).length == 1
#guard (pinDiff [("generated/M.pin", "decl 2 none\n")] []).length == 1
#guard (pinDiff [] [("generated/M.pin", "decl 2 none\n")]).length == 1

/-- The pin families, as directories under `Audit/pins/`. -/
def pinFamilies : List String := ["generated", "types", "keys", "records", "knots"]

/-- The pin files on disk, as relative path ↦ content. -/
def readPins (root : System.FilePath) : IO (List (String × String)) := do
  let mut out := #[]
  for fam in pinFamilies do
    let dir := root / fam
    unless ← dir.pathExists do continue
    for e in ← dir.readDir do
      if e.fileName.endsWith ".pin" then
        out := out.push (s!"{fam}/{e.fileName}", ← IO.FS.readFile e.path)
  return out.toList

/-- Rewrites the pin files: removes every `.pin` of the families, then writes `want`. -/
def writePins (root : System.FilePath) (want : List (String × String)) : IO Unit := do
  for (p, _) in ← readPins root do IO.FS.removeFile (root / p)
  for fam in pinFamilies do IO.FS.createDirAll (root / fam)
  for (p, c) in want do IO.FS.writeFile (root / p) c

/-- Runs one load in a child process (this executable with `--load`). -/
def loadInChild (mods : List Name) : IO Loaded := do
  let self ← IO.appPath
  let r ← IO.Process.output { cmd := self.toString, args := #["--load"] ++ (mods.map nameArg).toArray }
  if r.exitCode != 0 then
    throw <| .userError s!"loading {mods.take 3}… failed: {r.stderr.take 2000}"
  let mut l : Loaded := {}
  for line in r.stdout.splitOn "\n" do
    unless line.isEmpty do
      match parseRecord l line with
      | .ok l' => l := l'
      | .error e => throw <| .userError e
  return l

end Audit.Coverage

open Audit.Coverage Audit.Inventory Cleap.Meta Cleap.Meta.Inventory in
def main (args : List String) : IO UInt32 := do
  if args.head? == some "--load" then
    dumpLoad (args.drop 1 |>.map String.toName)
    return 0
  if args.head? == some "--owner-scan" then
    initSearchPath (← findSysroot)
    let l ← loadInChild (args.drop 1 |>.map String.toName)
    let bad := l.owners.filter (·.2.2.2)
    for (i, m, sc, fl) in l.owners do
      if fl then IO.eprintln s!"coverage: J4: `{i}`, a {sc} instance on an owned lift, is exported from `{m}`, outside its owner's modules"
      else if sc == "local" then IO.println s!"coverage: local instance `{i}` on an owned lift (not flagged)"
    IO.println s!"coverage: owner scan: {l.owners.size} instances on owned lifts, {bad.size} outside their owner"
    return if bad.isEmpty then 0 else 1
  let a ← match argsOf args with
    | .ok a => pure a
    | .error e => IO.eprintln s!"coverage: {e}"; return 2
  let jobs := if a.jobs.isEmpty then auditJobs else a.jobs
  let testConfig := !a.expect.isEmpty
  initSearchPath (← findSysroot)
  let fixtures : NameSet := fixtureModules.foldl (fun s (m, _) => s.insert m) {}
  -- In a test configuration the expected modules, and the jobs themselves, may be fixtures.
  let allowed : NameSet := if testConfig then (a.expect ++ jobs).foldl (·.insert ·) {} else {}
  let production := (inventory.filter fun (_, c, _) => c != .fixture).map (·.1)
  let mut errs : Array String := #[]
  -- 1. Every production module is built.
  unless testConfig do
    for m in production do
      let ok ← try
          let p ← findOLean m
          p.pathExists
        catch _ => pure false
      unless ok do errs := errs.push s!"H6: {m} has no .olean: it is in no build target (or `lake build` was not run)"
    unless errs.isEmpty do
      for e in errs do IO.eprintln s!"coverage: {e}"
      return 1
  -- 2. The main environment (or the test configuration's) and the expected pairs.
  let main := if testConfig then a.expect else mainEnvironment
  let l ← loadInChild main
  unless testConfig do
    for m in l.modules do
      if fixtures.contains m then
        errs := errs.push s!"H7: the fixture {m} is in the main environment (imported by a module not loaded separately)"
  let expected := l.exps
  -- 6 (gathered here, J6): the owner scan of each environment, as a union; so are the bypasses.
  let mut owners : Array (Name × Name × String × Bool) := l.owners
  let mut bypasses : Array (Name × Name) := l.bypasses
  -- 3. Separate modules contribute nothing, of any kind.
  unless testConfig do
    for (m, _) in separateModules do
      let l ← loadInChild [m]
      for o in l.owners do unless owners.contains o do owners := owners.push o
      for b in l.bypasses do unless bypasses.contains b do bypasses := bypasses.push b
      let own := l.exps.filter (·.2.2 == m)
      unless own.isEmpty do
        errs := errs.push s!"H6: {m} is loaded separately but records {own.size} names to audit (first: {own[0]!.1.name} {own[0]!.2.1})"
  -- 4. The jobs: what each reports having checked, in its own module (Q2).
  let mut checked : Array (AuditKind × Name) := #[]
  let mut profiles : Array (AuditKind × Name × String) := #[]
  let mut gateJobBypasses : NameSet := {}
  for j in jobs do
    let l ← loadInChild [j]
    for m in l.modules do
      if fixtures.contains m && !allowed.contains m then
        errs := errs.push s!"C6: the audit job {j} imports the fixture {m}"
    let own := l.exps.filter (·.2.2 == j)
    unless own.isEmpty do errs := errs.push s!"H6: the audit job {j} itself records {own.size} names to audit"
    let mine := l.chks.filter (·.2.2 == j)
    checked := checked ++ mine.map fun (k, n, _) => (k, n)
    profiles := profiles ++ (l.profs.filter (·.2.2.2 == j)).map fun (k, n, pr, _) => (k, n, pr)
    -- The bypasses the gate audit run in the job's own module reported when it ran, which its pin
    -- accepted; not the job's final environment, where a bypass declared after the audit would hide.
    gateJobBypasses := (l.chkBypasses.filter (·.2 == j)).foldl (fun s (b, _) => s.insert b) gateJobBypasses
  -- 5. The count gate's bypasses: every one in the main environment (and in each module loaded on its
  --    own) was reported by a run of the gate audit in a job's own module, whose pin lists it (E6.1).
  -- A fixture's bypass is expected to fail (`Cleap.Tests.E6GateJobLate`); fixtures are kept out of
  -- the main environment (H7), but a module loaded separately may import one (`CleapTests`).
  bypasses := bypasses.filter fun (_, m) => !fixtures.contains m || allowed.contains m
  -- With the ordinary jobs no bypass is allowed at all, pinned or not (step E7.2, doc/TASK-E7.md
  -- M2): the deliberate ones live in a fixture (`Cleap.Tests.E7GateBypass`). A run naming its jobs
  -- (`--job`) is a test configuration and keeps E6's rule: a bypass must be one a gate job reported.
  let ordinary := a.jobs.isEmpty
  for (b, m) in bypasses do
    if ordinary then
      errs := errs.push s!"E7: `{b}` (in {m}) uses the count gate without `count_gate`; the ordinary audit jobs allow no bypass"
    else unless gateJobBypasses.contains b do
      errs := errs.push s!"E6: `{b}` uses the count gate without `count_gate` and no job's `#count_gate_audit` reported it when it ran"
  if ordinary then
    for b in gateJobBypasses.toList do
      unless bypasses.any (·.1 == b) do
        errs := errs.push s!"E7: a gate job reported the bypass `{b}`; the ordinary audit jobs allow no bypass"
  -- 6. The owner scan's union.
  -- A fixture's instance is expected to fail (C4's fixture); fixtures are kept out of the main
  -- environment (H7) but a module loaded separately may import one (`CleapTests`).
  for (i, m, sc, fl) in owners do
    if fl && !fixtures.contains m then errs := errs.push s!"J4: `{i}`, a {sc} instance on an owned lift, is exported from `{m}`, outside its owner's modules"
  -- E13.2: a derived lemma has one provider, in the main environment (fixtures are kept out of it).
  for (n, ps, ds) in l.providers do
    errs := errs.push s!"E13: `{n}` has more than one provider: registered in {ps.toList}, derived in {ds.toList}; a module that needs it imports the provider"
  -- E14.1: a name derived in several modules with no provider needs a listed exception.
  let twice := (derivedTwice expected).filter fun (n, _) => !l.providers.any (·.1 == n)
  errs := errs ++ (derivedTwiceErrors derivedTwiceExceptions (exampleModules.map (·.1)).contains
    (whole := !testConfig) twice).toArray
  -- 7. Expected against checked, by pair, both ways (Q1).
  let gaps := coverageDiff (expected.toList.map fun (k, n, m) => (k.name, n, m))
    (checked.toList.map fun (k, n) => (k.name, n))
  IO.println s!"coverage: {countsLine expected checked}"
  -- 8. Per-module pins (integration step I2): only for the ordinary jobs over the main environment.
  if !testConfig && ordinary then
    -- Step P17.3: the keys family, from the main environment's local facts; the dependents
    -- recomputed, checked, and printed with the totals, never pinned.
    let es := keysClassify l.keysFacts
    for g in keysChainGaps es do errs := errs.push s!"P17: {g}"
    for f in l.keysFacts do
      if f.reason.isFault then
        errs := errs.push s!"P17: `{f.name}` has no keys because of a generator fault (S2): a bug, not a fact to pin"
    -- A fault an earlier attempt met is a bug too, recovered from or not (Codex on PR 252),
    -- unless a test injected it (step P18: the typed kind `injected`, set only when the
    -- injection option names the attempt's label, which test-checks §10 confines to fixtures).
    -- An earlier attempt's resource limit is printed, not failed.
    let earlier := l.keysForms.flatMap fun (m, n, r) => r.earlier.map (m, n, ·)
    let faults := earlier.filter (·.2.2.isFault)
    let (injected, other) := faults.partition fun (_, _, w) => w matches .fault .injected _
    let limits := earlier.filter fun (_, _, w) => w matches .limit ..
    for (m, n, w) in other do
      errs := errs.push s!"P17: `{n}` ({m}) has keys from a later attempt, but an earlier one met a generator fault (S2): {w.message}"
    IO.println s!"coverage: earlier attempts' generator faults: {injected.size} injected by tests, {other.size} other; resource limits: {limits.size}"
    -- Step P18 (Fable's ruling D4.4): the display text is there exactly for the failed lifts.
    -- (Checked in the environment by `Cleap.Bridge.P18Tests`; here the records are typed.)
    let fixture (m : Name) : Bool := stepTestModules.contains m
    IO.println (keysInventoryTable "this build" es (fixture := fixture))
    IO.println s!"coverage: key proofs by form: {keysFormLine l.keysForms}"
    let (want, pinErrs) := pinTable expected l.homes profiles
    errs := errs ++ pinErrs.toArray
    -- Step P19.5: the knot table of the future-form groups, per module (D11).
    let want := (want ++ keysPinTable l.keysFacts ++ recordsPinTable l.records ++
      knotsPinTable l.keysForms).mergeSort (fun a b => a.1 ≤ b.1)
    let root : System.FilePath := match a.pinRoot with
      | some d => d
      | none => "Audit" / "pins"
    if a.repin then
      writePins root want
      IO.println s!"coverage: rewrote {want.length} pin files under {root}"
    else
      let diff := pinDiff want (← readPins root)
      errs := errs ++ diff.toArray
      if diff.isEmpty then
        IO.println s!"coverage: {want.length} per-module pin files under {root} agree"
  for e in errs.toList ++ gaps do IO.eprintln s!"coverage: {e}"
  if errs.isEmpty && gaps.isEmpty then
    IO.println s!"coverage: {expected.size} pairs to audit in {main.length} modules (and {if testConfig then 0 else separateModules.length} \
      loaded separately, recording none), each checked by the audit jobs {jobs}; {if ordinary then "no count-gate bypass (the ordinary jobs allow none)" else s!"{bypasses.size} count-gate bypasses, each reported by a gate job"}; \
      owner scan: {owners.size} instances on owned lifts, none outside its owner"
    return 0
  IO.eprintln s!"coverage: {gaps.length} differences between expected and checked pairs, {errs.size} other violations"
  return 1
