import Audit.Inventory
import Cleap.Meta.Ext
import Cleap.Meta.Capability

/-!
# `lake exe coverage`: the audit's inventory (step E4.3, doc/TASK-E4.md H6–H8)

Usage: `lake exe coverage [--job MODULE]...` (default jobs: `Audit.Inventory.auditJobs`). Run after
`lake build`. It

1. checks that every module of the inventory that is not a fixture has been built (its `.olean`
   exists): a module in no build target fails here, named, so the expected set below really is
   "every production module from the build targets";
2. loads one environment from every such module except those in `separateModules`, and collects,
   per module, the generated declarations and proofs it contributes (`generatedExt`,
   `generatedProofExt`); a fixture in that environment fails;
3. loads each module of `separateModules` on its own and checks it contributes no generated name;
4. loads each audit job, checks that no fixture is in its imports (C6) and that the job itself
   contributes no generated name (so what it audits is what it loads), and takes the union of the
   names it visits;
5. compares the two sets **by name** (`coverageGaps`): a generated name no job visits fails, naming
   it and its module, even when the totals agree (C4, C5);
6. runs **the owner scan** (step E5.2, `Cleap.Meta.ownerScan`) in the main environment and in each
   module loaded separately, and reports the union (J6): an instance of a runtime class on an owned
   lift, exported from a module outside its owner's, fails, named with its module.

`lake exe coverage --owner-scan M...` runs only the owner scan, on the environment of `M...` (C10).

Exit code 0 when every generated name is visited, 1 otherwise, 2 on bad arguments.
-/

open Lean

namespace Audit.Coverage

open Cleap.Meta Audit.Inventory Cleap.Meta.Inventory

/-- The generated names a module contributes, by module index. -/
def contributed (env : Environment) (i : Nat) : Array Name :=
  Cleap.Meta.generatedExt.getModuleEntries env i ++ Cleap.Meta.generatedProofExt.getModuleEntries env i

/-- Loads an environment from modules. -/
def load (mods : Array Name) : IO Environment :=
  importModules (mods.map ({ module := · })) {} (loadExts := true)

/-- The jobs given on the command line, or the inventory's. -/
def jobsOf : List String → Except String (List Name)
  | [] => .ok []
  | "--job" :: m :: rest => return m.toName :: (← jobsOf rest)
  | a :: _ => .error s!"unknown argument {a}"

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

/-- **One load, in its own process** (`--load M...`): prints a JSON record `["module", M]` for each
module of the environment loaded from `M...`, and `["gen", M, N]` for each generated name `N`
that module `M` contributes (names as component arrays, `nameToJson`). Each environment is loaded in a child process, so memory is returned to the system
between loads (an environment's memory-mapped files are released only when its process ends). -/
def dumpLoad (mods : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← load mods.toArray
  let out ← IO.getStdout
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    out.putStrLn (Json.compress (.arr #[.str "module", nameToJson m]))
    for n in contributed env i do
      out.putStrLn (Json.compress (.arr #[.str "gen", nameToJson m, nameToJson n]))
  for f in ← ownerScanOf env do
    out.putStrLn (Json.compress (ownerRecord f))

/-- What one load reported: its modules, and the generated names by module. -/
structure Loaded where
  modules : Array Name := #[]
  gens : Array (Name × Name) := #[]
  /-- Owner-scan findings, each as written (instance, module, scope, flagged). -/
  owners : Array (Name × Name × String × Bool) := #[]

/-- Reads one record of `dumpLoad`'s output; a malformed record is an error, never dropped. -/
def parseRecord (l : Loaded) (line : String) : Except String Loaded := do
  match Json.parse line with
  | .ok (.arr #[.str "module", m]) => return { l with modules := l.modules.push (← nameOfJson m) }
  | .ok (.arr #[.str "gen", m, n]) => return { l with gens := l.gens.push (← nameOfJson n, ← nameOfJson m) }
  | .ok (.arr #[.str "owner", i, _, _, m, .str sc, .bool fl]) =>
    return { l with owners := l.owners.push (← nameOfJson i, ← nameOfJson m, sc, fl) }
  | _ => throw s!"malformed record from a child load: {line.take 200}"

-- A record in the old space-separated format is refused, not dropped.
#guard (parseRecord {} "gen a b").toOption.isNone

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

open Audit.Coverage Audit.Inventory Cleap.Meta.Inventory in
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
  let jobs ← match jobsOf args with
    | .ok [] => pure auditJobs
    | .ok js => pure js
    | .error e => IO.eprintln s!"coverage: {e}"; return 2
  initSearchPath (← findSysroot)
  let fixtures : NameSet := fixtureModules.foldl (fun s (m, _) => s.insert m) {}
  let production := (inventory.filter fun (_, c, _) => c != .fixture).map (·.1)
  let mut errs : Array String := #[]
  -- 1. Every production module is built.
  for m in production do
    let ok ← try
        let p ← findOLean m
        p.pathExists
      catch _ => pure false
    unless ok do errs := errs.push s!"H6: {m} has no .olean: it is in no build target (or `lake build` was not run)"
  unless errs.isEmpty do
    for e in errs do IO.eprintln s!"coverage: {e}"
    return 1
  -- 2. The main environment and the expected names.
  let main := mainEnvironment
  let l ← loadInChild main
  for m in l.modules do
    if fixtures.contains m then
      errs := errs.push s!"H7: the fixture {m} is in the main environment (imported by a module not loaded separately)"
  let expected := l.gens
  -- 6 (gathered here, J6): the owner scan of each environment, as a union.
  let mut owners : Array (Name × Name × String × Bool) := l.owners
  -- 3. Separate modules contribute nothing.
  for (m, _) in separateModules do
    let l ← loadInChild [m]
    for o in l.owners do unless owners.contains o do owners := owners.push o
    let own := l.gens.filter (·.2 == m)
    unless own.isEmpty do
      errs := errs.push s!"H6: {m} is loaded separately but contributes {own.size} generated names (first: {own[0]!.1})"
  -- 4. The jobs.
  let mut visited : NameSet := {}
  for j in jobs do
    let l ← loadInChild [j]
    for m in l.modules do
      if fixtures.contains m then errs := errs.push s!"C6: the audit job {j} imports the fixture {m}"
    let own := l.gens.filter (·.2 == j)
    unless own.isEmpty do errs := errs.push s!"H6: the audit job {j} itself contributes {own.size} generated names"
    visited := l.gens.foldl (fun s (n, _) => s.insert n) visited
  -- 6. The owner scan's union.
  -- A fixture's instance is expected to fail (C4's fixture); fixtures are kept out of the main
  -- environment (H7) but a module loaded separately may import one (`CleapTests`).
  for (i, m, sc, fl) in owners do
    if fl && !fixtures.contains m then errs := errs.push s!"J4: `{i}`, a {sc} instance on an owned lift, is exported from `{m}`, outside its owner's modules"
  -- 5. By name.
  let gaps := coverageGaps expected.toList visited
  for e in errs.toList ++ gaps do IO.eprintln s!"coverage: {e}"
  if errs.isEmpty && gaps.isEmpty then
    IO.println s!"coverage: {expected.size} generated names in {main.length} modules (and {separateModules.length} \
      loaded separately, contributing none), all visited by the audit jobs {jobs}; owner scan: {owners.size} instances on owned lifts, none outside its owner"
    return 0
  IO.eprintln s!"coverage: {gaps.length} generated names visited by no audit job, {errs.size} other violations"
  return 1
