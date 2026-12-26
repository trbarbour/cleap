import Lean
import Audit.Inventory

/-!
# `lake exe inventory`: the import check of step E4.2 (doc/TASK-E4.md H2, H3, H5, H13)

Usage: `lake exe inventory [TREE]` (default: the repository), the same with `--write` before TREE (see `main`), or
`inventory --lists OUT [TREE]`, which the build runs: it
writes the generated modules (`Audit.Inventory.generatedFiles`, step I43) under the directory OUT, each only if its text
differs, and does nothing else. The examples are read from their entry files (`Audit/examples/`, step I10.3). Reads every `.lean` file under TREE
except the excluded directories (`.lake`, `.git`, `scripts`: the other checks' fixture trees), parses
each header with Lean's own header parser (`Lean.parseImports'`, as Lake does), and runs
`Audit.Inventory.check` against the inventory (the hand lists compiled into this program and the entry files). Exit code 0 when the tree
conforms, 1 on a violation (each printed), 2 on an unreadable tree. Since step E6.1 it also checks that
only the modules of `Audit.Inventory.auditRunModules` name the audit's record of what it checked, and
since step I9 that every module's stated category (`library_module c`, or a marker) matches the list
(`Audit.Inventory.factViolations`). Since step I19 it checks that no import line takes a module out of the audit
(`Audit.Inventory.lostSubjects`), and since step I33 that every fixture is compiled by some build, or has a reason not
to be (`Audit.Inventory.forgottenFixtures`).

It depends only on the two inventory modules, so it builds and runs without the rest of the project
(Fable's ruling on E4, 4). A new top-level directory is scanned too: its modules are unclassified
until listed.
-/

open Lean

namespace Audit.InventoryMain

/-- Directories never scanned, by name, at any depth. -/
def excludedDirs : List String := [".lake", ".git", "scripts"]

/-- The `.lean` files under `dir`, with their module names relative to the tree, to a depth of
`depth` directories (a deeper tree is an error: no module of this project is nested that deep). -/
def scan : Nat → System.FilePath → Name → IO (Array (Name × System.FilePath))
  | 0, dir, _ => throw <| .userError s!"directories nested too deep under {dir}"
  | depth + 1, dir, pre => do
  let mut out := #[]
  for e in (← dir.readDir) do
    if (← e.path.isDir) then
      unless excludedDirs.contains e.fileName do
        out := out ++ (← scan depth e.path (pre.str e.fileName))
    else if e.fileName.endsWith ".lean" && e.fileName != "lakefile.lean" then
      out := out.push (pre.str ((e.fileName.dropEnd 5).copy), e.path)
  return out

/-- The examples' entries, from their files (step I10.3), and what is wrong with any file. -/
def readEntries (tree : System.FilePath) : IO (List Cleap.Meta.Inventory.Entry × List String) := do
  let dir := tree / Audit.Inventory.entriesDir
  unless ← dir.isDir do return ([], [])
  let mut out := #[]
  let mut errs := #[]
  for e in ← dir.readDir do
    match Audit.Inventory.parseEntryFile e.fileName (← IO.FS.readFile e.path) with
    | .ok x => out := out.push x
    | .error m => errs := errs.push m
  return (Audit.Inventory.sortEntries out.toList, (errs.qsort (· < ·)).toList)

/-- The modules of the registration fixtures' directory. -/
def readFixtures (tree : System.FilePath) : IO (List Name) := do
  let pre := Audit.Inventory.e5FixturesAggregator
  let dir := pre.components.foldl (fun d c => d / c.toString) tree
  unless ← dir.isDir do return []
  return ((← dir.readDir).filterMap fun e =>
    if e.fileName.endsWith ".lean" then some (pre.str (e.fileName.dropEnd 5).copy) else none).toList

/-- `--lists`: writes the generated modules under `out`, each only if its text differs. -/
def writeLists (out : System.FilePath) (files : List (Name × List Name × String)) : IO Unit := do
  for (m, _, want) in files do
    let path := (m.components.foldl (fun d c => d / c.toString) out).addExtension "lean"
    if ← path.pathExists then
      if (← IO.FS.readFile path) == want then continue
    path.parent.forM IO.FS.createDirAll
    IO.FS.writeFile path want

end Audit.InventoryMain

open Audit.InventoryMain in
def main (args : List String) : IO UInt32 := do
  -- K6 of doc/TASK-I10.md: `scripts/integrate.py` asks which files in git this program writes, and has it write them and
  -- check the tree, also when it refreshes a change without a conflict in them. Since step I43 there are none, so that
  -- `--write` is the check alone. A study's script that visits commits from before the step uses the same two options.
  if args == ["--list-generated"] then return 0
  let (lists, args) : Option System.FilePath × List String := match args with
    | "--lists" :: out :: rest => (some out, rest)
    | "--write" :: rest => (none, rest)
    | _ => (none, args)
  if args.length > 1 || args.any (·.startsWith "--") then
    IO.eprintln "usage: inventory [--write] [TREE] | inventory --lists OUT [TREE]"
    return 2
  let tree : System.FilePath := args.headD "."
  unless (← tree.isDir) do
    IO.eprintln s!"inventory: {tree} is not a directory"
    return 2
  let (examples, entryErrs) ← readEntries tree
  -- An unreadable list of examples is never taken as a shorter one.
  if examples.isEmpty || !entryErrs.isEmpty then
    for e in entryErrs do IO.eprintln s!"inventory: {e}"
    if examples.isEmpty then IO.eprintln s!"inventory: I10: no entry read from {tree / Audit.Inventory.entriesDir}"
    return 1
  let generated := Audit.Inventory.generatedFiles examples (← readFixtures tree)
  if let some out := lists then
    writeLists out generated
    return 0
  let files ← scan 32 tree .anonymous
  let mut mods : Array (Name × List Name) := #[]
  let mut texts : Array (Name × String) := #[]
  for (m, p) in files do
    try
      let text ← IO.FS.readFile p
      let h ← parseImports' text p.toString
      mods := mods.push (m, (h.imports.map (·.module)).toList)
      texts := texts.push (m, text)
    catch e =>
      IO.eprintln s!"inventory: cannot read the header of {p}: {e}"
      return (2 : UInt32)
  -- Step I43: the generated modules are part of the project and not of the tree. A file of the same name in the tree
  -- would be shadowed by the build's.
  let mut errs := []
  for (m, imports, _) in generated do
    if let some (_, p) := files.find? (·.1 == m) then
      errs := errs ++ [s!"I43: {p} is written by the build, under .lake/build/lists: remove it from the tree"]
    else mods := mods.push (m, imports)
  let inventory := Audit.Inventory.inventoryOf examples
  errs := errs ++ Audit.Inventory.check inventory Audit.Inventory.exceptedEdges mods.toList
    Audit.Inventory.separateModules
  -- Step E6.1: only the audit commands write what the audit checked.
  errs := errs ++ Audit.Inventory.auditRunViolations texts.toList
  -- Step I9 (L3, T3): every module's stated category, read from its text, against the list.
  let read := texts.toList.map fun (m, t) => (m, Audit.Inventory.textFacts m t)
  errs := errs ++ read.flatMap (·.2.2) ++
    Audit.Inventory.factViolations inventory
      (read.filterMap fun (m, cs, _) => if cs.isEmpty then none else some (m, cs))
  -- Step I19 (K1): every module that must be audited is reached by the audit job's imports.
  errs := errs ++ Audit.Inventory.lostSubjectsOf examples mods.toList
  -- Step I33: every fixture is compiled by a build, or has a reason not to be.
  errs := errs ++ Audit.Inventory.forgottenFixtures mods.toList Audit.Inventory.fixtureHead
    Audit.Inventory.fixtureModules Audit.Inventory.uncompiledFixtures
  for e in errs do IO.eprintln s!"inventory: {e}"
  if errs.isEmpty then
    IO.println s!"inventory: {mods.size} modules, each in one category; imports follow the table \
      (excepted edges: {Audit.Inventory.exceptedEdges.length})"
    return 0
  return 1
