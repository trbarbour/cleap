import Lean
import Audit.Inventory

/-!
# `lake exe inventory`: the import check of step E4.2 (doc/TASK-E4.md H2, H3, H5, H13)

Usage: `lake exe inventory [--write] [TREE]` (default: the repository). Since integration step I4a it
also checks the generated files (`Audit.Inventory.generatedFiles`); `--write` rewrites them, refusing when the program was built from another version of `Audit/InventoryExamples.lean`. Reads every `.lean` file under TREE
except the excluded directories (`.lake`, `.git`, `scripts`: the other checks' fixture trees), parses
each header with Lean's own header parser (`Lean.parseImports'`, as Lake does), and runs
`Audit.Inventory.check` against the inventory compiled into this program. Exit code 0 when the tree
conforms, 1 on a violation (each printed), 2 on an unreadable tree. Since step E6.1 it also checks that
only the modules of `Audit.Inventory.auditRunModules` name the audit's record of what it checked, and
since step I9 that every module's stated category (`library_module c`, or a marker) matches the list
(`Audit.Inventory.factViolations`).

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
      out := out.push (pre.str (e.fileName.dropRight 5), e.path)
  return out

end Audit.InventoryMain

open Audit.InventoryMain in
def main (args : List String) : IO UInt32 := do
  -- `--write`: rewrite the generated files (integration step I4a) instead of checking them.
  let write := args.contains "--write"
  let args := args.filter (· != "--write")
  let tree : System.FilePath := args.headD "."
  unless (← tree.isDir) do
    IO.eprintln s!"inventory: {tree} is not a directory"
    return 2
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
  let errs := Audit.Inventory.check Audit.Inventory.inventory Audit.Inventory.exceptedEdges mods.toList
    Audit.Inventory.separateModules
  -- Step E6.1: only the audit commands write what the audit checked.
  let errs := errs ++ Audit.Inventory.auditRunViolations texts.toList
  -- Step I9 (L3, T3): every module's stated category, read from its text, against the list.
  let read := texts.toList.map fun (m, t) => (m, Audit.Inventory.textFacts m t)
  let errs := errs ++ read.flatMap (·.2.2) ++
    Audit.Inventory.factViolations Audit.Inventory.inventory
      (read.filterMap fun (m, cs, _) => if cs.isEmpty then none else some (m, cs))
  -- Step I4a: the generated files (`Audit.Inventory.generatedFiles`) are exactly what the inventory
  -- and the import graph give. All are computed from one normalised list of examples, and only from a
  -- program built from this tree's list (review of PR 246): a stale program writes nothing.
  let mut errs := errs
  let examples := Audit.Inventory.normaliseEntries Audit.Inventory.exampleModules
  let fresh ← match files.find? (·.1 == `Audit.InventoryExamples) with
    | none => pure (some "I4a: Audit/InventoryExamples.lean is missing")
    | some (_, p) => do
      match Audit.Inventory.entriesMatch (← IO.FS.readFile p) Audit.Inventory.exampleModules with
      | none => pure (some s!"I4a: {p} must hold each marker exactly once, in order (`{Audit.Inventory.entriesBegin}` … `{Audit.Inventory.entriesEnd}`): restore them by hand")
      | some false => pure (some s!"I4a: the entries of {p} differ from the list compiled into this program, so it was built from another version of the file (or an entry line is malformed): rebuild with `lake build Audit.InventoryMain` and run again; nothing was written")
      | some true => pure none
  -- C4 of doc/TASK-I5.md: a module with two reasons is refused, naming both; an exact duplicate
  -- is removed by `--write` and reported.
  let (exact, conflicting) := Audit.Inventory.repeatedEntries Audit.Inventory.exampleModules
  for (m, rs) in conflicting do
    errs := errs ++ [s!"I4a: {m} is listed among the examples with different reasons {rs}: keep one by hand"]
  for m in exact do
    if write then IO.println s!"inventory: removed an exact duplicate entry of {m} (a union merge)"
  if let some e := fresh then
    errs := errs ++ [e]
  else if !conflicting.isEmpty then
    errs := errs ++ ["I4a: nothing was written while an example is listed with different reasons"]
  else
    for (m, want) in Audit.Inventory.generatedFiles examples mods.toList do
      let some (_, p) := files.find? (·.1 == m)
        | errs := errs ++ [s!"I4a: the generated module {m} has no file"]; continue
      if (← IO.FS.readFile p) != want then
        if write then
          IO.FS.writeFile p want
          IO.println s!"inventory: rewrote {p}"
        else
          errs := errs ++ [s!"I4a: {p} is not what the inventory gives (a merge, or a hand edit): run `lake exe inventory --write`"]
  for e in errs do IO.eprintln s!"inventory: {e}"
  if errs.isEmpty then
    IO.println s!"inventory: {mods.size} modules, each in one category; imports follow the table \
      (excepted edges: {Audit.Inventory.exceptedEdges.length})"
    return 0
  return 1
