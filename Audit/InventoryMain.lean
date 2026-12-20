import Audit.Inventory

/-!
# `lake exe inventory`: the import check of step E4.2 (doc/TASK-E4.md H2, H3, H5, H13)

Usage: `lake exe inventory [--write] [TREE]` (default: the repository). Since integration step I4a it
also checks the generated import blocks (`Audit.Inventory.generatedBlocks`); `--write` rewrites them. Reads every `.lean` file under TREE
except the excluded directories (`.lake`, `.git`, `scripts`: the other checks' fixture trees), parses
each header with Lean's own header parser (`Lean.parseImports'`, as Lake does), and runs
`Audit.Inventory.check` against the inventory compiled into this program. Exit code 0 when the tree
conforms, 1 on a violation (each printed), 2 on an unreadable tree. Since step E6.1 it also checks that
only the modules of `Audit.Inventory.auditRunModules` name the audit's record of what it checked.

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
  -- `--write`: rewrite the generated import blocks (integration step I4a) instead of checking them.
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
  -- Step I4a: the generated import blocks equal what the inventory and the import graph give.
  let mut errs := errs
  for (m, want) in Audit.Inventory.generatedBlocks mods.toList do
    let some (_, p) := files.find? (·.1 == m)
      | errs := errs ++ [s!"I4a: {m} has a generated import block but no file"]; continue
    let text ← IO.FS.readFile p
    match Audit.Inventory.replaceBlock text want with
    | none => errs := errs ++ [s!"I4a: {p} has no generated import block (markers `{Audit.Inventory.blockBegin}` … `{Audit.Inventory.blockEnd}`)"]
    | some text' =>
      if text' != text then
        if write then
          IO.FS.writeFile p text'
          IO.println s!"inventory: rewrote the generated import block of {p}"
        else
          errs := errs ++ [s!"I4a: the generated import block of {p} is out of date: run `lake exe inventory --write`"]
  -- Step I4a: the data-only list of examples is sorted, without exact duplicates (a union merge can
  -- leave it unsorted or doubled).
  match files.find? (·.1 == `Audit.InventoryExamples) with
  | none => errs := errs ++ ["I4a: Audit/InventoryExamples.lean is missing"]
  | some (_, p) =>
    let text ← IO.FS.readFile p
    match Audit.Inventory.replaceEntries text Audit.Inventory.exampleModules with
    | none => errs := errs ++ [s!"I4a: {p} has no entry markers"]
    | some text' =>
      if text' != text then
        if write then
          IO.FS.writeFile p text'
          IO.println s!"inventory: sorted the entries of {p} (rebuild the inventory before checking again)"
        else
          errs := errs ++ [s!"I4a: the entries of {p} are not sorted or have exact duplicates: run `lake exe inventory --write`"]
  for e in errs do IO.eprintln s!"inventory: {e}"
  if errs.isEmpty then
    IO.println s!"inventory: {mods.size} modules, each in one category; imports follow the table \
      (excepted edges: {Audit.Inventory.exceptedEdges.length})"
    return 0
  return 1
