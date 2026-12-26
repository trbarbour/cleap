import Lake
open Lake DSL System

/-!
The lists that the build writes (step I43): `Audit.InventoryExamples`, `Cleap.Bridge.AuditAllImports` and
`Cleap.Bridge.E5Fixtures`. None is in git. This is a package of its own because the project's configuration is in TOML,
which can name a target but not define one.
-/

package lists

/-- Runs `inventory --lists` on every build. Lake awaits this target before it reads the import lines of the library
`AuditLists`, which `needs` it, so what is compiled is always what the entry files give, also after a hand edit of a list.
The program takes a fraction of a second and writes only what differs. -/
target write : FilePath := do
  let some inventory := (← getWorkspace).findLeanExe? `inventory
    | error "lists: the program `inventory` is missing"
  -- The project's directory. It isn't the workspace's root when a study's package under scripts/ builds the project.
  let root := inventory.pkg.dir
  let out := root / ".lake" / "build" / "lists"
  (← inventory.exe.fetch).mapM fun exe => do
    proc (quiet := true) { cmd := exe.toString, args := #["--lists", out.toString, root.toString] }
    -- What depends on a list is told of a change by the list's own text, and not by a new version of the program.
    setTrace .nil
    return out
