import NatRecursion.Inventory

/-! `inventory TREE EXCLUDED OUT`: a line for every safe constant that the modules under TREE declare, and one for
every constant of core that they reach. TREE is a directory of compiled files. -/

open Lean NatRecursion

def main (args : List String) : IO UInt32 := do
  let [tree, excluded, out] := args | IO.eprintln "usage: inventory TREE EXCLUDED OUT"; return 2
  let go : ExceptT String IO Unit := do
    let left ← readExcluded excluded
    let modules ← (discover tree left : IO _)
    searchPathRef.set [tree, (← findSysroot) / "lib" / "lean"]
    let t ← (load modules : IO Tree)
    let names := t.roots.map (·.1)
    let reach := reaching t.env.find? names
    let h ← (IO.FS.Handle.mk out .write : IO _)
    let mine : NameSet := names.foldl (·.insert ·) {}
    let (_, found) := graph t.env.find? names
    for c in found.qsort (fun a b => Name.lt a.name b.name) do
      if safe c && (mine.contains c.name || isCore (moduleOf t.env c.name)) then
        (h.putStrLn (rowOf c (moduleOf t.env c.name) (axiomsOf reach c.name)
          (isWritten t.env c.name)).text : IO _)
    (h.flush : IO _)
    IO.println s!"{modules.size} modules read, {names.size} constants, {t.copies.size} further proofs"
  match ← go.run with
  | .ok _ => return 0
  | .error e => IO.eprintln e; return 1
