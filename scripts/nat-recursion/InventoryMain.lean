import NatRecursion.Records

/-! `inventory TREE EXCLUDED OUT RECORDS`: a line for every safe constant that the modules under TREE declare, and one
for every constant of core that they reach. TREE is a directory of compiled files. RECORDS gets the same constants as
they are, but for proofs. -/

open Lean NatRecursion

def main (args : List String) : IO UInt32 := do
  let [tree, excluded, out, records] := args | IO.eprintln "usage: inventory TREE EXCLUDED OUT RECORDS"; return 2
  let go : ExceptT String IO Unit := do
    let left ← readExcluded excluded
    let modules ← (discover tree left : IO _)
    searchPathRef.set [tree, (← findSysroot) / "lib" / "lean"]
    let t ← (load modules : IO Tree)
    let names := t.roots.map (·.1)
    let reach := reaching t.env.find? names
    let h ← (IO.FS.Handle.mk out .write : IO _)
    let mut w : Writer := { out := ← (IO.FS.Handle.mk records .write : IO _) }
    let mine : NameSet := names.foldl (·.insert ·) {}
    let (_, found) := graph t.env.find? names
    for c in found.qsort (fun a b => Name.lt a.name b.name) do
      if safe c && (mine.contains c.name || isCore (moduleOf t.env c.name)) then
        let record := recordOf c
        (h.putStrLn (rowOf c record.hash (moduleOf t.env c.name) (axiomsOf reach c.name)
          (isWritten t.env c.name)).text : IO _)
        w := (← (((writeRecord c.name record).run w) : IO _)).2
    (h.flush : IO _)
    (w.out.flush : IO _)
    IO.println s!"{modules.size} modules read, {names.size} constants, {t.copies.size} further proofs"
  match ← go.run with
  | .ok _ => return 0
  | .error e => IO.eprintln e; return 1
