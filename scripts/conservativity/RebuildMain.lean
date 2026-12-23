import Conservativity.Rebuild

/-! `rebuild DIRECTORY CERTIFICATE FAILURES`: rebuilds every constant of the scope that `Scope.lean` wrote into
`DIRECTORY`, from the modules it names. Exits 1 if any was refused; the certificate then holds
the others, and `FAILURES` names each one that is missing, with the reason. -/

open Lean Conservativity.Rebuild

/-- A name as `Scope.lean` printed it. Looked up among the environment's names, not parsed. -/
def table (env : Environment) : Std.HashMap String Name :=
  env.constants.fold (init := {}) fun t n _ => t.insert (toString n) n

def main (args : List String) : IO UInt32 := do
  let [dir, cert, failures] := args
    | IO.eprintln "usage: rebuild DIRECTORY CERTIFICATE FAILURES"; return 2
  initSearchPath (← findSysroot)
  let rows := (← IO.FS.lines (System.FilePath.mk dir / "scope.tsv")).map fun l => l.splitOn "\t"
  let modules ← IO.FS.lines (System.FilePath.mk dir / "modules.txt")
  let imports := (modules.map fun m => ({ module := m.toName } : Import)).push { module := `Conservativity.Interface }
  let env ← importModules imports {} (loadExts := false)
  let names := table env
  let mut roots := #[]
  for r in rows do
    let some n := names[r[0]!]? | IO.eprintln s!"in the scope but not in the tree: {r[0]!}"; return 1
    roots := roots.push n
  let t0 ← IO.monoMsNow
  let s ← match ← rebuild env roots with
    | .ok s => pure s
    | .error e => IO.eprintln s!"the interface doesn't fit: {e}"; return 1
  let t1 ← IO.monoMsNow
  save s cert
  IO.FS.writeFile failures <| String.join <|
    (s.refused.toList.map fun (n, e) => s!"refused\t{n}\t{e.replace "\n" " "}\n") ++
    (s.blocked.toList.map fun (n, w) => s!"blocked\t{n}\t{w}\n")
  IO.println s!"{roots.size} roots; {s.order.size} constants checked in {(t1 - t0) / 1000} s; \
    {s.refused.size} refused, {s.blocked.size} blocked"
  return if s.refused.isEmpty && s.blocked.isEmpty then 0 else 1
