import Conservativity.Verify

/-! `verify STOCK BUDGETS CERTIFICATE OUT`: judges a certificate. `STOCK` is the directory that `Scope.lean` wrote for the tree
the certificate was made from, and `BUDGETS` that for the same sources on Lean 4.36.0. `OUT` gets one line per root:
name, module, kinds, stock axioms, rebuilt axioms, budget, where the budget comes from, and `original` or
`interpreted` for its statement. A budget comes from `4.36.0` if the name has the same statement there. If it has
none there (`new`), or another one (`changed`: Lean numbers its auxiliary lemmas, and a number moves), the budget is
the policy. Exits 1 on any violation. -/

open Lean Conservativity.Verify

/-- The policy of L13 for a name that has no 4.36.0 budget. -/
def policy : List Name := [``propext, ``Quot.sound]

structure Row where
  module : String
  kinds : String
  axioms : List Name
  /-- The hash of its statement. -/
  statement : String

/-- The rows of a scope file by name. -/
def readScope (dir : System.FilePath) : IO (Array (String × Row)) := do
  (← IO.FS.lines (dir / "scope.tsv")).mapM fun l => match l.splitOn "\t" with
    | [n, m, k, a, s] => pure (n, { module := m, kinds := k, statement := s, axioms := (a.splitOn " ").filter (· != "") |>.map String.toName })
    | _ => throw <| .userError s!"not a line of a scope file: {l}"

unsafe def main (args : List String) : IO UInt32 := do
  let [stock, budgets, cert, out] := args
    | IO.eprintln "usage: verify STOCK BUDGETS CERTIFICATE OUT"; return 2
  initSearchPath (← findSysroot)
  let rows ← readScope stock
  let old : Std.HashMap String Row := (← readScope budgets).foldl (fun m (n, r) => m.insert n r) {}
  let modules ← IO.FS.lines (System.FilePath.mk stock / "modules.txt")
  let env ← importModules ((modules.map fun m => ({ module := m.toName } : Import)).push
    { module := `Conservativity.Interface }) {} (loadExts := false)
  let names : Std.HashMap String Name := env.constants.fold (init := {}) fun t n _ => t.insert (toString n) n
  let mut roots := #[]
  for (n, r) in rows do
    let some name := names[n]? | IO.eprintln s!"in the scope but not in the tree: {n}"; return 1
    let computation := r.kinds.contains 'c'
    let budget := match old[n]? with
      | some o => if o.statement == r.statement then o.axioms else if computation then [] else policy
      | none => if computation then [] else policy
    roots := roots.push { name, budget, computation, stock := r.axioms : Root }
  let (data, _) ← readModuleData cert
  let report ← judge env.find? data.constants roots
  let h ← IO.FS.Handle.mk out .write
  let show' (l : List Name) := " ".intercalate (l.map toString)
  for ((n, r), root) in rows.zip roots do
    h.putStrLn <| "\t".intercalate [n, r.module, r.kinds, show' r.axioms,
      match report.axioms[root.name]? with | some a => show' a | none => "-", show' root.budget,
      match old[n]? with | some o => if o.statement == r.statement then "4.36.0" else "changed" | none => "new",
      if report.interpreted.contains root.name then "interpreted" else "original"]
  h.flush
  -- Names that the baseline has and this tree hasn't. Lean numbers its auxiliary lemmas, so there are some; those
  -- that an audit would look at are named, for a reader to judge.
  let here := rows.foldl (fun (s : Std.HashSet String) (n, _) => s.insert n) {}
  let gone := old.toList.filter fun (n, _) => !here.contains n
  let named := gone.filter fun (_, r) => r.kinds.any fun c => "tcpy".toList.contains c
  IO.println s!"{gone.length} names of the baseline are gone, of them audited: {named.map (·.1)}"
  for v in report.violations.toList.take 200 do IO.println v.render
  let counts := report.violations.foldl (fun (m : Std.HashMap String Nat) v => m.insert v.kind (m.getD v.kind 0 + 1)) {}
  IO.println s!"{roots.size} roots, {data.constants.size} constants, {report.interpreted.size} statements interpreted; \
    violations: {counts.toList}"
  return if report.violations.isEmpty then 0 else 1
