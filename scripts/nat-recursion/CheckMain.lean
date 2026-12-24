import NatRecursion.Judge

/-!
`check TREE EXCLUDED BASELINE RECORDS OUT stock|frozen|rebuilt`: judges the compiled files under TREE.

`frozen` is for files compiled over the release: their operator must be the release's, and the approved body is put
in its place before the rest is checked. `rebuilt` is for files compiled over a changed core: nothing is replaced,
and the operator that the files have must be the approved one. With `stock` nothing is replaced either, and it must
be the release's: the control that the release as it is fails, and the measure of what the change costs the kernel.

`LEAN_RELEASE` names the directory of the release's compiled files, with which the core that the tree was compiled
over is compared. The core of the tree itself is that of the `lean` in PATH.

OUT gets `verdict.tsv`: name, module, kind, outcome, axioms here, axioms in the baseline (`-` without a row there),
whether compiler-made, whether the statement rests on a definition whose text isn't the baseline's (`changed`) or that
is neither convertible nor proved equal to it (`another`), and, for one that goes
over its budget, the way to choice. `claims.txt` names the claims among those marked `another`. The other tables are
`missing.tsv`, `core.tsv`, `definitions.tsv` and `failures.tsv`.
-/

open Lean NatRecursion

/-- For everything that reaches `a`, the next constant on a shortest way there. -/
def towards (src : Source) (roots : Array Name) (a : Name) : NameMap Name := Id.run do
  let (users, _) := graph src roots
  let mut next : NameMap Name := {}
  let mut todo := #[a]
  let mut i := 0
  while h : i < todo.size do
    let m := todo[i]
    i := i + 1
    for u in (users.getD m #[]).qsort Name.lt do
      unless next.contains u || u == a do
        next := next.insert u m
        todo := todo.push u
  return next

partial def way (next : NameMap Name) (n : Name) : List Name :=
  match next.find? n with
  | some m => n :: way next m
  | none => [n]

def main (args : List String) : IO UInt32 := do
  let [tree, excluded, baseline, records, out, arm] := args
    | IO.eprintln "usage: check TREE EXCLUDED BASELINE RECORDS OUT stock|frozen|rebuilt"; return 2
  let some arm := [("stock", Arm.stock), ("frozen", .frozen), ("rebuilt", .rebuilt)].lookup arm
    | IO.eprintln s!"check: no arm {arm}"; return 2
  let some release ← IO.getEnv "LEAN_RELEASE" | IO.eprintln "check: LEAN_RELEASE isn't set"; return 2
  let excluded ← match ← readExcluded excluded with
    | .ok e => pure e
    | .error e => IO.eprintln e; return 1
  let out : System.FilePath := out
  IO.FS.createDirAll out
  let modules ← discover tree excluded
  searchPathRef.set [release]
  let r ← importModules #[{ module := `Init }, { module := `Std }, { module := `Lean }] {} (loadExts := false)
  searchPathRef.set [tree, (← findSysroot) / "lib" / "lean"]
  let t ← load modules
  let mut rows := #[]
  let mut table : Std.HashMap String Row := {}
  let mut had : Std.HashSet String := {}
  for l in ← IO.FS.lines baseline do
    match Row.parse l with
    | .error e => IO.eprintln e; return 1
    | .ok row =>
      if table.contains row.name then IO.eprintln s!"check: {row.name} is twice in {baseline}"; return 1
      table := table.insert row.name row
      had := had.insert row.module
      unless coreRoots.any fun c => row.module == encode c || row.module.startsWith (encode c ++ " ") do
        rows := rows.push row
  let records ← readRecords records
  let recorded : Std.HashSet String := records.fold (fun s n _ => s.insert (encode n)) {}
  for row in table.valuesArray do
    unless recorded.contains row.name do IO.eprintln s!"check: {row.name} has no record"; return 1
  -- The laws are beside this program, compiled over the release.
  searchPathRef.set [(← IO.appDir) / ".." / "lib" / "lean", release]
  let l ← importModules #[{ module := `NatRecursion.Laws }] {} (loadExts := false)
  let t0 ← IO.monoMsNow
  let input : Input :=
    { arm, tree := t.env.find?, release := r.find?, isCore := fun n => isCore (moduleOf t.env n)
      written := isWritten t.env, roots := t.roots, further := furtherOfCore r
      baseline := table, baselineRows := rows, records
      laws := lawsOf, lawSource := l.find? }
  let report ← judge input
  let t1 ← IO.monoMsNow
  -- A module's own proof of a lemma that another module has too.
  let mut kenv := report.state.kenv
  let mut others := #[]
  let mut k := 0
  for (c, m) in t.copies do
    k := k + 1
    let name := .num (.str c.name "other") k
    let .thmInfo thm := c | others := others.push (c.name, m, "isn't a theorem"); continue
    match kenv.addDeclCore 0 0 (.thmDecl { thm with name }) none with
    | .ok e => kenv := e
    | .error e => others := others.push (c.name, m, (← (e.toMessageData {}).toString).replace "\n" " ")
  let otherReach := reaching (kenv.find? ·) (Array.ofFn fun (i : Fin t.copies.size) =>
    .num (.str t.copies[i].1.name "other") (i + 1))
  for h : i in [0:t.copies.size] do
    let (c, m) := t.copies[i]
    let axs := axiomsOf otherReach (.num (.str c.name "other") (i + 1))
    let budget := ((table[encode c.name]?).map (·.axioms)).getD policy
    if axs.any fun a => !budget.contains (encode a) then others := others.push (c.name, m, s!"needs {axs}")
  -- The tables.
  let next := towards (report.state.kenv.find? ·) (report.judged.map (·.name)) ``Classical.choice
  let h ← IO.FS.Handle.mk (out / "verdict.tsv") .write
  let mut counts : Std.TreeMap String Nat := {}
  for j in report.judged.qsort fun a b => Name.lt a.name b.name do
    let budget := (j.baseline.map (·.axioms)).getD policy
    let path := if j.passes || !j.row.axioms.any (!budget.contains ·) then "" else
      " > ".intercalate ((way next j.name).map toString)
    h.putStrLn <| "\t".intercalate [j.row.name, j.row.module, j.row.kind, j.outcome.text, ",".intercalate j.row.axioms,
      (j.baseline.map fun b => ",".intercalate b.axioms).getD "-", if j.auxiliary then "compiler-made" else "",
      (if j.meansOther then "rests on another definition" else if j.readOver then "rests on a changed definition" else "") ++
      (if j.restsOnReplaced then ", the operator" else ""), path]
    let key := j.outcome.text ++ (if j.auxiliary then ", compiler-made" else "") ++ (if j.passes then "" else "  FAILS")
    counts := counts.insert key (counts.getD key 0 + 1)
  h.flush
  IO.FS.writeFile (out / "missing.tsv") <| String.join <| report.missing.toList.map fun (n, a) =>
    s!"{n}\t{if a then "compiler-made" else ""}\n"
  let definitions := report.definitions.qsort fun a b => Name.lt a.name b.name
  IO.FS.writeFile (out / "definitions.tsv") <| String.join <| definitions.toList.map fun d =>
    "\t".intercalate [encode d.name, encode (moduleOf t.env d.name), ((t.env.find? d.name).map kindOf).getD "-",
      d.verdict.text, encode d.cause, toString d.statements, toString d.claims] ++ "\n"
  -- Both versions of each, whole: the baseline's under the name that the comparison gives it.
  let w ← IO.FS.Handle.mk (out / "definitions.records") .write
  let both : WriterM Unit := do
    for d in definitions do
      if let some old := records[d.name]? then writeRecord (oldName d.name) old
      if let some new := t.env.find? d.name then writeRecord d.name (recordOf new)
  discard <| both.run { out := w }
  w.flush
  IO.FS.writeFile (out / "core.tsv") <| String.join <| report.core.toList.map fun (n, w) => s!"{n}\t{w}\n"
  IO.FS.writeFile (out / "failures.tsv") <| String.join <|
    (report.state.refused.toList.map fun (n, e) => s!"refused\t{n}\t{e.replace "\n" " "}\n") ++
    (report.state.blocked.toList.map fun (n, w) => s!"blocked\t{n}\t{w}\n") ++
    (report.newModules.toList.map fun m => s!"not in the baseline\t{m}\n") ++
    (others.toList.map fun (n, m, w) => s!"another proof\t{n}\t{m}: {w}\n")
  let claims := (report.judged.filter fun j =>
    j.meansOther && (t.env.find? j.name).any (isClaim t.env.find? j.row.written)).qsort fun a b => Name.lt a.name b.name
  IO.FS.writeFile (out / "claims.txt") <| String.join <| claims.toList.map (·.row.name ++ "\n")
  let choice := encode ``Classical.choice
  let with_ (f : Judged → Bool) := (report.judged.filter f).size
  let new := with_ fun j => j.row.axioms.contains choice
  let old := with_ fun j => j.baseline.any (·.axioms.contains choice)
  IO.println s!"{modules.size} modules, {report.judged.size} roots, {report.state.done.size} units, {t1 - t0} ms"
  for (what, n) in counts.toList do IO.println s!"  {n} {what}"
  IO.println s!"core: {report.core.size} constants that aren't the release's"
  IO.println s!"kernel: {report.state.refused.size} refused, {report.state.blocked.size} blocked; {t.copies.size} \
    further proofs of a lemma, {others.size} of them at fault"
  IO.println s!"missing: {report.missing.size}, {(report.missing.filter (!·.2)).size} of them not compiler-made"
  IO.println s!"modules that the baseline doesn't have: {report.newModules.size}"
  IO.println s!"needing choice: {new} here, {old} of the roots in the baseline"
  IO.println s!"statements: {with_ (·.readOver)} rest on one of {report.definitions.size} definitions that aren't the \
    baseline's, {with_ (·.restsOnReplaced)} on {replaced}"
  let verdicts (f : Verdict → Bool) := (report.definitions.filter (f ·.verdict)).size
  IO.println s!"of these definitions {verdicts (· == .convertible)} are convertible to the baseline's, \
    {verdicts (· matches .equal _)} are proved equal; {with_ (·.meansOther)} statements rest on another one, \
    {claims.size} of them claims"
  let ok := report.passes && others.isEmpty
  IO.println (if ok then "accepted" else "refused")
  return if ok then 0 else 1
