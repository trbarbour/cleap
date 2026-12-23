import Lean

/-!
Which definitions *compute* by something that needs `Classical.choice` on the stock build, and which only carry a
proof that does (step I17B, part 3.5). A rebuilt proof never clears a computation, so the definitions that gained
the axiom have to be told apart, on the stock build alone.

Run as `lake env lean --run Relevance.lean DIRECTORY OUT` in a built tree. For each constant of
the scope in `DIRECTORY` (written by `Scope.lean`) that isn't a
theorem and needs `Classical.choice`, `OUT` gets its name, module, kinds, and `proof` or a path from it to the
axiom through positions that aren't proofs or types. A term is skipped only if Lean's own type inference says that
it is a proof or a type, so whatever can't be decided counts as computation.
-/

open Lean Meta

/-- The constants that `e` mentions outside proofs and types. -/
partial def relevant (e : Expr) : StateRefT (ExprSet × NameSet) MetaM Unit := do
  if (← get).1.contains e then return
  modify fun (s, n) => (s.insert e, n)
  let skip ← try (isProof e <||> isType e) catch _ => pure false
  if skip then return
  match e with
  | .const n _ => modify fun (s, m) => (s, m.insert n)
  | .app .. =>
    relevant e.getAppFn
    for a in e.getAppArgs do relevant a
  | .lam .. => lambdaTelescope e fun _ b => relevant b
  | .letE n t v b _ =>
    relevant v
    withLetDecl n t v fun x => relevant (b.instantiate1 x)
  | .mdata _ b => relevant b
  | .proj _ _ b => relevant b
  | _ => return

/-- What the value of `ci` computes with. -/
def computesWith (ci : ConstantInfo) : MetaM (Array Name) := do
  match ci with
  | .defnInfo d => return (← (relevant d.value).run ({}, {})).2.2.toArray
  | .opaqueInfo o => return (← (relevant o.value).run ({}, {})).2.2.toArray
  | _ => return #[]

unsafe def main (args : List String) : IO UInt32 := do
  let [dir, out] := args | IO.eprintln "usage: Relevance.lean DIRECTORY OUT"; return 2
  let choice := "Classical.choice"
  let rows := (← IO.FS.lines (System.FilePath.mk dir / "scope.tsv")).filterMap fun l => match l.splitOn "\t" with
    | [n, m, k, a, _] => if k.startsWith "D" && (a.splitOn " ").contains choice then some (n, m, k) else none
    | _ => none
  let modules ← IO.FS.lines (System.FilePath.mk dir / "modules.txt")
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map fun m => { module := m.toName }) {}
  let names : Std.HashMap String Name := env.constants.fold (init := {}) fun t n _ => t.insert (toString n) n
  let ctx : Core.Context := { fileName := "<relevance>", fileMap := default, maxHeartbeats := 0 }
  let run : MetaM (Nat × Nat) := do
    let mut uses : Std.HashMap Name (Array Name) := {}
    let mut computing := 0
    let h ← IO.FS.Handle.mk out .write
    -- Whether a constant computes with the axiom, once decided: `none` is no.
    for (s, m, k) in rows do
      let some n := names[s]? | throwError "in the scope but not in the tree: {s}"
      let mut parent : NameMap Name := ({} : NameMap Name).insert n n
      let mut queue := #[n]
      let mut i := 0
      let mut found := false
      while i < queue.size do
        let v := queue[i]!
        i := i + 1
        if v == ``Classical.choice then
          found := true
          break
        unless uses.contains v do uses := uses.insert v (← computesWith (← getConstInfo v))
        for u in uses[v]! do
          unless parent.contains u do
            parent := parent.insert u v
            queue := queue.push u
      let mut verdict := "proof"
      if found then
        computing := computing + 1
        let mut path := [toString ``Classical.choice]
        let mut v := ``Classical.choice
        while parent.find? v != some v do
          v := (parent.find? v).get!
          path := toString v :: path
        verdict := " → ".intercalate path
      h.putStrLn s!"{s}\t{m}\t{k}\t{verdict}"
    h.flush
    return (rows.size, computing)
  let (total, computing) ← (run.run'.toIO ctx { env }) |> (Prod.fst <$> ·)
  IO.println s!"{total} definitions need {choice}: {total - computing} only in a proof or a type, {computing} in what they compute"
  return 0
