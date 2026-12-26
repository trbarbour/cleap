import Audit.InventoryAll
import Audit.Load
import Cleap.Meta.Ext

/-!
Writes the scope of the audits of the tree it is run in (step I17B, part 3) into a directory:

* `scope.tsv`: one line per constant of the modules that the audit program loads, with the kinds under which the audits
  see it, the axioms it uses, and a hash of its statement;
* `graph.tsv`: the ways to `Classical.choice`, one line for each constant that a constant of the project reaches
  and that needs it, with the constants needing it that it mentions;
* `modules.txt`: the modules it imported, in order. Two modules may each hold an equation lemma of the same name
  and statement, with different proofs, and the import that comes first decides which one an environment has. The
  programs that read the scope import this list, so that all of them speak of the same proofs.

With module names as further arguments the scope is those modules alone (the small example of `run.sh`).

Run inside a built tree, by `lake env lean --run`, so the same file reads the 4.36.0 tree (for the
budgets) and the 4.37.1 candidate (for the stock report). Columns of `scope.tsv`, separated by tabs: name, module,
kinds, axioms, hash. Kinds: `T` a theorem, `D` any other constant; `t` in the scope of rule R9; `c` a generated
computation, `p` a generated proof, `y` a generated type; `x` a module the audits leave out.
-/

open Lean

/-- `Audit.defaultProfileRoots`, `Audit.defaultExcluded` and `Audit.isAudited`, copied: `Audit.Main` can't be
imported here, since it declares a `main` too. `run.sh` checks that the copies are still in it. -/
def profileRoots : List Name := [`KicsLean, `Bench, `Cleap, `CleapTests]
def excludedRoots : List Name := [`Cleap.Tests.AuditSelfTest, `Cleap.Meta]
def isAudited (roots : List Name) (mod : Name) : Bool := roots.any (·.isPrefixOf mod)

/-- What the audit program loads by default. Some of its subjects are in no list and come with an import: the
modules of the fixtures that the main environment imports, and `Bench`. So the scope is every module that is loaded
and isn't Lean's. -/
def auditImports : List Name := ([`KicsLean, `Bench, `Cleap.Prelude, `Cleap, `CleapTests] ++
  Audit.Inventory.mainEnvironment).eraseDups
def coreRoots : List Name := [`Init, `Std, `Lean, `Lake]

/-- The constants each constant mentions, in its type, body, constructors and rules. -/
def mentions (ci : ConstantInfo) : Array Name := Id.run do
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  match ci with
  | .thmInfo t => out := out ++ t.value.getUsedConstants
  | .ctorInfo c => out := out.push c.induct
  | .recInfo r => out := out ++ r.all.toArray ++ r.rules.toArray.flatMap (·.rhs.getUsedConstants)
  | .inductInfo i => out := out ++ i.ctors.toArray ++ i.all.toArray
  | _ => pure ()
  return out

/-- Everything from which `target` is reachable. -/
def dependents (rev : Std.HashMap Name (Array Name)) (target : Name) : NameSet := Id.run do
  let mut seen : NameSet := ({} : NameSet).insert target
  let mut todo := #[target]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    for m in rev.getD n #[] do
      unless seen.contains m do
        seen := seen.insert m
        todo := todo.push m
  return seen

/-! ## A hash of a statement

Lean's own hashes differ between versions, so the two trees need one of ours. It is by structure, without the names
and kinds of binders and without metadata, as definitional equality ignores them. -/

def mix (a b : UInt64) : UInt64 := let x := (a ^^^ b) * 1099511628211; x ^^^ (x >>> 29)

def hashText (s : String) : UInt64 := s.toUTF8.foldl (fun h b => mix h b.toUInt64) 14695981039346656037

def hashLevel : Level → UInt64
  | .zero => 11
  | .succ l => mix 12 (hashLevel l)
  | .max a b => mix 13 (mix (hashLevel a) (hashLevel b * 31))
  | .imax a b => mix 14 (mix (hashLevel a) (hashLevel b * 31))
  | .param n => mix 15 (hashText (toString n))
  | .mvar _ => 16

/-- The hash of a closed term, with what was hashed before. -/
partial def hashTerm (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mix 21 i.toUInt64)
    | .sort l => pure (mix 22 (hashLevel l))
    | .const n us => pure (us.foldl (fun h l => mix h (hashLevel l)) (mix 23 (hashText (toString n))))
    | .app f a => return mix 24 (mix (← hashTerm f) ((← hashTerm a) * 31))
    | .lam _ t b _ => return mix 25 (mix (← hashTerm t) ((← hashTerm b) * 31))
    | .forallE _ t b _ => return mix 26 (mix (← hashTerm t) ((← hashTerm b) * 31))
    | .letE _ t v b _ => return mix (mix 27 (← hashTerm t)) (mix (← hashTerm v) ((← hashTerm b) * 31))
    | .lit (.natVal n) => pure (mix 28 (hashText (toString n)))
    | .lit (.strVal s) => pure (mix 29 (hashText s))
    | .mdata _ b => hashTerm b
    | .proj n i b => return mix (mix 30 (hashText (toString n))) (mix i.toUInt64 ((← hashTerm b) * 31))
    | .fvar _ | .mvar _ => pure 31
  modify (·.insert e h)
  return h

def main (args : List String) : IO UInt32 := do
  let dir :: chosen := args | IO.eprintln "usage: Scope.lean DIRECTORY [MODULE ...]"; return 2
  let out : System.FilePath := dir
  IO.FS.createDirAll out
  let modules := if chosen.isEmpty then auditImports else chosen.map String.toName
  let env ← match ← Audit.load modules.toArray with
    | .ok env => pure env
    | .error e => IO.eprintln e; return 1
  IO.FS.writeFile (out / "modules.txt") <| String.join (modules.map fun m => s!"{m}\n")
  let project : NameSet := env.header.moduleNames.foldl (init := {}) fun s m =>
    if coreRoots.contains m.getRoot || !(chosen.isEmpty || modules.contains m) then s else s.insert m
  let excluded (m : Name) : Bool := isAudited excludedRoots m
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut axs : Array Name := #[]
  let mut mine : Array (Name × Name × ConstantInfo) := #[]
  let all := env.constants.map₁.fold (init := (#[] : Array (Name × ConstantInfo))) fun a n c => a.push (n, c)
  for (n, ci) in all do
    if ci matches .axiomInfo _ then axs := axs.push n
    for u in (mentions ci) do rev := rev.alter u fun | none => some #[n] | some a => some (a.push n)
    if let some i := env.getModuleIdxFor? n then
      if let some m := env.header.moduleNames[i.toNat]? then
        if project.contains m then mine := mine.push (n, m, ci)
  let reach := axs.map fun a => (a, dependents rev a)
  let set (ns : Array Name) : NameSet := ns.foldl (·.insert ·) {}
  let comps := set (Cleap.Meta.generatedExt.getState env)
  let proofs := set (Cleap.Meta.generatedProofExt.getState env)
  let types := set (Cleap.Meta.generatedTypeExt.getState env)
  let h ← IO.FS.Handle.mk (out / "scope.tsv") .write
  let mut seenTerms : Std.HashMap Expr UInt64 := {}
  for (n, m, ci) in mine do
    if ci.isUnsafe || ci.isPartial then continue
    let x := excluded m
    let kinds := (if ci matches .thmInfo _ then "T" else "D")
      ++ (if ci matches .thmInfo _ && !n.isInternal && !x && isAudited profileRoots m then "t" else "")
      ++ (if comps.contains n then "c" else "") ++ (if proofs.contains n then "p" else "")
      ++ (if types.contains n then "y" else "") ++ (if x then "x" else "")
    let uses := reach.filterMap fun (a, s) => if s.contains n then some (toString a) else none
    let (statement, seen) := (hashTerm ci.type).run seenTerms
    seenTerms := seen
    h.putStrLn s!"{n}\t{m}\t{kinds}\t{" ".intercalate (uses.qsort (· < ·)).toList}\t{statement}"
  h.flush
  -- The ways to the axiom, from anything in the project. Cycles (a type and its constructors) are only edges here.
  let need := (reach.find? (·.1 == ``Classical.choice)).elim {} (·.2)
  let g ← IO.FS.Handle.mk (out / "graph.tsv") .write
  let mut seen : NameSet := {}
  let mut todo := mine.filterMap fun (n, _, _) => if need.contains n then some n else none
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let next := ((mentions ci).foldl (fun (s : NameSet) u => if need.contains u && u != n then s.insert u else s) {}).toArray
    g.putStrLn s!"{n}\t{" ".intercalate (next.map toString).toList}"
    todo := todo ++ next
  g.flush
  IO.println s!"{mine.size} constants of {project.size} modules; Lean {Lean.versionString}"
  return 0
