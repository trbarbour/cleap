import Cleap.Bridge.AuditAll

/-!
# Cleap.Bridge.E4Boundary: the structural walk under the old and the new boundary (step E4, C8)

doc/TASK-E4.md H10, C8. Check 1 of the audit (`Cleap.Meta.Audit.inGeneratedScope`) followed, until
step E4, generated code and every module under `Cleap` outside `Cleap.Tests`; since E4 it follows
generated code and the library modules of the inventory. Over every generated name the audit job
visits, this module walks both ways and pins the two differences and the verdict, which REPORT-E4
lists: the declarations no longer visited (out of scope: hand lemmas of example modules; or
unreachable: library declarations reached before only through such lemmas), the declarations newly
visited (the runtime), and that no declaration of either walk uses well-founded recursion.
-/

namespace Cleap.Bridge.E4Boundary

open Lean Cleap.Meta

/-- The declarations a structural walk from `n` visits under `scope`, added to `seen`. -/
def walk (env : Environment) (scope : Name → Bool) (n : Name) (seen : NameSet) : NameSet := Id.run do
  let mut seen := seen
  let mut todo := [n]
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let some mi := env.find? m | continue
    for c in mi.getUsedConstantsAsSet.toList do
      if scope c && !seen.contains c then todo := c :: todo
  return seen

/-- The rule before step E4: a module under `Cleap` outside `Cleap.Tests`. -/
def oldLibrary (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => match env.header.moduleNames[i.toNat]? with
    | some m => (`Cleap).isPrefixOf m && !(`Cleap.Tests).isPrefixOf m
    | none => false
  | none => false

/--
info: old 12455, new 15296 visited; dropped 634 (602 out of scope, 32 unreachable), added 3475; using well-founded recursion: old [], new []
-/
#guard_msgs in
run_meta do
  let env ← getEnv
  let names := generatedExt.getState env ++ generatedProofExt.getState env
  let generated : NameSet := names.foldl (·.insert ·) {}
  let lib := Cleap.Meta.Inventory.librarySet
  let newScope := fun c => inGeneratedScope env generated c lib
  let oldScope := fun c => inGeneratedScope.owned generated c || oldLibrary env c
  let (vOld, vNew) := names.foldl (fun (o, n) x => (walk env oldScope x o, walk env newScope x n)) ({}, {})
  let dropped := vOld.toList.filter (!vNew.contains ·)
  let added := vNew.toList.filter (!vOld.contains ·)
  let out := dropped.filter (!newScope ·)
  let nonS (v : NameSet) := v.toList.filter fun m => match env.find? m with
    | some mi => mi.getUsedConstantsAsSet.toList.any (nonStructural.contains ·)
    | none => false
  logInfo m!"old {vOld.size}, new {vNew.size} visited; dropped {dropped.length} ({out.length} out of \
    scope, {dropped.length - out.length} unreachable), added {added.length}; using well-founded \
    recursion: old {nonS vOld}, new {nonS vNew}"

end Cleap.Bridge.E4Boundary
