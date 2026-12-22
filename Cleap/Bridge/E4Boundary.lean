import Cleap.Meta.AuditChecks
import Cleap.Bridge.AuditAllImports

/-!
# Cleap.Bridge.E4Boundary: the structural walk under the old and the new boundary (step E4, C8)

doc/TASK-E4.md H10, C8. Check 1 of the audit (`Cleap.Meta.Audit.inGeneratedScope`) followed, until
step E4, generated code and every module under `Cleap` outside `Cleap.Tests`; since E4 it follows
generated code and the library modules of the inventory. Over every generated name the audit job
visits, this module walks both ways and checks the verdict (until integration rule I1 it also
pinned the two differences, which REPORT-E4 lists; they are whole-tree facts, so are no longer
pinned): the declarations no longer visited (out of scope: hand lemmas of example modules; or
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
info: no declaration either walk visits uses well-founded recursion
-/
#guard_msgs in
run_meta do
  let env ← getEnv
  let names := generatedExt.getState env ++ generatedProofExt.getState env
  let generated : NameSet := names.foldl (·.insert ·) {}
  let lib := Cleap.Meta.Inventory.librarySetOf env
  let newScope := fun c => inGeneratedScope env generated c lib
  let oldScope := fun c => inGeneratedScope.owned generated c || oldLibrary env c
  let (vOld, vNew) := names.foldl (fun (o, n) x => (walk env oldScope x o, walk env newScope x n)) ({}, {})
  let dropped := vOld.toList.filter (!vNew.contains ·)
  let added := vNew.toList.filter (!vOld.contains ·)
  let out := dropped.filter (!newScope ·)
  let nonS (v : NameSet) := v.toList.filter fun m => match env.find? m with
    | some mi => mi.getUsedConstantsAsSet.toList.any (nonStructural.contains ·)
    | none => false
  -- Integration rule I1 (doc/CHECKS.md): the walk sizes are whole-tree facts, so they are no
  -- longer pinned; the verdict is the invariant, and a violation is an error naming each offender.
  -- The sizes on 18 December are in REPORT-E4.
  let (wOld, wNew) := (nonS vOld, nonS vNew)
  if vNew.isEmpty then throwError "E4 boundary: the new walk visited nothing, so nothing was checked"
  unless wOld.isEmpty && wNew.isEmpty do
    throwError m!"E4 boundary: declarations using well-founded recursion: old {wOld}, new {wNew} \
      (old {vOld.size}, new {vNew.size} visited; dropped {dropped.length} ({out.length} out of scope, \
      {dropped.length - out.length} unreachable), added {added.length})"
  logInfo m!"no declaration either walk visits uses well-founded recursion"

end Cleap.Bridge.E4Boundary
