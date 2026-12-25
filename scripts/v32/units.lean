import Cleap.Bridge.AuditAllImports

/-!
The admitted filter units of the tree, and what each is linked to by (doc/TASK-LEAN-PARALLEL-478.md, V32 item 1;
results in doc/reports/REPORT-V32.md). By hand, after `lake build`, from the repository's root:

    lake env lean scripts/v32/units.lean

First it looks for every theorem of the environment that says `V23Rec.Obl` of something, whatever its name, and for
every level that production admits by the exception alone. Then it prints the links of each admitted unit, and where
each was read. It throws where a unit that is admitted has no manifest in `V32Inspect.units`, or the other way round.
-/

open Lean Meta Cleap.Bridge Cleap.Meta.PairGen
open V32Spine (readStmt)
open V32Inspect (units inspect homeOf)

/-- The constants of a unit in the right side of a function's unfolding equation, which is its text. -/
def calls (unit F : Name) : MetaM (List Name) := do
  let some eqDef ← getUnfoldEqnFor? F (nonRec := true) | throwError "`{F}` has no unfolding equation"
  forallTelescope (← inferType (mkConst eqDef)) fun _ b => do
    let some (_, _, r) := b.eq? | throwError "`{eqDef}` is not an equation"
    return (r.getUsedConstants.filter fun n => unit.isPrefixOf n && !n.isInternal && (n matches .str _ "L" | .str _ "G")).toList

#eval show MetaM Unit from do
  let env ← getEnv
  -- every statement of an obligation
  let said := env.constants.fold (init := #[]) fun acc n ci => match ci with
    | .thmInfo v => match (readStmt v.type).body.head with
      | .const h => if h == V32Inspect.obl then acc.push n else acc
      | _ => acc
    | _ => acc
  let said := said.qsort Name.lt
  IO.println s!"{said.size} theorems that say the obligation of something: {said.toList}"
  -- every admitted level
  let levels := ((← recordOutcomes).map (·.2.1) |>.filter fun | .str _ "G" => true | _ => false).toList.eraseDups
  let mut admitted := []
  for G in levels do
    unless (← productionVerdict .ordinary G) matches .accept do
      if (← productionVerdict .withException G) matches .accept then admitted := admitted ++ [G]
  IO.println s!"{levels.length} levels; admitted by the exception: {admitted}"
  unless admitted.all (units.map (·.level)).contains && units.all (admitted.contains ·.level) do
    throwError "the manifests are not of the admitted units"
  for m in units do
    IO.println s!"{m.unit}\n  names: {(inspect env units m).text}\n  declared in {homeOf env m.fuel}, evidence in {homeOf env m.thm}"
    IO.println s!"  text of the fuel function: {← calls m.unit m.fuel}"
    IO.println s!"  text of the level: {← calls m.unit m.level}"
    IO.println s!"  text of the matcher: {← calls m.unit m.matcher}"
    let some u ← V24Decide.subject? m.unit | throwError "not lifted"
    IO.println s!"  the lifter's record: source {u.source}, matcher by convention {u.matcher}"
    let .ok f ← V24Decide.decideUnit u | throwError "outside the class"
    let value (n : Name) : MetaM Expr := do
      let some v := Cleap.Meta.valueOrProof? (← getConstInfo n) | throwError "no value"
      return v
    IO.println s!"  the term's body is the one read from the source: {(← value m.term) == V23Arm.quoteTm f.term}; sites {
      V24Decide.sites f.term}"
    IO.println s!"  the table's body is the one read from the source: {(← value m.table) == f.ops}; lists by {
      ((← value m.table).getUsedConstants.filter (·.toString.startsWith "List.L")).toList}"
    let .str _ "occObl" := m.thm | throwError "another name"
    let twin ← getConstInfo (m.unit ++ `occUnit)
    IO.println s!"  the matcher's level in the theorem's type: {
      (← getConstInfo m.thm).type.getUsedConstants.contains (m.unit ++ `M1.G)}; in its lemma's: {
      twin.type.getUsedConstants.contains (m.unit ++ `M1.G)}"
