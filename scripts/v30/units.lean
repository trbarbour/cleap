import Cleap.Bridge.AuditAllImports

/-!
The eight equations of every admitted unit of the tree (doc/TASK-LEAN-AFTER-451.md, V30 item 1; results in
doc/reports/REPORT-V30.md). By hand, after `lake build` and `lake test`, from the repository's root:

    lake env lean scripts/v30/units.lean

It asks production about every level that a record names, with the ordinary policy and with the exception. A unit is
admitted where the first refuses and the second accepts. For each it prints the table of
`Cleap.Bridge.V30Equations`, which throws where a reading or the model parts from the old check.
-/

open Lean Meta Cleap.Bridge Cleap.Meta.PairGen

#eval show MetaM Unit from do
  let levels := ((← recordOutcomes).map (·.2.1) |>.filter fun | .str _ "G" => true | _ => false).toList.eraseDups
  let mut admitted := []
  let mut refused := 0
  for G in levels do
    unless (← productionVerdict .ordinary G) matches .accept do
      if (← productionVerdict .withException G) matches .accept then admitted := admitted ++ [G]
      else refused := refused + 1
  IO.println s!"{levels.length} levels; {admitted.length} admitted by the exception; {refused} refused"
  for G in admitted do
    let some u ← V24Decide.subject? G.getPrefix | throwError "`{G}` is no lifted unit"
    IO.println (← V30Equations.table u)
