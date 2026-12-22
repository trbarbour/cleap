import Cleap.Bridge.P22Tests
import Cleap.Bridge.V23Fixtures

/-!
# Cleap.Bridge.V23Calls: the calls that return functions, by record and by reading (step V23, W11)

doc/TASK-V23.md W11. Test module. The lifter's record names a returned function by its call since step
P22 (`callsOfRun`), and step V22's reading names it from the body alone (`V22CallRead`).

`P22Tests.agreement` starts from the record: it compares the function at each site the record names. A
site that the reading gives to a returned function, and the record doesn't, isn't seen there. Here the
sites themselves are compared, in both directions (`onlyIn`), so the two readings name the same sites
and, by `agreement`, the same functions.

In a unit of `List.filter`'s class neither names any: its one function is a parameter. The term of step
V23 has no form for a returned function, so that is what its class needs.
-/

namespace Cleap.Bridge.V23Calls

open Lean Meta
open Cleap.Meta.PairGen (CallUse callsOfRun findRecord)
open Cleap.Bridge.V22CallRead (UseAt)
open Cleap.Bridge.P22Tests (agreement)

/-- The sites handed to returned functions that one side names and the other doesn't: the record's
first, then the reading's. A path is relative to the supply of its scope, so two scopes may have one
path, and paths are counted. -/
def onlyIn (calls : Array CallUse) (uses : Array UseAt) : List (List Nat) × List (List Nat) :=
  let ours := (calls.map (·.path)).toList
  let theirs := (uses.filterMap fun u => u.callee.map fun _ => u.path).toList
  (theirs.foldl List.erase ours, ours.foldl List.erase theirs)

/-- What the record of body `D` names, and what is read from `D`. `none` if `D` has no record. -/
def both (D : Name) : MetaM (Option (Array CallUse × Array UseAt)) := do
  let .ok (k, rec) ← findRecord D | return none
  return some (callsOfRun k.unit rec, (← V22CallRead.readUnit D).2.1)

/-- **W11 for one body**: how many sites the two name, all of them the same and with one function each;
or an error. -/
def compared (D : Name) : MetaM Nat := do
  let some (calls, uses) ← both D | throwError "{D} has no record"
  let (r, b) := onlyIn calls uses
  unless r.isEmpty && b.isEmpty do
    throwError "{D}: sites given to returned functions by the record only: {r}; by the body only: {b}"
  let a ← agreement D
  unless a.faults.isEmpty && a.unknown == 0 && a.same == calls.size do
    throwError "{D}: {a.same} of {calls.size} agree, {a.unknown} unknown, {a.faults}"
  return calls.size

/-! ## The units of the class -/

/-- info: [0, 0, 0, 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval show MetaM _ from [``List.filter.G, ``V23Lams.early.G, ``V23Lams.reject.G, ``V23Lams.unused.G,
  ``V23Lams.takeOrStop.G, ``V23Lams.nested.G, ``V23Lams.inside.G, ``V23Lams.redex.G].mapM compared

/-! ## Units with returned functions -/

/-- info: [2, 2, 2, 2, 2] -/
#guard_msgs in
#eval show MetaM _ from [``V22Lams.oneResult.L, ``V22Lams.oneArgument.L, ``V22Lams.twoArguments.L,
  ``P22Tests.two.L, ``P22Tests.arms.G].mapM compared

/-! ## Every body with a record in scope

The counts depend on the imports, so they are printed and not checked in. A body that can't be read is an
error. -/

run_cmd Elab.Command.liftTermElabM do
  let mut sites := 0
  let mut bodies := 0
  for (D, _) in (Cleap.Meta.recordKeyExt.getState (← getEnv)).toList do
    let .ok _ ← findRecord D | continue
    sites := sites + (← compared D)
    bodies := bodies + 1
  if sites == 0 then throwError "nothing was compared"
  logInfo m!"{bodies} bodies compared, which hand {sites} sites to functions that calls returned"

/-! ## Mutations: each direction finds its fault

`two` hands sites 2 and 3 to the results of its two calls. A record without the first is what
`agreement` can't see: it agrees on every call the record names. -/

/-- info: [([], []), ([], [[2]]), ([[3]], [])] -/
#guard_msgs in
#eval show MetaM _ from do
  let some (calls, uses) ← both ``P22Tests.two.L | throwError "no record"
  return [onlyIn calls uses, onlyIn (calls.filter (·.path != [2])) uses,
    onlyIn calls (uses.filter (·.path != [3]))]

end Cleap.Bridge.V23Calls
