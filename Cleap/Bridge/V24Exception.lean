import Cleap.Bridge.V24Checker
import Cleap.Bridge.V23Tests

/-!
# Cleap.Bridge.V24Exception: refusal G3 with its exception (step V24.4)

doc/TASK-V24.md T5. Test module. `V24Checker` is imported here, so production's own checks grant the
exception. The other test modules don't import it, and their pins of production's refusals stand.
-/

namespace Cleap.Bridge.V24Exception

open Lean Meta
open Cleap.Meta.PairGen (Verdict productionVerdict recToRefS g3CheckerHook installG3Checker)

def verdictText : Verdict → String
  | .accept => "accepted"
  | .refuse why => s!"refused: {why}"
  | .noRecord c => c.text

/-- Production's verdicts on some levels. -/
def verdicts (Gs : List Name) : MetaM Unit := do
  for G in Gs do logInfo m!"{G}: {verdictText (← productionVerdict G)}"

/-- Runs with another checker installed, or with none. -/
def withChecker {α : Type} (c : Option (Name → MetaM (Option MessageData))) (x : MetaM α) : MetaM α := do
  let own ← g3CheckerHook.get
  g3CheckerHook.set c
  try x finally g3CheckerHook.set own

/-! ## Granted -/

/--
info: List.filter.G: accepted
---
info: Cleap.Bridge.V23Lams.reject.G: accepted
---
info: Cleap.Bridge.V23Lams.inside.G: accepted
---
info: Cleap.Bridge.V23Lams.redex.G: accepted
-/
#guard_msgs in
#eval verdicts [``List.filter.G, ``V23Lams.reject.G, ``V23Lams.inside.G, ``V23Lams.redex.G]

/-! ## Withheld: the refusal stands, and says why -/

-- no checker
/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
-/
#guard_msgs in
#eval withChecker none <| verdicts [``List.filter.G]

-- a unit with two readings; another table under the unit's name; not a lifted unit; its call run twice
/--
info: Cleap.Bridge.V23Lams.nested.G: refused: #logic_pairing: `Cleap.Bridge.V23Lams.nested.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.nested.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.nested.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: its arm can't be read: an operation in place of a Boolean: `Bool.L.true`.
From the source: bind (ask 0) (select (read 0) (call 1) (op1 0 (select (read 0) (op0 0) (call 2))))
---
info: Cleap.Bridge.V23Lams.takeOrStop.G: refused: #logic_pairing: `Cleap.Bridge.V23Lams.takeOrStop.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.takeOrStop.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.takeOrStop.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `Cleap.Bridge.V23Lams.takeOrStop.occOps` is not its table of operations
---
info: Cleap.Bridge.V21Twin.twice.G: refused: #logic_pairing: `Cleap.Bridge.V21Twin.twice.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V21Twin.twice.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `Cleap.Bridge.V21Twin.twice` is not a lifted unit
---
info: Cleap.Bridge.V23Tests.sameSite.G: refused: two independent recursive calls at one supply `site 1 s`
The exception to this refusal is withheld: `Cleap.Bridge.V23Tests.sameSite` is not a lifted unit
-/
#guard_msgs in
#eval verdicts [``V23Lams.nested.G, ``V23Lams.takeOrStop.G, ``V21Twin.twice.G, ``V23Tests.sameSite.G]

-- another unit's evidence; and none
/--
info: Cleap.Bridge.V23Lams.reject.G: refused: #logic_pairing: `Cleap.Bridge.V23Lams.reject.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.reject.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.reject.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `List.filter.occObl` has another type than this unit's
---
info: Cleap.Bridge.V23Lams.reject.G: refused: #logic_pairing: `Cleap.Bridge.V23Lams.reject.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.reject.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.reject.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: there is no `Cleap.Bridge.V23Lams.reject.gone`
-/
#guard_msgs in
#eval show MetaM Unit from do
  for thm in [``List.filter.occObl, `Cleap.Bridge.V23Lams.reject.gone] do
    let ask (_ : Name) : MetaM (Option MessageData) := do
      let some s ← V24Decide.subject? `Cleap.Bridge.V23Lams.reject | return some m!"not lifted"
      (V24Decide.noException? s thm).run'
    withChecker (some ask) <| verdicts [``V23Lams.reject.G]

-- a checker that fails
/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: a limit of the analysis
-/
#guard_msgs in
#eval withChecker (some fun _ => throwError "a limit of the analysis") <| verdicts [``List.filter.G]

/-! ## The exception answers G3, and nothing else -/

-- Another check of the same pass: a level that G3 refuses, and with a site that isn't literal. Whatever a
-- checker says, the site is refused.
/--
info: Cleap.Bridge.V23Tests.both.G: refused: #logic_pairing: `Cleap.Bridge.V23Tests.both.G` makes a recursive call at a supply whose digit or base is not a literal site of the level's supply in `Cleap.Bridge.V23Tests.both.G.eq_def`: its identity cannot be determined before inlining, so the call is refused (step V13 G3)
---
info: List.filter.G: accepted
-/
#guard_msgs in
#eval withChecker (some fun _ => return none) <| verdicts [``V23Tests.both.G, ``List.filter.G]

-- Another check of the rule: the evidence for `List.filter` is valid, and the rule for a recursion refuses
-- its shape.
/--
error: #logic_pairing: `List.filter.G` is not one level of a recursion with a supply and one fixed parameter (no fixed parameter, or two or more, are outside step V10.1)
-/
#guard_msgs in
#eval show MetaM Unit from do discard <| recToRefS ``List.filter.L

-- The comparison of step V20 asks what the checks say by themselves, here too.
/-- info: (some true, "accepted") -/
#guard_msgs in
#eval show MetaM _ from do
  return ((← V20G3Class.productionRefusal ``List.filter.G).map (·.isG3),
    verdictText (← productionVerdict ``List.filter.G))

-- One procedure decides.
/-- error: a checker of refusal G3 is installed already -/
#guard_msgs in
#eval show MetaM Unit from do installG3Checker fun _ => return none

end Cleap.Bridge.V24Exception
