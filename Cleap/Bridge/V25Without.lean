import Cleap.Bridge.V23Fixtures

/-!
# Cleap.Bridge.V25Without: a client that doesn't import the checker of refusal G3 (step V25)

doc/TASK-V25.md T1, the third case. Test module. The evidence for `List.filter` is in `V23Fixtures`, imported
here, and production refuses the level in the ordinary words. `V25Before` and `V25After` are the same client with
the checker's module imported before this one and after it.
-/

namespace Cleap.Bridge.V25

open Lean Meta Elab Term Command
open Cleap.Meta.PairGen (Verdict G3Policy productionVerdict g3CheckerNames g3Obligation g3Written g3Evidence)

def verdictText : Verdict → String
  | .accept => "accepted"
  | .refuse why => s!"refused: {why}"
  | .noRecord c => c.text

/-- Production's verdict on `List.filter` in the current environment. -/
def verdict (policy : G3Policy := .withException) : MetaM String :=
  return verdictText (← productionVerdict policy ``List.filter.G)

/--
info: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
-/
#guard_msgs in
#eval show MetaM Unit from do logInfo m!"{← verdict}"

-- word for word, the ordinary refusal
#guard_msgs in
#eval show MetaM Unit from do
  unless (← verdict) == (← verdict .ordinary) do throwError "{← verdict}"

-- Elaborators under the checker's names in a client's own file have no authority.
/--
info: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `Cleap.Bridge.V24Checker.obligation` is not the one of module `Cleap.Bridge.V24Checker`
-/
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  let (obl, wr, evid) := g3CheckerNames
  let own (n : Name) := mkIdent (`_root_ ++ n)
  liftCommandElabM do
    elabCommand (← `(@[term_elab $(mkIdent ``g3Obligation)] def $(own obl) : TermElab := fun _ _ =>
      return mkConst ``True))
    elabCommand (← `(@[term_elab $(mkIdent ``g3Written)] def $(own wr) : TermElab := fun _ _ =>
      return mkConst ``True))
    elabCommand (← `(@[term_elab $(mkIdent ``g3Evidence)] def $(own evid) : TermElab := fun _ _ =>
      return mkConst ``True.intro))
  logInfo m!"{← verdict}"

end Cleap.Bridge.V25
