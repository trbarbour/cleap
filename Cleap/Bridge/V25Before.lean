import Cleap.Bridge.V24Checker
import Cleap.Bridge.V25Without

/-!
# Cleap.Bridge.V25Before: a client that imports the checker of refusal G3 before the unit (step V25)

doc/TASK-V25.md T1, the first case, and H3: registering an elaborator gives a client no authority. Test module.
-/

namespace Cleap.Bridge.V25

/-- info: ("accepted", "refused:") -/
#guard_msgs in
#eval show Lean.MetaM _ from do
  return (← verdict, ((← verdict .ordinary).take 8).toString)

/-- A client's own answer for every level. -/
@[term_elab Cleap.Meta.PairGen.g3Evidence] def mine : Lean.Elab.Term.TermElab := fun _ _ =>
  Lean.throwError "the client's own"

-- the later one, which Lean would try first for the term; production doesn't ask it
/-- error: the client's own -/
#guard_msgs in
#check g3_evidence% List.filter.G

/-- info: "accepted" -/
#guard_msgs in
#eval show Lean.MetaM _ from verdict

end Cleap.Bridge.V25
