import Cleap.Bridge.NEG3Complement

/-!
# Cleap.Bridge.NEG4ConflictB: the other of two conflicting registrations (step NEG4, T5)

doc/TASK-NEG4.md N5, T5. See `Cleap.Bridge.NEG4ConflictA`: this module registers the claim
`negSound` of `low` from the incomplete procedure (`probeRun`, below `5`).
-/

open KicsLean.Complement
open Cleap.Bridge.NEG3Complement

namespace Cleap.Bridge.NEG4ConflictB

/-- `low`'s soundness, from enumeration below `5`. -/
@[logic_neg_claim negSound low]
theorem low_negSound_probe : NegSound (probeRun (fun _ => True) [0] (.le 1) 5) := probeRun_sound _ _ _ _

end Cleap.Bridge.NEG4ConflictB
