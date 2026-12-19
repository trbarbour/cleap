import Cleap.Bridge.NEG3Complement

/-!
# Cleap.Bridge.NEG4ConflictA: one of two conflicting registrations (step NEG4, T5)

doc/TASK-NEG4.md N5, T5. This module and `Cleap.Bridge.NEG4ConflictB` import neither each other and
each register the claim `negSound` of NEG3's specification `low` (`x ≤ 1`), with different runs. A
module that imports both (`Cleap.Bridge.NEG4Tests`) sees both registrations; `#logic_neg_claims low`
refuses, naming both.
-/

open KicsLean.Complement
open Cleap.Bridge.NEG3Complement

namespace Cleap.Bridge.NEG4ConflictA

/-- `low`'s soundness, from the checked complement. -/
@[logic_neg_claim negSound low]
theorem low_negSound_checked : NegSound (negRun (fun _ => True) [0] (.le 1)) := negRun_sound _ _ _

end Cleap.Bridge.NEG4ConflictA
