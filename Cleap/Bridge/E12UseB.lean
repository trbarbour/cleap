import Cleap.Meta.PairGen
import Cleap.Bridge.AddRefRec
import Audit.RegistrationCheck
import Cleap.Bridge.E12Records

/-!
# Cleap.Bridge.E12UseB: the other side of the record diamond (step E12.1, T1)

doc/TASK-E12.md F1. The pairing of `ub` reaches `Cleap.Std.add.toRef_rec`, the reference form of the
library's addition, which its provider `Cleap.Bridge.AddRefRec` (imported; until step E13 `Cleap.Bridge.PairGenReg`) declared and recorded. The command reuses it: it neither
declares nor records it (the registration check lists only the query's own declarations), and the one
record stays at its declaring module. REPORT-E11 F4's three records of this lemma were three
declarations, by modules that imported no provider (`Cleap.Bridge.E12NoProvA` shows that case).
-/

open Cleap.Std (N)
open Cleap.Bridge.E12Records (recordsOf homeOf)

namespace Cleap.Bridge.E12UseB

/-- `(x + 1) + x`, by the library's addition. -/
@[logic] def ub : N := let x : N := free; Cleap.Std.add (N.succ x) x

/--
info: Cleap.Bridge.E12UseB.ub.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairRec.Snd.recNat ×1
reference forms: [Cleap.Std.add.toRef_rec]
---
info: registration: command `Cleap.Meta.PairGen.elabLogicPairingSnd`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E12UseB.ub.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E12UseB.ub.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E12UseB.ub.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicPairingSnd in
#logic_pairing_snd ub

/-- info: [(record, Cleap.Bridge.AddRefRec)]; declared in Cleap.Bridge.AddRefRec -/
#guard_msgs in
run_meta Lean.logInfo m!"{← recordsOf `Cleap.Std.add.toRef_rec}; declared in {← homeOf `Cleap.Std.add.toRef_rec}"

end Cleap.Bridge.E12UseB
