import Cleap.Meta.PairGen
import Cleap.Bridge.AddRefRec
import Audit.RegistrationCheck
import Cleap.Bridge.E12Records

/-!
# Cleap.Bridge.E12UseA: one side of the record diamond (step E12.1, T1, T2)

doc/TASK-E12.md F1. The pairing of `ua` reaches `Cleap.Std.add.toRef_rec`, the reference form of the
library's addition, which its provider `Cleap.Bridge.AddRefRec` (imported; until step E13 `Cleap.Bridge.PairGenReg`) declared and recorded. The command reuses it: it neither
declares nor records it (the registration check lists only the query's own declarations), and the one
record stays at its declaring module. REPORT-E11 F4's three records of this lemma were three
declarations, by modules that imported no provider (`Cleap.Bridge.E12NoProvA` shows that case).

T2: a second attempt to record it, and a second request for it from the generator, add no record.
-/

open Cleap.Std (N)
open Cleap.Bridge.E12Records (recordsOf homeOf)

namespace Cleap.Bridge.E12UseA

/-- `x + (x + 1)`, by the library's addition. -/
@[logic] def ua : N := let x : N := free; Cleap.Std.add x (N.succ x)

/--
info: Cleap.Bridge.E12UseA.ua.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairRec.Snd.recNat ×1
reference forms: [Cleap.Std.add.toRef_rec]
---
info: registration: command `Cleap.Meta.PairGen.elabLogicPairingSnd`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E12UseA.ua.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E12UseA.ua.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E12UseA.ua.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicPairingSnd in
#logic_pairing_snd ua

/-- info: [(record, Cleap.Bridge.AddRefRec)]; declared in Cleap.Bridge.AddRefRec -/
#guard_msgs in
run_meta Lean.logInfo m!"{← recordsOf `Cleap.Std.add.toRef_rec}; declared in {← homeOf `Cleap.Std.add.toRef_rec}"

/-! ## T2: recording it again, redeclaring it -/

-- A generator that records the reused lemma again writes a use record, not a second record.
/--
info: [(record, Cleap.Bridge.AddRefRec), (use, Cleap.Bridge.E12UseA)]; declared in Cleap.Bridge.AddRefRec
-/
#guard_msgs in
run_meta do
  Cleap.Meta.recordGeneratedProofs #[`Cleap.Std.add.toRef_rec]
  Lean.logInfo m!"{← recordsOf `Cleap.Std.add.toRef_rec}; declared in {← homeOf `Cleap.Std.add.toRef_rec}"

-- The generator asked for the lemma again (`recToRef`, which the pairing calls per recursive callee)
-- finds it declared and returns it: nothing is declared, nothing recorded.
/--
info: Cleap.Std.add.toRef_rec: 0 declarations added; [(record, Cleap.Bridge.AddRefRec), (use, Cleap.Bridge.E12UseA)]
-/
#guard_msgs in
run_meta do
  let before := (← Lean.getEnv).constants.map₂.toList.length
  let n ← Cleap.Meta.PairGen.recToRef `Cleap.Std.add.L
  let after := (← Lean.getEnv).constants.map₂.toList.length
  Lean.logInfo m!"{n}: {after - before} declarations added; {← recordsOf n}"

end Cleap.Bridge.E12UseA
