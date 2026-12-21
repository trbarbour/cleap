import Cleap.Bridge.E12UseB
import Cleap.Bridge.E12UseA
import Cleap.Bridge.E8Rollback

/-!
# Cleap.Bridge.E12DiamondBA: the record diamond, `B` imported first (step E12.1, T1, T3)

doc/TASK-E12.md F1, F2. Both sides reused `Cleap.Std.add.toRef_rec`. Imported together, in this order or
the other (`Cleap.Bridge.E12DiamondAB`), there is one record of it, at its declaring module
`Cleap.Bridge.AddRefRec` (its provider since step E13); the pairings themselves add no record of it, and the one use record is
`Cleap.Bridge.E12UseA`'s T2 test, which records the lemma again by hand; the coverage check counts records at their
declaring module (`Audit/Coverage.lean`, `pinTable`), so it counts this one once.

T3: a failure injected in a third consumer after its reuse is rolled back: the consumer's declarations
and any record it wrote go, the provider and its record stay, and the retry succeeds.
-/

open Cleap.Std (N)

namespace Cleap.Bridge.E12DiamondBA

open Cleap.Bridge.E12Records (recordsOf homeOf)

/-- info: [(record, Cleap.Bridge.AddRefRec), (use, Cleap.Bridge.E12UseA)]; declared in Cleap.Bridge.AddRefRec -/
#guard_msgs in
run_meta Lean.logInfo m!"{← recordsOf `Cleap.Std.add.toRef_rec}; declared in {← homeOf `Cleap.Std.add.toRef_rec}"

/-! ## T3: a consumer that fails after its reuse -/

/-- `(x + 1) + (x + 1)`. -/
@[logic] def uc : N := let x : N := free; Cleap.Std.add (N.succ x) (N.succ x)

/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicPairingSnd`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicPairingSnd in
#logic_pairing_snd uc

-- After the rollback and the retry: the provider's record is where it was. The retry added its own
-- three declarations (`uc.T`, `uc.toRef_eq`, `uc.snd`) and no record of the reused lemma.
/-- info: [(record, Cleap.Bridge.AddRefRec), (use, Cleap.Bridge.E12UseA)]; declared in Cleap.Bridge.AddRefRec -/
#guard_msgs in
run_meta Lean.logInfo m!"{← recordsOf `Cleap.Std.add.toRef_rec}; declared in {← homeOf `Cleap.Std.add.toRef_rec}"

end Cleap.Bridge.E12DiamondBA
