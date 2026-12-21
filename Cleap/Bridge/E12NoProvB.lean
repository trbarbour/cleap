import Cleap.Bridge.E12NoProvBase
import Cleap.Bridge.E12Records

/-!
# Cleap.Bridge.E12NoProvB: a side of the diamond with no common provider (step E12.1, T1b)

doc/TASK-E12.md F1, with Fable's ruling (`/mnt/project-files/e12/fable-ruling.md`). This module imports
no module that declares `Cleap.Bridge.E12NoProvBase.thr.toRef_rec`, so its pairing declares the lemma here and records it
here, at its declaring module. `Cleap.Bridge.E12NoProvA` does the same independently.
-/

open Cleap.Std (N)
open Cleap.Bridge.E12Records (recordsOf homeOf)

namespace Cleap.Bridge.E12NoProvB

@[logic] def nB : N := let x : N := free; Cleap.Bridge.E12NoProvBase.thr (N.succ (N.succ x)) x

#guard_msgs (drop info) in
#logic_pairing_snd nB

/-- info: [(record, Cleap.Bridge.E12NoProvB)]; declared in Cleap.Bridge.E12NoProvB -/
#guard_msgs in
run_meta Lean.logInfo m!"{← recordsOf `Cleap.Bridge.E12NoProvBase.thr.toRef_rec}; declared in {← homeOf `Cleap.Bridge.E12NoProvBase.thr.toRef_rec}"

end Cleap.Bridge.E12NoProvB
