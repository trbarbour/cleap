import Cleap.Meta.PairGen
import Cleap.Bridge.E12Records

/-!
# Cleap.Bridge.E12NoProvA: a side of the diamond with no common provider (step E12.1, T1b)

doc/TASK-E12.md F1, with Fable's ruling (`/mnt/project-files/e12/fable-ruling.md`). This module imports
no module that declares `Cleap.Std.add.toRef_rec`, so its pairing declares the lemma here and records it
here, at its declaring module. `Cleap.Bridge.E12NoProvB` does the same independently.
-/

open Cleap.Std (N)
open Cleap.Bridge.E12Records (recordsOf homeOf)

namespace Cleap.Bridge.E12NoProvA

@[logic] def nA : N := let x : N := free; Cleap.Std.add x (N.succ (N.succ x))

#guard_msgs (drop info) in
#logic_pairing_snd nA

/-- info: [(record, Cleap.Bridge.E12NoProvA)]; declared in Cleap.Bridge.E12NoProvA -/
#guard_msgs in
run_meta Lean.logInfo m!"{← recordsOf `Cleap.Std.add.toRef_rec}; declared in {← homeOf `Cleap.Std.add.toRef_rec}"

end Cleap.Bridge.E12NoProvA
