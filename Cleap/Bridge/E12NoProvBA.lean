import Cleap.Bridge.E12NoProvB
import Cleap.Bridge.E12NoProvA

/-!
# Cleap.Bridge.E12NoProvBA: the diamond with no common provider, `B` imported first (step E12.1, T1b)

doc/TASK-E12.md F1, with Fable's ruling (`/mnt/project-files/e12/fable-ruling.md`). Both sides declared
`Cleap.Bridge.E12NoProvBase.thr.toRef_rec` with identical statements; Lean 4.25 accepts the two on import and reports the
first importer as its module. So there are two declarations and two records, each at its own declaring
module, and the coverage check, which counts a record once under the module Lean reports, counts it
once. Which side Lean reports follows import order: checked here to be one of the two declarers, and
not pinned as a fact about the tree.

A joint importer that runs a pairing reaching the lemma reuses it: no third declaration and no record
(the generator finds the lemma declared and records nothing; F1 allows at most a use record).
-/

open Cleap.Std (N)
open Cleap.Bridge.E12Records (recordsOf homeOf)

namespace Cleap.Bridge.E12NoProvBA

/-- info: records: 2; reported module a declarer: true -/
#guard_msgs in
run_meta do
  let n : Lean.Name := `Cleap.Bridge.E12NoProvBase.thr.toRef_rec
  let rs ← recordsOf n
  let h ← homeOf n
  let declarers := [`Cleap.Bridge.E12NoProvA, `Cleap.Bridge.E12NoProvB]
  Lean.logInfo m!"records: {(rs.filter (·.1 == "record")).length}; reported module a declarer: {declarers.contains h}"

/-- The joint importer's query. -/
@[logic] def j : N := let x : N := free; Cleap.Bridge.E12NoProvBase.thr x x

#guard_msgs (drop info) in
#logic_pairing_snd j

/-- info: here: []; declared here: false -/
#guard_msgs in
run_meta do
  let n : Lean.Name := `Cleap.Bridge.E12NoProvBase.thr.toRef_rec
  let rs ← recordsOf n
  let here := rs.filter (·.2 == `Cleap.Bridge.E12NoProvBA)
  Lean.logInfo m!"here: {here.map (·.1)}; declared here: {(← homeOf n) == `Cleap.Bridge.E12NoProvBA}"

end Cleap.Bridge.E12NoProvBA
