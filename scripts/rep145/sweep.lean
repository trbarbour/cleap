import Cleap.Bridge.AuditAllImports
import Cleap.Tests.REP145Client

/-!
Step REP145: the readers on every `@[logic]` definition of the library and its tests. After `lake build` run
`lake env lean scripts/rep145/sweep.lean`. See doc/reports/REPORT-REP145.md.
-/

open Lean Meta Cleap.Tests.REP145Client

-- Four readings of each definition take longer than one command may.
set_option maxHeartbeats 0

run_meta logInfo (← survey)
-- For each way: the queries that `source%` reads, those that it refuses, and those for which this way says something new.
run_meta logInfo (repr (← sweeps))
-- What `source%`, `case%`, `entry%` and `nested%` say of these.
run_meta do
  for q in (← sweep Cleap.REP145.Entry.ofDeclOpenWith).2.2 do
    let words ← (ways.eraseIdx 1).mapM fun (_, w) => return short (← Cleap.Tests.REP145Client.read w q)
    logInfo m!"{q}: {" | ".intercalate words}"
