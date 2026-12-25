import Cleap.Bridge.V35Record

/-!
# Cleap.Tests.V35Retry: the same questions after ones that failed at a low limit (step V35)

doc/TASK-LEAN-AFTER-526.md, V35. Test module. The first question that this file asks is one that fails, before Lean has
made an unfolding equation for any of the units here. The scope hides the units' names and has another instance for
lists. After each limit the whole matrix is asked again without it. Which limit is the lowest that suffices isn't
pinned: it depends on what Lean has kept from earlier questions.
-/

namespace Cleap.Tests.V35Retry

open Lean Meta
open Cleap.Bridge
open Cleap.Bridge.V35Reads

/-- **Limits, from the lowest up.** At each, every case is asked at every transparency (`row` throws if a wrong one is
accepted). Then the matrix without the limit has to be the recorded one. The lowest limit has to stop every right case,
and the highest none. -/
def retried (what : String) (limits : List Nat) (limit : Nat → Caller) : MetaM Unit := do
  let mut accepted := #[]
  for n in limits do
    let m ← matrix (limit n)
    accepted := accepted.push (acceptedIn m)
    unless shown (← matrix) == V35Record.recorded do throwError "after {what} {n}, other rows"
  unless accepted[0]? == some 0 do throwError "the lowest limit stops not every question: {accepted}"
  -- three right cases, at `default` and `all`
  unless accepted.back? == some 6 do throwError "the highest limit stops a question: {accepted}"
  logInfo m!"{what}: {limits.length} limits, and the recorded rows after each"

namespace Hiding
def Cleap.Bridge.V35Unit.honest.G : Nat := 0

attribute [local instance 100000] V35Unit.choosesTwice

#eval show MetaM Unit from do
  if (← traces).2.any id then throwError "an unfolding equation is there before the first question"

/-- info: maxHeartbeats: 7 limits, and the recorded rows after each -/
#guard_msgs in
#eval retried "maxHeartbeats" [1, 5, 20, 100, 400, 1000, 200000] heartbeats

/-- info: maxRecDepth: 6 limits, and the recorded rows after each -/
#guard_msgs in
#eval retried "maxRecDepth" [5, 8, 13, 21, 34, 512] depth

#eval V35Record.agrees (names := true) (inst := true)

end Hiding
end Cleap.Tests.V35Retry
