import Cleap.Bridge.B7Base
import Cleap.Bridge.B7FastA
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.B7NamesOne: the same names with one schedule in scope (step B7, O2)

doc/TASK-B7.md B7.1, Y1. Only `Cleap.Bridge.B7FastA.fast` is imported. The names of `b7q`'s claims
at it are those of `Cleap.Bridge.B7Names`, where `Cleap.Bridge.B7FastB.fast` is in scope too: the
name doesn't depend on which other schedules are imported.

Each of the two modules derives the claims itself: importing one ready-made proof into both would
remove what they test. This is a listed exception (step E14.1, `derivedTwiceExceptions` in
`Audit/Coverage.lean`), for these two modules and these claims; a third module that derives them fails
`lake exe coverage`. A client that wants the claims needs one provider (`Cleap.Meta.Provider`).
-/

namespace Cleap.Bridge.B7NamesOne

open Cleap.Bridge.B7Base

/--
info: #logic_derive_claims Cleap.Bridge.B7Base.b7q at Cleap.Bridge.B7FastA.fast:
  Cleap.Bridge.B7Base.b7q.certified: added, registered as `certified`
  Cleap.Bridge.B7Base.b7q.sound: added, registered as `sound`
  Cleap.Bridge.B7Base.b7q.covered_at.Cleap.Bridge.B7FastA.fast: added, registered as `covered`
  Cleap.Bridge.B7Base.b7q.correct_at.Cleap.Bridge.B7FastA.fast: added
-/
#guard_msgs in
#logic_derive_claims b7q at Cleap.Bridge.B7FastA.fast

example : Cleap.Bridge.Covered b7q.ctx Cleap.Bridge.B7FastA.fast (source% b7q)
    Cleap.Bridge.scalarView b7q.L := b7q.covered_at.Cleap.Bridge.B7FastA.fast

end Cleap.Bridge.B7NamesOne
