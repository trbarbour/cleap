import Command
import Cleap.Bridge.LU1Client

/-! # Checks of step LU2's command: `lake build Check` -/

open Cleap.Bridge.LU1Client Cleap.Bridge.NegTable

set_option lu2.order "first"

/-- The query of the client under another name, which has no names for its unknowns. -/
noncomputable def plain := week.negQuery

noncomputable def asked : AnyAnswer week.negChecker plain week.negTable (Request.any (week.input 2 5 5 2 2 0 0 2 1 2 2 1 0)) _ weekRun :=
  ask ⟨2, 5, 5, 2, 2, 0, 0, 2, 1, 2, 2, 1, 0⟩

/-- info: certified: no result at this input, since these can't hold together (found by a search over whole numbers; checked on the query at the input):
  guard 10: aThu ≤ 0
  guard 11: bThu ≤ 1
  guard 12: 2 ≤ aThu + bThu -/
#guard_msgs in #logic_neg_show ask ⟨2, 5, 5, 2, 2, 0, 0, 2, 1, 2, 2, 1, 0⟩

/-- info: certified: no result at this input, since these can't hold together (found by a search over whole numbers; checked on the query at the input):
  guard 10: unknown 4 ≤ 0
  guard 11: unknown 9 ≤ 1
  guard 12: 2 ≤ unknown 4 + unknown 9 -/
#guard_msgs in #logic_neg_show asked

/-- info: accepted, and 3 others refused -/
#guard_msgs in lu2_controls ask ⟨2, 5, 5, 2, 2, 0, 1, 2, 1, 2, 2, 1, 0⟩

/-- info: accepted, and 2 others refused -/
#guard_msgs in lu2_controls asked
