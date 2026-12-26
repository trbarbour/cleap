import Wrong
import Cleap.Bridge.M5Client
import Cleap.Bridge.M12Client

/-!
# What the private command shows, refuses and falls back to (step M65)

Not in the build. `run.sh` runs this file. Each message is the one that `#logic_neg_show` gives.
-/

open Lean Elab Command
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M5Client
open M65

/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-! A search that stops, with its reason and the rule left out. -/

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (1801 cases left open)
beside the table: the rule freeN, which is not in the table, finds no result at this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_show M12Client.gap.replyAny (Request.any M12Client.gap.input) ⟨0, defaultSchedule, 2⟩

/-! ## A wrong part is refused, and today's command answers instead -/

/--
warning: the kernel refuses the record: status
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_wrong value sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full
/--
warning: the kernel refuses the record: status
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_wrong source sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full
/--
warning: the kernel refuses the record: status
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_wrong status sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full
/--
warning: the kernel refuses the record: cuts
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_wrong cut sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full
/--
warning: the kernel refuses the record: detail
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_wrong detail sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full
/--
warning: the kernel refuses the record: leftOut
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_wrong leftOut sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-! ## The same request again: nothing is left behind -/

/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m65_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-- info: false -/
#guard_msgs in run_cmd do logInfo m!"{(← getEnv).contains `_m65}"

/-! ## A reply that doesn't reduce: the round depends on an axiom, so neither command shows anything -/

axiom which : RunReport sum2.negQuery.S sum2.L

/--
info: the reply isn't read as one record: it doesn't reduce to data: which.3
---
error: #logic_neg_show: the report's round index does not reduce to a numeral
-/
#guard_msgs in m65_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) which

/-! ## The limit is the one of the options

Over it the record isn't shown, and today's command, which comes next, stops there too. The same request is shown again with the usual limit (above). -/

/--
error: (deterministic) timeout at `whnf`, maximum number of heartbeats (4000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs (error, drop info) in
set_option maxHeartbeats 4000 in
m65_show M12Client.gap.replyAny (Request.any M12Client.gap.input) ⟨0, defaultSchedule, 2⟩
