import Parent
import Cleap.Bridge.M5Client
import Cleap.Bridge.M12Client

/-!
# What the private command shows (step M72)

Not in the build. `run.sh` runs this file. `compare.py DIR controls` has the other faults.
-/

open Lean Elab Command
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M5Client

/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m72_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-! A reply with texts in it: the rule that is left out has its name there. -/

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (1801 cases left open)
beside the table: the rule freeN, which is not in the table, finds no result at this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m72_show M12Client.gap.replyAny (Request.any M12Client.gap.input) ⟨0, defaultSchedule, 2⟩

/-! The worker's stack overflows. This process shows the reason and today's answer. -/

/--
info: the search in a process of its own gave nothing: the process ended with code 134 and no reply
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m72_fault "overflow" 20000 sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-! A definition of this very file goes to the worker with the job. -/

def here : Nat := 4

/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m72_show sum2.reply (Request.value (sum2.input 2) (.ofNat here)) full

/-! An axiom has no code, and today's command doesn't read the reply either. -/

axiom which : RunReport sum2.negQuery.S sum2.L

/--
info: the search in a process of its own gave nothing: the search didn't run: `which` not supported by code generator; consider marking definition as `noncomputable`
---
error: #logic_neg_show: the report's round index does not reduce to a numeral
-/
#guard_msgs in m72_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) which

/-! A number over the limit: no process is started. -/

/--
info: the search in a process of its own gave nothing: a number of the request is 1000001, over the limit of 1000000
---
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in m72_show sum2.replyAny (Request.any (sum2.input 1000001)) full

/-- info: false -/
#guard_msgs in run_cmd do logInfo m!"{(← getEnv).contains `_m72.answer}"
