import Execute
import Cleap.Bridge.M5Client
import Cleap.Bridge.M12Client

/-!
# What the private command shows, refuses and falls back to (step M47)

Not in the build. `run.sh` runs this file. Each message is the one that `#logic_neg_show` gives.
-/

open Lean Elab Command
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M5Client
open M47

/-- `m47_wrong PART ANSWER`: the command with one part of the proposal made wrong. -/
syntax "m47_wrong " ident term : command
@[command_elab commandM47_wrong__] unsafe def elabWrong : CommandElab := fun stx => do
  let some s := Spoil.all.find? (·.name == stx[1].getId.toString) | throwError "no such part"
  showElab ⟨stx[2]⟩ (spoil := s)

/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m47_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-! A search that stops, with its reason and the rule left out. -/

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (1801 cases left open)
beside the table: the rule freeN, which is not in the table, finds no result at this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m47_show M12Client.gap.replyAny (Request.any M12Client.gap.input) ⟨0, defaultSchedule, 2⟩

/-! ## A wrong part is refused, and today's command answers instead -/

/--
warning: the kernel refuses what the program returned: status
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m47_wrong value sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full
/--
warning: the kernel refuses what the program returned: status
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m47_wrong source sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full
/--
warning: the kernel refuses what the program returned: status
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m47_wrong status sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full
/--
warning: the kernel refuses what the program returned: cuts
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m47_wrong cut sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-! ## The same request again: nothing is left behind -/

/--
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m47_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-- info: false -/
#guard_msgs in run_cmd do logInfo m!"{(← getEnv).contains `_m47 || (← getEnv).contains (`_m47 ++ ``sum2.negQuery)}"

/-! ## A search that can't run as a program: `n` has no code -/

axiom n : Nat

/--
info: the search doesn't run as a program: `n` not supported by code generator; consider marking definition as `noncomputable`
---
info: has a result: 4, with a = 2 and b = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in m47_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) ((fun _ => full) n)
