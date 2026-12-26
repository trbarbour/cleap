import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback
import Cleap.Tests.REP34Producer

/-!
# Cleap.Tests.REP34Registration: what the producer records, and that a late failure leaves nothing (step REP34)

doc/TASK-LEAN-AFTER-625.md, REP34; CR1 and CA1 of doc/CHECKS.md. The producer isn't a command, so it isn't an entry point
and `#registration_complete` doesn't ask for it. The same functions are used on it all the same.

* **Registration**: `account`. Each constant that it adds is recorded for the audits, or it is a skeleton of the five
  definitions, or Lean's own beside one of these.
* **Failures**: a kernel failure is injected after the five queries, after the first declaration of the evidence, after
  the bundle (so, right before the inspector), and after the inspector. The inspector itself refuses. Each leaves
  nothing, and a retry under the same names succeeds.
-/

namespace Cleap.Tests.REP34Registration

open Lean Elab Command
open Cleap.Tests.REP30Tools Cleap.Tests.REP34Producer
open Audit.Registration (runCaptured classify Outcome)
open Cleap.Bridge.E8Rollback (exported gained)

def inText : String := "let x := false <|> true; (x, x)"

/-! ## Registration -/

/-- What one run adds, sorted as `#registration_check` does it, and undone. The check admits a skeleton only if the
command's own syntax has as many `@[logic]` definitions. Here a program writes these five, so the number is given. -/
def account (logicDefs : Nat) : CommandElabM Outcome := Cleap.Meta.Atomic.dryRun do
  let cap ← runCaptured (← `(run_cmd produceFive `reg inText))
  if (← MonadLog.hasErrors) then throwError "the run failed"
  liftCoreM (classify { cap with logicDefs } [])

/-- A name under the family's. -/
def under (n : Name) : Name := `Cleap.Tests.REP34Registration ++ n

run_cmd do
  let o ← account 5
  unless o.remainder.isEmpty && o.typesUnrecorded.isEmpty && o.types.isEmpty && o.recordedElsewhere.isEmpty do
    throwError "{o.report}"
  -- The five skeletons, and nothing else, are source.
  let skeletons := Role.all.map fun r => Cleap.Meta.skelRoot ++ under (Family.of `reg r)
  unless o.source.size == 5 && skeletons.all o.source.contains do throwError "{o.report}"
  -- All that the producer adds itself is recorded.
  for n in evidenceOf (under `reg) ++ Role.all.map (Family.of (under `reg) · ++ `L) do
    unless o.recorded.any (·.1 == n) do throwError "{n} isn't recorded"

-- **Without that number the check refuses**: the five skeletons, with Lean's own beside them, are left over.
run_cmd do
  let left := (← account 0).remainder
  unless left.all Cleap.Meta.skelRoot.isPrefixOf && Role.all.all (fun r =>
      left.contains (Cleap.Meta.skelRoot ++ under (Family.of `reg r))) do throwError "{left}"

-- **A record that is dropped is found.**
set_option cleap.test.dropRecord "Cleap.Tests.REP34Registration.reg.read" in
run_cmd do
  let o ← account 5
  unless o.remainder == #[under `reg.read] do throwError "{o.report}"

/-! ## Injected failures, and the retry -/

/-- info: rollback: command `produceFive`: the injected kernel failure at its checkpoint "queries" left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 249 declarations -/
#guard_msgs in
#e8_rollback command produceFive at "queries" in run_cmd produceFive `roll inText
/-- info: rollback: command `produceFive`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 249 declarations -/
#guard_msgs in
#e8_rollback command produceFive at "decl" in run_cmd produceFive `roll inText
/-- info: rollback: command `produceFive`: the injected kernel failure after its first bundle left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 249 declarations -/
#guard_msgs in
#e8_rollback command produceFive at "bundle" in run_cmd produceFive `roll inText
/-- info: rollback: command `produceFive`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 249 declarations -/
#guard_msgs in
#e8_rollback command produceFive in run_cmd produceFive `roll inText

/-! ## The last step refuses -/

/-- An inspector that looks at what stands there, and then refuses. -/
def refusing (seen : IO.Ref Nat) : Inspector := fun root _ five => do
  let env ← getEnv
  unless env.contains five && (evidenceOf root).all env.contains do throwError "too early"
  seen.modify (· + 1)
  return .error .otherTerm

run_cmd do
  let before ← exported
  let messages := (← get).messages
  let seen ← IO.mkRef 0
  let why ← try produceFive `roll inText (inspector := refusing seen); pure "" catch e => e.toMessageData.toString
  unless why.startsWith "inspector: " && (← seen.get) == 1 do throwError "another failure: {why}"
  let (declarations, entries) := gained before (← exported)
  unless declarations.isEmpty && entries.isEmpty do throwError "left behind: {declarations}, {entries.map (·.1)}"
  unless (← get).messages.toList.length == messages.toList.length do throwError "messages left behind"

-- **The retry**, for good, under the same names.
run_cmd produceFive `roll inText
run_cmd do
  let .ok () ← inspect (under `roll) inText (some (under `roll.five)) | throwError "refused"

-- A second run doesn't overwrite, and the first one's work stays.
/-- error: names: `Cleap.Tests.REP34Registration.roll.whole.L` already exists; the producer does not overwrite or reuse it -/
#guard_msgs in
run_cmd produceFive `roll inText
/-- One of the later names is taken: nothing is declared before that is seen. -/
def taken.five : Unit := ()
/-- error: names: `Cleap.Tests.REP34Registration.taken.five` already exists; the producer does not overwrite or reuse it -/
#guard_msgs in
run_cmd produceFive `taken inText
run_cmd if (← getEnv).contains (under `taken.whole.L) then throwError "left behind"

section Changed
/-- The fields of a pair change places, in this section alone. -/
local macro_rules
  | `(($a, $b)) => `(Prod.mk $b $a)
-- Lean gives the text another meaning here. The queries are declared before that is seen, and go again.
/-- error: meaning: Cleap.Tests.REP30Tools.Refusal.otherMeaning "the value `true`" -/
#guard_msgs in
run_cmd produceFive `turned "(true, false) <|> (true, true)"
run_cmd if (← getEnv).contains (under `turned.whole.L) then throwError "left behind"
end Changed

end Cleap.Tests.REP34Registration
