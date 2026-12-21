import Cleap.Tests.E13ProvA
import Cleap.Tests.E13SibB

/-!
# Cleap.Tests.E13JointAB: competing providers refused, the provider imported first (step E13.2, T2)

doc/TASK-E13.md S3, S4. `#provider_check` refuses `tw.toRef_rec`, naming the provider and both
modules that derived it, with the same message in the other import order (`Cleap.Tests.E13JointBA`).
After the refusal the provider's registration and its record are where they were (S4).
-/

/--
error: logic: `Cleap.Tests.E13Base.tw.toRef_rec` has more than one provider: registered as its provider in `Cleap.Tests.E13ProvA`; derived (declared and recorded) in `Cleap.Tests.E13ProvA`, `Cleap.Tests.E13SibB`. A derived lemma has one provider (step E13, S3): a module that needs it imports the provider instead of deriving it again
-/
#guard_msgs in
#provider_check

/-- info: [Cleap.Tests.E13ProvA] -/
#guard_msgs in
run_meta Lean.logInfo m!"{Cleap.Meta.Provider.providersOf (← Lean.getEnv) `Cleap.Tests.E13Base.tw.toRef_rec}"

/-- info: true -/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let some i := env.header.moduleNames.idxOf? `Cleap.Tests.E13ProvA | throwError "not imported"
  Lean.logInfo m!"{(Cleap.Meta.generatedProofExt.getModuleEntries env i).contains `Cleap.Tests.E13Base.tw.toRef_rec}"
