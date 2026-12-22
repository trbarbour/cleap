import Cleap.Tests.E13ProvA
import Cleap.Tests.E13SibB

/-!
# Cleap.Tests.E14UseAB: refused at the command that uses the lemma (step E14.3, T3)

doc/TASK-E14.md S3. Two modules derived `tw.toRef_rec`; this one imports both, runs no
`#provider_check`, and is refused at the first command that uses the lemma, a pairing or a declaration,
with the same message in the other import order (`Cleap.Tests.E14UseBA`). A command that doesn't use it
runs unchanged, and a refused one leaves nothing.
-/

open Cleap.Std (N)

namespace Cleap.Tests.E14UseAB

-- Competing providers in sight, not used: accepted.
@[logic] def qc : N := let x : N := free; Cleap.Tests.E13Base.tw x (N.succ x)
@[logic] def qd : N := let x : N := free; N.succ x
theorem unrelated : True := trivial

#guard_msgs (drop info) in
#logic_pairing_snd qd

/--
error: logic: `Cleap.Tests.E13Base.tw.toRef_rec` has more than one provider: registered as its provider in `Cleap.Tests.E13ProvA`; derived (declared and recorded) in `Cleap.Tests.E13ProvA`, `Cleap.Tests.E13SibB`. A derived lemma has one provider (step E13, S3): a module that needs it imports the provider instead of deriving it again. Refused here because `Cleap.Tests.E14UseAB.qc.toRef_eq` uses it
-/
#guard_msgs in
#logic_pairing_snd qc

/--
error: logic: `Cleap.Tests.E13Base.tw.toRef_rec` has more than one provider: registered as its provider in `Cleap.Tests.E13ProvA`; derived (declared and recorded) in `Cleap.Tests.E13ProvA`, `Cleap.Tests.E13SibB`. A derived lemma has one provider (step E13, S3): a module that needs it imports the provider instead of deriving it again. Refused here because `Cleap.Tests.E14UseAB.byHand` uses it
-/
#guard_msgs in
theorem byHand : True := (fun _ => trivial) @Cleap.Tests.E13Base.tw.toRef_rec

/-- info: ([true, false], [false, false]) -/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let has (n : Lean.Name) := env.contains (`Cleap.Tests.E14UseAB ++ n)
  Lean.logInfo m!"{([has `qd.snd, has `qc.snd], [has `qc.toRef_eq, has `byHand])}"

end Cleap.Tests.E14UseAB
