import Cleap.Tests.E13Base

/-!
# Cleap.Tests.E13SibB: a sibling that derives `tw.toRef_rec` again (step E13.2, T2)

doc/TASK-E13.md S3. Imports no module holding the lemma, so its pairing derives it here and records it
here: a competing provider, which a module importing both this and `Cleap.Tests.E13ProvA` refuses.
-/

open Cleap.Std (N)

namespace Cleap.Tests.E13SibB

@[logic] def qb : N := let x : N := free; Cleap.Tests.E13Base.tw x (N.succ x)

#guard_msgs (drop info) in
#logic_pairing_snd qb

end Cleap.Tests.E13SibB
