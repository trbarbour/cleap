import Cleap.Bridge.PairGenReg

/-!
# Cleap.Bridge.B6ConflictBase: a query whose slot two imports fill (step B6, Codex on PR 167)

`B6ConflictA` derives the claims of `b6c`; `B6ConflictB` registers a hand certification of it;
`B6ConflictAB` imports both and asks again: reuse is refused while the slot is in conflict.
-/

open Cleap.Tests (N)
open Cleap.Tests.N

namespace Cleap.Bridge.B6Conflict

@[logic] def b6c : N := let x : N := free; N.succ x

/--
info: Cleap.Bridge.B6Conflict.b6c.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.B6Conflict.b6c.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing b6c

end Cleap.Bridge.B6Conflict
