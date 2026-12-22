import Cleap.Bridge.V20Arrows

/-!
# Cleap.Bridge.V21Arrows: a returned parameter's arrows are the parameter's (step V21.5, W9)

doc/TASK-V21.md W9. `forward f := f` returns its parameter. A site a caller hands to what `forward`
returns, at arrow `j` (`Callee.value ⟨.ret "forward.L", j⟩`), is handed to the argument the caller
passed for `f`, at arrow `j`. Since step V21.5 the validator's reader accepts such a return
(`Cleap.Meta.PairGen.retCheck`), so the caller has a record. This module connects it to step
V20.3's instantiation: `throughParam` renames one use from the returned function to the parameter,
and `instUseA_throughParam` says that the renamed use instantiates by the argument's arrow `j`.

The renaming is of one use, not of a callee: `ret c` names the callee, not the call, and two calls
of `forward` may pass two arguments.
-/

namespace Cleap.Bridge.V21Arrows

open Cleap.Bridge.Regions Cleap.Bridge.V20Arrows

/-- The arrow of the function `c` returns that a use is handed to, if it is one. -/
def retArrow (c : String) : UseKind → Option Nat
  | .delegate (.value ⟨.ret c', j⟩) => if decide (c' = c) then some j else none
  | _ => none

/-- A use of what `c` returns, as a use of the parameter `k` that `c` returns. -/
def throughParam (c k : String) (u : Use) : Use :=
  match retArrow c u.kind with
  | some j => toArrow u k j
  | none => u

/-- **W9.** A use of a returned parameter instantiates by the argument's own arrow. -/
theorem instUseA_throughParam {env : ArrowEnv} {c k : String} {u : Use} {j : Nat}
    (h : retArrow c u.kind = some j) :
    instUseA env (throughParam c k u) = armStep env (toArrow u k j) k j := by
  simp only [throughParam, h]
  exact instUseA_param (paramArrow_toArrow u k j)

/-- A use of anything else is unchanged. -/
theorem throughParam_other {c k : String} {u : Use} (h : retArrow c u.kind = none) :
    throughParam c k u = u := by simp only [throughParam, h]

end Cleap.Bridge.V21Arrows
