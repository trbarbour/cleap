import Cleap.Bridge.M159Confirm

/-!
# Cleap.Bridge.M165Limits: the choice of a check, apart from the check that it chooses (step M165, an experiment)

doc/TASK-LEAN-AFTER-1258.md M165; doc/reports/REPORT-M165.md. Step M159's `#m159_picked` looks at the evidence first, and then has the kernel run the packed check or today's. Here the two parts can be taken apart, so that the look alone can be measured.

* `ruledCheck` looks and then always runs today's check, or also packs where the look says so. `#m165_selected` always runs today's check.
* **The look makes objects, and they count as heartbeats of the command**: some hundred for 100 to 300 numbers. So evidence that today's command accepts at its limit with nothing to spare stops when the look comes before the same check. `uncounted` gives them back. `#m165_uncounted` is `#m159_picked` with it.
-/

namespace Cleap.Bridge.M165Limits

open Lean Meta Elab
open Cleap.Bridge.GraphGen (atomically)
open Cleap.Bridge.M159Confirm (Check packedCheck plainCheck runWith packs)

/-- A look at the evidence before it is checked. -/
abbrev Look := Expr → BaseIO Bool

/-- The rule of step M159, as `#m159_picked` applies it. Never inlined: the rule is pure, and the compiler could otherwise work it out before or after the count is read. -/
@[noinline] def counted : Look := fun w => return packs w

/-- The same rule, whose objects aren't counted as heartbeats. It passes over the evidence once, so the work stays bounded without the count. -/
@[noinline] def uncounted : Look := fun w => do
  let before ← IO.getNumHeartbeats
  let packed ← counted w
  IO.setNumHeartbeats before
  return packed

/-- Looks at the evidence. Then packs where the look says so and `pack` allows it. The result of the look decides nothing else, and it can't make the theorem another one. -/
def ruledCheck (look : Look) (pack : Bool) : Check := fun r w => do
  let packed ← look w
  if packed && pack then packedCheck r w else plainCheck r w

def selectedCmd : Name := .mkSimple "#m165_selected"

/-- `#m165_selected ans [by w] as name`: `#logic_neg_confirm`, with step M159's look at the evidence, whose result isn't used. Experimental (step M165). -/
syntax (name := m165Selected) "#m165_selected " term:max (&" by " term:max)? " as " ident : command

@[command_elab m165Selected]
def elabM165Selected : Command.CommandElab := fun stx =>
  atomically (runWith selectedCmd (ruledCheck counted false) ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

def uncountedCmd : Name := .mkSimple "#m165_uncounted"

/-- `#m165_uncounted ans [by w] as name`: `#m159_picked`, where the look isn't counted as heartbeats. Experimental (step M165). -/
syntax (name := m165Uncounted) "#m165_uncounted " term:max (&" by " term:max)? " as " ident : command

@[command_elab m165Uncounted]
def elabM165Uncounted : Command.CommandElab := fun stx =>
  atomically (runWith uncountedCmd (ruledCheck uncounted true) ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

end Cleap.Bridge.M165Limits
