import Cleap.Tests.Sharing

/-!
# Cleap.Tests.Boundaries: application boundaries survive aliases (REVIEW-3Y-2D-T2 §2; D27)

`h` (from `Sharing`) is `fun _ => let y := coin; fun z => add y z`: its first lambda group has
one parameter, and applying it once chooses `y`. Every way of naming `h` must keep that
boundary: applying the name to `.zero` once and the result twice shares `y` (two answers),
while two full applications choose twice (four answers). The direct and local-alias versions
are Y1.7/Y1.8 and R2; here are a top-level alias and a forwarding function.
-/

namespace Cleap.Tests.Boundaries

open Cleap.Tests Cleap.Tests.Sharing

/-! ## B1: a top-level point-free alias -/

@[logic] def aliasH : N → N → N := h

@[logic] def sharedAlias : N × N :=
  let g := aliasH .zero
  (g .zero, g .zero)
#guard answersAre (sharedAlias.L 4 []) [(n 0, n 0), (n 1, n 1)]

@[logic] def separateAlias : N × N :=
  (aliasH .zero .zero, aliasH .zero .zero)
#guard answersAre (separateAlias.L 4 [])
  [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]

/-! ## B2: an alias of an alias -/

@[logic] def aliasH2 : N → N → N := aliasH

@[logic] def sharedAlias2 : N × N :=
  let g := aliasH2 .zero
  (g .zero, g .zero)
#guard answersAre (sharedAlias2.L 4 []) [(n 0, n 0), (n 1, n 1)]

/-! ## B3: a forwarding function

`forward f` returns `f` itself: its grouping is unknown, so the generator must not flatten
through `f`'s arrows. -/

@[logic] def forward (f : N → N → N) : N → N → N := f

@[logic] def sharedForward : N × N :=
  let g := forward h .zero
  (g .zero, g .zero)
#guard answersAre (sharedForward.L 4 []) [(n 0, n 0), (n 1, n 1)]

@[logic] def separateForward : N × N :=
  (forward h .zero .zero, forward h .zero .zero)
#guard answersAre (separateForward.L 4 [])
  [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]

/-! ## B4: a call of the whole first group as the body

`aliasH0 := h .zero` is `h` applied to its whole first group: the body is a call, and the
function it returns is the value of `aliasH0`, chosen once per use of `aliasH0`. -/

@[logic] def aliasH0 : N → N := h .zero

@[logic] def sharedH0 : N × N :=
  let g := aliasH0
  (g .zero, g .zero)
#guard answersAre (sharedH0.L 4 []) [(n 0, n 0), (n 1, n 1)]

/-! ## B5: the group arity each alias records -/

open Lean Elab Command in
/-- Prints the recorded first-group arity of a logic definition. -/
elab "#group_arity " id:ident : command => do
  let src ← Cleap.Meta.resolveLogicName id
  match Cleap.Meta.findIn Cleap.Meta.liftedFunExt (← getEnv) src with
  | some lf => logInfo m!"{src}: {lf.groupArity}"
  | none => throwError "no lifted function for {src}"

/-- info: LogicSkel.Cleap.Tests.Sharing.h: 1 -/
#guard_msgs in #group_arity h
/-- info: LogicSkel.Cleap.Tests.Boundaries.aliasH: 1 -/
#guard_msgs in #group_arity aliasH
/-- info: LogicSkel.Cleap.Tests.Boundaries.aliasH2: 1 -/
#guard_msgs in #group_arity aliasH2
/-- info: LogicSkel.Cleap.Tests.Boundaries.forward: 1 -/
#guard_msgs in #group_arity forward
/-- info: LogicSkel.Cleap.Tests.Boundaries.aliasH0: 0 -/
#guard_msgs in #group_arity aliasH0

end Cleap.Tests.Boundaries
