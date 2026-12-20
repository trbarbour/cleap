import Cleap.Tests.Sharing
open Cleap.Std (N)

/-!
# Cleap.Tests.Q16: does Lean beta-reduce or inline before the lifter reads a body? (Q16)

The lifter reads a skeleton's structural pre-definition, or its value when it is not
recursive, and the matchers' definitions (D8). `#logic_source` prints the first of these. In
every case below, Lean kept the source redexes and lets: `let` is kept as a non-dependent `let`
(printed `have`), and `(fun x => b) a` stays a redex, also inside `match` alternatives and in
pre-definitions of recursive functions.

The duplication found by the step 3x review came from the lifter itself: its helpers reduced
every head redex (`headBeta`) while unfolding matchers. `CaseTree.betaVarsWith` reduces only
redexes whose arguments are variables or constructors, and the regressions below would fail
otherwise (with a constant argument such as `coin`, the first one gave 0, 1, 1, 2).
-/

namespace Cleap.Tests.Q16

open Cleap.Tests Cleap.Tests.Sharing

set_option pp.funBinderTypes true

/--
info: LogicSkel.Cleap.Tests.Sharing.y1 :=
(fun (x : N) => LogicSkel.Cleap.Tests.Sharing.add x x) LogicSkel.Cleap.Tests.Sharing.coin
-/
#guard_msgs in #logic_source y1

/--
info: LogicSkel.Cleap.Tests.Sharing.y2 :=
have f := LogicSkel.Cleap.Tests.Sharing.add LogicSkel.Cleap.Tests.Sharing.coin;
(f N.zero, f N.zero)
-/
#guard_msgs in #logic_source y2

/--
info: LogicSkel.Cleap.Tests.Sharing.y6 :=
(fun (x : N) => N.zero.succ) Logic.failed
-/
#guard_msgs in #logic_source y6

/--
info: LogicSkel.Cleap.Tests.Sharing.h :=
fun (x : N) =>
  have y := LogicSkel.Cleap.Tests.Sharing.coin;
  fun (z : N) => LogicSkel.Cleap.Tests.Sharing.add y z
-/
#guard_msgs in #logic_source h

/-! A redex and a `let` inside `match` alternatives, in a recursive definition. -/

@[logic] def rec1 : N → N
  | .zero => (fun y => add y y) coin
  | .succ k => let z := (fun y => add y y) coin; add (rec1 k) z

/--
info: LogicSkel.Cleap.Tests.Q16.rec1 :=
fun (x : N) =>
  match x with
  | N.zero => (fun (y : N) => LogicSkel.Cleap.Tests.Sharing.add y y) LogicSkel.Cleap.Tests.Sharing.coin
  | k.succ =>
    let z := (fun (y : N) => LogicSkel.Cleap.Tests.Sharing.add y y) LogicSkel.Cleap.Tests.Sharing.coin;
    LogicSkel.Cleap.Tests.Sharing.add (LogicSkel.Cleap.Tests.Q16.rec1 k) z
-/
#guard_msgs in #logic_source rec1

#guard answersAre (rec1.L 4 [] (Cleap.Lifted.embed (n 0))) [n 0, n 2]
-- Two sites: the coin of `rec1 0` and the coin of `z`.
#guard answersAre (rec1.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2, n 2, n 4]

/-! An expression discriminant is evaluated once, also when a pattern binds it whole. -/

@[logic] def disc1 : N := let c := coin; match c with
  | .zero => add c c
  | .succ _ => add c c
#guard answersAre (disc1.L 4 []) [n 0, n 2]

@[logic] def disc2 : N × N := match coin with
  | m => (m, m)
#guard answersAre (disc2.L 4 []) [(n 0, n 0), (n 1, n 1)]

end Cleap.Tests.Q16
