import Cleap.Tests.Sharing
open Cleap.Std (N)

/-!
# Cleap.Tests.Q16: does Lean beta-reduce or inline before the lifter reads a body? (Q16)

The lifter reads a skeleton's structural pre-definition, or its value when it is not
recursive, and the matchers' definitions (D8). `#logic_source` prints the first of these. In
every case of the first part, Lean kept the source redexes and lets: `let` is kept as a non-dependent `let`
(printed `have`), and `(fun x => b) a` stays a redex, also inside `match` alternatives and in
pre-definitions of recursive functions.

The duplication found by the step 3x review came from the lifter itself: its helpers reduced
every head redex (`headBeta`) while unfolding matchers. `CaseTree.betaVarsWith` reduces only
redexes whose arguments are variables or constructors, and the regressions below would fail
otherwise (with a constant argument such as `coin`, the first one gave 0, 1, 1, 2).

There is one case that Lean does reduce, found on 22 December: a redex whose arguments are all calls
of the definitions being declared, a recursive call among them. `Cleap.Meta.Surface` prevents it
("Redexes over a recursive call"); the last part tests that.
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

/-! ## A redex over a recursive call

Each program doubles one shared recursive call, so at `1` it answers 0 and 2. Reduced, it would call
twice and answer 0, 1, 1, 2, as `twoCalls` rightly does. -/

@[logic] def viaRedex : N → N
  | .zero => coin
  | .succ k => (fun r => add r r) (viaRedex k)

/--
info: LogicSkel.Cleap.Tests.Q16.viaRedex :=
fun (x : N) =>
  match x with
  | N.zero => LogicSkel.Cleap.Tests.Sharing.coin
  | k.succ => (fun (r : N) => LogicSkel.Cleap.Tests.Sharing.add r r) (LogicSkel.Cleap.Tests.Q16.viaRedex k)
-/
#guard_msgs in #logic_source viaRedex
#guard answersAre (viaRedex.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]

@[logic] def viaLet : N → N
  | .zero => coin
  | .succ k => let r := viaLet k; add r r
#guard answersAre (viaLet.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]

@[logic] def twoCalls : N → N
  | .zero => coin
  | .succ k => (fun r s => add r s) (twoCalls k) (twoCalls k)
#guard answersAre (twoCalls.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 1, n 1, n 2]

/-- A redex in a redex, each over its own call: the inner one is shared, the outer one unused. -/
@[logic] def nested : N → N
  | .zero => coin
  | .succ k => (fun _ => (fun s => add s s) (nested k)) (nested k)
#guard answersAre (nested.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]

/-- An unused argument is not demanded, whether its call would fail or not. -/
@[logic] def unused : N → N
  | .zero => failed
  | .succ k => (fun _ => N.zero) (unused k)
#guard answersAre (unused.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0]

/-- The call written by a pipe, by a tactic, and with a function parameter. -/
@[logic] def piped : N → N
  | .zero => coin
  | .succ k => (fun r => add r r) <| k |> piped
#guard answersAre (piped.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]
@[logic] def byTactic : N → N
  | .zero => coin
  | .succ k => (fun r => add r r) (by exact byTactic k)
#guard answersAre (byTactic.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]
@[logic] def withFun (f : N → N) : N → N
  | .zero => f coin
  | .succ k => (fun r => add r r) (withFun f k)
@[logic] def withSucc : N → N := fun x => withFun .succ x
#guard answersAre (withSucc.L 5 [] (Cleap.Lifted.embed (n 1))) [n 2, n 4]

/-! Mutual definitions: every call of a member counts, recursive or not. -/

mutual
@[logic] def even2 : N → N
  | .zero => coin
  | .succ k => (fun r => add r r) (odd2 k)
@[logic] def odd2 : N → N
  | .zero => coin
  | .succ k => (fun r => add r r) (even2 k)
end
#guard answersAre (even2.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]
#guard answersAre (odd2.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]

mutual
@[logic] def base : N := coin
@[logic] def onBase : N := (fun r => add r r) base
end
#guard answersAre (onBase.L 4 []) [n 0, n 2]

/-! A spelling that the elaborator itself leaves unmarked: Lean reduces it before the logic surface
reads the definition, so it is refused, and accepted with a `let`. -/

end Cleap.Tests.Q16

namespace Cleap.Std.N
open Cleap.Tests Cleap.Tests.Sharing

/--
error: logic: Lean reduces this application of a written function to a recursive call, which would lose the sharing of the call's value (D27). Write the call as `f x`, or bind it with `let`
-/
#guard_msgs in
@[logic] def q16Pipe : N → N
  | .zero => coin
  | .succ k => (fun r => add r r) (k |>.q16Pipe)

@[logic] def q16PipeLet : N → N
  | .zero => coin
  | .succ k => let r := k |>.q16PipeLet; add r r
#guard answersAre (q16PipeLet.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]

end Cleap.Std.N

namespace Cleap.Tests.Q16
open Lean Cleap.Meta

/-! The comparison behind the marks, on a definition that is right: the body as declared passes, and
the body that Lean would have declared without the marks is refused. -/

run_cmd Elab.Command.liftCoreM do
  let skel := `LogicSkel.Cleap.Tests.Q16.viaRedex
  let some info := Elab.Structural.eqnInfoExt.find? (← getEnv) skel | throwError "no source"
  checkDeclared `Cleap.Tests.Q16.viaRedex skel info.value
  checkDeclared `Cleap.Tests.Q16.viaRedex skel (← markRecArgs #[skel] .missing info.value)
  let reduced ← Core.transform info.value fun e =>
    return if e.isApp && e.getAppFn.isLambda then .visit e.headBeta else .continue
  let refused ← try checkDeclared `Cleap.Tests.Q16.viaRedex skel reduced; pure false catch _ => pure true
  unless refused do throwError "a reduced body was accepted"

end Cleap.Tests.Q16
