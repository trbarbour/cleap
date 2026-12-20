import Cleap.Bridge.Extract
import Cleap.Bridge.CheckedOps
import Cleap.Tests.Constraints
import Cleap.Source.Recursion

/-!
# Cleap.Bridge.ExtractRecTests: the reader on recursion and checked conditionals (V2.4, T4, T5)

* **T4.** `source%` reads a call of a structural recursion on a number as `recNat`, and a
  checked conditional with a registered operation (`CheckedOp`) as `checked`; the results are
  N3's hand-written terms, by `rfl`. `sumTo` and `2 − 1` are read on closed copies with the
  literals inlined: `twoMinusOne` calls a non-recursive definition, outside the fragment. Since
  K2's H13 `sumTo` itself is read open in its parameter (`Cleap.Bridge.SumToOpen.sumTo_source`);
  a recursion such as `twice` is still read only at its calls (`twice_refused`).
* **T5.** A plain recursion that the lifter calls rigidly, a recursion with two recursive calls, a recursion on two numbers at once (a pair of
  arguments: the `match` decides on a fixed parameter), a recursion whose single scrutinee is a
  pair (refused at `@[logic]`, step K2), a checked conditional over one variable and an
  unregistered one are refused, with pinned messages.
-/

namespace Cleap.Bridge.ExtractRecTests

open Cleap.Std (N)
open Cleap.Tests (n)
open Cleap.Source (Tm Val)

/-! ## T4: recursion -/

/-- `sumTo` at target 2, the literal inlined. -/
@[logic] def sumTwoLit : N :=
  let x : N := free
  let y : N := free
  (Cleap.Tests.Constraints.add x y =:= .succ (.succ .zero)) &> x

theorem t4_sumTo : source% sumTwoLit = Cleap.Source.Recursion.sumToT (Val.ofNat 2) := rfl

/-- Arguments that are not variables are bound once, by `let` (D27). -/
@[logic] def addLit : N := Cleap.Tests.Constraints.add (.succ .zero) (.succ .zero)

theorem t4_addLit : source% addLit =
    (.let_ (.succ .nzero) (.let_ (.succ .nzero) (Tm.add (.var (.there .here)) (.var .here))) :
      Tm [] .nat) := rfl

/-- A step that adds two. -/
@[logic] def twice : N → N
  | .zero => .zero
  | .succ p => .succ (.succ (twice p))

@[logic] def twiceQ : N := let x : N := free; twice x

/-! A recursion is read only at its calls, not open on its own (after K2, H13). -/
/-- error: source%: `Cleap.Bridge.ExtractRecTests.twice` is recursive; a recursion is read at its calls (as `recNat`), not on its own -/
#guard_msgs in
example : Unit := (fun _ => ()) (source% twice)

theorem t4_twice : source% twiceQ =
    (.let_ .free (.recNat (.var .here) .nzero (.succ (.succ (.var .here)))) : Tm [] .nat) := rfl

/-! ## T4: checked conditionals, in both callee argument orders -/

theorem t4_afbf : source% Cleap.Tests.Precondition.aFreeBFails = Cleap.Source.Checked.afbfT := rfl

theorem t4_afbF : source% Cleap.Bridge.CheckedPaired.afbF = Cleap.Source.Checked.afbfT := rfl

/-- `2 − 1`, the literal inlined. -/
@[logic] def twoMinusOneLit : N :=
  let a : N := .succ (.succ .zero)
  let b : N := .succ .zero
  if h : Cleap.Tests.Rigid.toNat b ≤ Cleap.Tests.Rigid.toNat a then
    Cleap.Tests.Precondition.subP a b h else failed

theorem t4_twoMinusOne : source% twoMinusOneLit = Cleap.Source.Checked.twoMinusOneT := rfl

/-! ## T5: refusals -/

/-- Two recursive calls. -/
@[logic] def two2 : N → N
  | .zero => .zero
  | .succ p => (two2 p <|> two2 p)

@[logic] def two2Q : N := let x : N := free; two2 x

/--
error: source%: a recursion with 2 recursive calls is not in the fragment (exactly one)
-/
#guard_msgs in
example : Tm [] .nat := source% two2Q

/-- Recursion on two numbers at once. -/
@[logic] def both : N → N → N
  | .succ a, .succ b => both a b
  | _, _ => .zero

@[logic] def bothQ : N := let x : N := free; both x x

/--
error: source%: the recursion's `match` must decide on its recursive parameter alone (a fixed parameter is matched)
  match x✝¹, x with
  | a.succ, b.succ => LogicSkel.Cleap.Bridge.ExtractRecTests.both a b
  | x, x_1 => N.zero
-/
#guard_msgs in
example : Tm [] .nat := source% bothQ

/-! **Recursion whose single scrutinee is a pair** (step K2, Y6). Lean has no structural
recursion on a pair, which is not a recursive type: it accepts `pairRec` by well-founded
recursion, and `@[logic]` refuses it before `source%` could read it, so the reader's own check
(a recursion on a parameter that is not a number) is not reached. -/

/--
error: logic: `Cleap.Bridge.ExtractRecTests.pairRec` is not structurally recursive; a logic definition must be (L3, D3)
-/
#guard_msgs in
@[logic] def pairRec : N × N → N
  | (.zero, b) => b
  | (.succ a, b) => pairRec (a, b)

/-- One variable twice. -/
@[logic] def sameVar : N :=
  let a : N := free
  if h : Cleap.Tests.Rigid.toNat a ≤ Cleap.Tests.Rigid.toNat a then
    Cleap.Tests.Precondition.subP a a h else failed

/--
error: source%: a checked conditional must read exactly two distinct variables, not 1
  if h : Tests.Rigid.toNat a ≤ Tests.Rigid.toNat a then Tests.Precondition.subP a a h else Logic.failed
-/
#guard_msgs in
example : Tm [] .nat := source% sameVar

/-- A callee with no registered operation. -/
def addR (a b : N) (_h : Cleap.Tests.Rigid.toNat b ≤ Cleap.Tests.Rigid.toNat a) : N :=
  n (Cleap.Tests.Rigid.toNat a + Cleap.Tests.Rigid.toNat b)

@[logic] def unreg : N :=
  let a : N := free
  let b : N := free
  if h : Cleap.Tests.Rigid.toNat b ≤ Cleap.Tests.Rigid.toNat a then addR a b h else failed

/--
error: source%: no registered checked operation (`CheckedOp`) for this conditional
  if h : Tests.Rigid.toNat b ≤ Tests.Rigid.toNat a then addR a b h else Logic.failed
-/
#guard_msgs in
example : Tm [] .nat := source% unreg

/-- A plain structural recursion, which the lifter calls rigidly (its arguments ground first):
not read as `recNat`, whose zero branch would ignore the failed second argument (Codex on PR 93). -/
def plainF : N → N → N
  | .zero, _ => .zero
  | .succ p, b => plainF p b

@[logic] def callsPlain : N := let a : N := N.zero; let b : N := failed; plainF a b

/--
error: source%: `Cleap.Bridge.ExtractRecTests.plainF` is called rigidly (it has no narrowing lift); only a `@[logic]` recursion is read as `recNat`
-/
#guard_msgs in
example : Tm [] .nat := source% callsPlain

end Cleap.Bridge.ExtractRecTests
