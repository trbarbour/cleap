import Cleap.Tests.Rigid

/-!
# Cleap.Tests.Precondition: checked preconditions of tier 2 callees (TASK-E1, E1.5, test T6)

A tier 2 callee whose last argument is a proof of a decidable proposition about its one or two
value arguments is emitted as `KicsLean.rigidDec` or `rigidDec2` (`Cleap/Meta/Lift.lean`,
`liftRigid`): the arguments are made known, the proposition is decided on each ground
alternative, and a false one is `fail` for that alternative only. The source proof is erased
(D21).

A logic definition can't prove anything about a nondeterministic value, because its
placeholders are opaque (`Cleap/Placeholders.lean`). So the request to check a precondition is
written with Lean's own dependent `if` (decision K8′, which revises K8 of the brief):

    if h : p x then f x h else failed

A call with a proof argument (K8's literal form) is also accepted; it can only be written where
the proof exists, such as on ground arguments.

* T6a: the positive ground call, in both forms, equals the embedded result, by `rfl`.
* T6b: a negative call is `fail`: no answer, exhaustive.
* T6c: under a shared choice holding a good and a bad divisor, only the bad branch fails.
* T6d: fuel 0 gives `narrowingCut` and is not exhaustive.
* T6e: the same for `Nat.sub` with `b ≤ a` (`rigidDec2` with a precondition on both arguments).
* T6f: the emitted term is the generic reading of `if h :` (`known`, then decide), by `rfl`.
* T6g: refusals, each with its message.
-/

namespace Cleap.Tests.Precondition

open Cleap.Tests
open Cleap.Tests.Rigid (toNat)

/-- Division by a positive divisor (the precondition is on the second argument only). -/
def divP (a b : N) (_h : 0 < toNat b) : N := n (toNat a / toNat b)

/-- Truncation-free subtraction: the precondition is on both arguments. -/
def subP (a b : N) (_h : toNat b ≤ toNat a) : N := n (toNat a - toNat b)

/-- A one-argument callee: the predecessor of a positive number. -/
def predP (a : N) (_h : 0 < toNat a) : N := n (toNat a - 1)

@[logic] def two : N := .succ (.succ .zero)
@[logic] def zero : N := .zero

/-- Search: the values found and whether the round is exhaustive. -/
def run (P : KicsLean.Program N.L) (k : Nat) : List (Option N) × Bool :=
  let r := KicsLean.searchAt P k
  (Constraints.values r, r.flags.exhaustive)

/-- A query that takes no supply, as a program. -/
def prog (q : Nat → N.L) : KicsLean.Program N.L := fun k _ => q k

/-! ## T6a: positive ground calls -/

/-- K8's literal form: a proof on ground arguments. -/
@[logic] def d62 : N := divP (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ .zero)) (by decide)

/-- The `if h :` form on local variables. -/
@[logic] def d62i : N :=
  let a : N := .succ (.succ (.succ (.succ .zero)))
  let b : N := .succ (.succ .zero)
  if h : 0 < toNat b then divP a b h else failed

#guard run (prog d62.L) 4 = ([some (n 2)], true)
#guard run (prog d62i.L) 4 = ([some (n 2)], true)

/-- The positive ground call equals the embedded result, at every fuel. -/
theorem d62_embed (k : Nat) :
    (d62.L k : N.L) = KicsLean.embed (divP (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ .zero)) (by decide)) := by
  cases k <;> rfl

theorem d62i_embed (k : Nat) :
    (d62i.L k : N.L) = KicsLean.embed (divP (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ .zero)) (by decide)) := by
  cases k <;> rfl

/-- info: 'Cleap.Tests.Precondition.d62_embed' does not depend on any axioms -/
#guard_msgs in #print axioms d62_embed

/-! ## T6b: negative calls fail -/

@[logic] def d60 : N :=
  let a := Rigid.six
  let b := zero
  if h : 0 < toNat b then divP a b h else failed

#guard run (prog d60.L) 4 = ([], true)

theorem d60_fail (k : Nat) : (d60.L k : N.L) = KicsLean.NonDet.fail := by
  cases k <;> rfl

/-! ## T6c: a shared choice; only the bad branch fails -/

/-- `Rigid.coin` is 0 or 1: the divisor 0 fails, the divisor 1 gives 6. -/
@[logic] def dCoin : N :=
  let c := Rigid.coin
  if h : 0 < toNat c then divP Rigid.six c h else failed

#guard run dCoin.L 4 = ([some (n 6)], true)
#guard (List.range 5).all fun k => k = 0 || run dCoin.L k = ([some (n 6)], true)

/-- One choice, two uses: the condition and the call see the same Rigid.coin. With `c + 1` as the
dividend the good branch is `2 / 1`. -/
@[logic] def dShared : N :=
  let c := Rigid.coin
  if h : 0 < toNat c then divP (.succ c) c h else failed

#guard run dShared.L 4 = ([some (n 2)], true)

/-! ## T6d: fuel 0 -/

-- A choice needs no fuel to be made known: `dCoin` is exhaustive even at fuel 0. A free
-- argument does: at fuel 0 its hole can't be narrowed, so the round has no answer and a cut.
#guard run dCoin.L 0 = ([some (n 6)], true)
-- `pFree`, below in T6e, is the fuel 0 case with a cut.

/-! ## T6e: `Nat.sub` with `b ≤ a` -/

/-- `3 - Rigid.coin`: both branches are good. -/
@[logic] def s3c : N :=
  let a := Rigid.four
  let b := Rigid.coin
  if h : toNat b ≤ toNat a then subP a b h else failed

#guard run s3c.L 4 = ([some (n 4), some (n 3)], true)

/-- `Rigid.coin - 1`: the branch 0 fails, the branch 1 gives 0. -/
@[logic] def sc1 : N :=
  let a := Rigid.coin
  let b : N := .succ .zero
  if h : toNat b ≤ toNat a then subP a b h else failed

#guard run sc1.L 4 = ([some (n 0)], true)

/-- `predP Rigid.coin` through `rigidDec`. -/
@[logic] def pc : N :=
  let a := Rigid.coin
  if h : 0 < toNat a then predP a h else failed

#guard run pc.L 4 = ([some (n 0)], true)

/-- On a free argument, `predP` finds every predecessor below the fuel, never exhaustively. -/
@[logic] def pFree : N :=
  let a : N := free
  if h : 0 < toNat a then predP a h else failed

#guard (List.range 5).all fun k =>
  let r := KicsLean.searchAt pFree.L k
  r.answers.length = k - 1 && r.flags.narrowingCut

-- T6d: fuel 0 on a free argument: no answer, a narrowing cut, not exhaustive.
#guard
  let r := KicsLean.searchAt pFree.L 0
  r.answers.isEmpty && r.flags.narrowingCut && !r.flags.exhaustive

/-! ## T6f: the emitted term is the generic reading of `if h :`

`rigidDec f n x` is `known n x (fun a => if h : p a then embed (f a h) else fail)`: the
argument is made known, then the condition is decided on the ground value. -/

theorem dCoin_generic (k : Nat) (s : KicsLean.Supply) :
    dCoin.L k s =
      KicsLean.known k (Rigid.six.L k : N.L) (fun (a : N) =>
        KicsLean.known k (Rigid.coin.L k (Cleap.Supply.site 0 s) : N.L) (fun (c : N) =>
          if h : 0 < toNat c then KicsLean.embed (divP a c h) else KicsLean.NonDet.fail)) :=
  rfl

/-- info: 'Cleap.Tests.Precondition.dCoin_generic' does not depend on any axioms -/
#guard_msgs in #print axioms dCoin_generic

/-! ## Evidence: with E1.1's `rigidDec_mono'`, the queries with a supply get `R`

`d62` and `d62i` take no supply and get no `R`; that is the generator's rule for such
queries, not something about preconditions. -/

example : KicsLean.Refining N.L := dCoin.R
example : KicsLean.Refining N.L := dShared.R
example : KicsLean.Refining N.L := pFree.R
#guard (dCoin.R.search 8).flags.exhaustive
#guard !(pFree.R.search 8).flags.exhaustive

/-! ## T6g: refusals -/

/-- A precondition that is not the callee's last argument. -/
def divFirst (a : N) (_h : 0 < toNat a) (b : N) : N := n (toNat b / toNat a)

/--
error: logic: `Cleap.Tests.Precondition.divFirst` is called rigidly (tier 2), but it takes a proof argument that is not its last argument (a precondition must be the last argument, TASK-E1 E1.5)
-/
#guard_msgs in
@[logic] def useFirst : N := divFirst (.succ .zero) (by decide) .zero

/-- A precondition over three value arguments. -/
def sub3 (a b c : N) (_h : toNat b + toNat c ≤ toNat a) : N := n (toNat a - toNat b - toNat c)

/--
error: logic: `Cleap.Tests.Precondition.sub3` is called rigidly (tier 2), but its precondition is over 3 value arguments (`rigidDec` and `rigidDec2` take one or two)
-/
#guard_msgs in
@[logic] def use3 : N := sub3 (.succ .zero) .zero .zero (by decide)

-- A result type that depends on the proof.
/-- A type indexed by a proof. -/
def Res {p : Prop} (_ : p) : Type := N

def dep (a : N) (h : 0 < toNat a) : Res h := a

/--
error: logic: `Cleap.Tests.Precondition.dep` is called rigidly (tier 2), but its result type depends on its proof argument
-/
#guard_msgs in
@[logic] def useDep : N := dep (.succ .zero) (by decide)

/-- An undecidable precondition. -/
def predEx (a : N) (_h : ∃ k, toNat a = k + 1) : N := n (toNat a - 1)

/--
error: logic: `Cleap.Tests.Precondition.predEx` is called rigidly (tier 2), but its precondition is not decidable: no `Decidable` instance for
  ∃ k, toNat a = k + 1
-/
#guard_msgs in
@[logic] def useEx : N := predEx (.succ .zero) ⟨0, rfl⟩

-- With `Classical` open, `if h :` on that precondition elaborates with the noncomputable
-- `Classical.propDecidable`, and generated code would find the same: refused (K9).
/--
error: logic: `Cleap.Tests.Precondition.predEx` is called rigidly (tier 2), but the `Decidable` instance of its precondition is noncomputable (`Classical.propDecidable`):
  propDecidable (∃ k, toNat a = k + 1)
-/
#guard_msgs in
open Classical in
@[logic] def useExC : N :=
  let a := Rigid.coin
  if h : ∃ k, toNat a = k + 1 then predEx a h else failed

/-- A precondition whose only instance is noncomputable. -/
def Pos (a : N) : Prop := 0 < toNat a

noncomputable instance (a : N) : Decidable (Pos a) := Classical.propDecidable _

def predPos (a : N) (_h : Pos a) : N := n (toNat a - 1)

/--
error: logic: `Cleap.Tests.Precondition.predPos` is called rigidly (tier 2), but the `Decidable` instance of its precondition is noncomputable (`Cleap.Tests.Precondition.instDecidablePos`):
  instDecidablePos a
-/
#guard_msgs in
@[logic] def usePos : N := predPos (.succ .zero) (by unfold Pos; decide)

-- A then branch whose proof is not `h` itself, such as `Nat.lt_of_succ_lt h` for a stronger
-- condition, is refused (a recorded limit of K8′). A condition that is not the callee's
-- precondition up to definitional equality can't reach the lifter: the then branch would not
-- type-check; `liftRigid` still checks it, as an assertion.
/--
error: logic: `if h : … then … else …` is supported only as a checked precondition, `if h : p x then f x h else failed` with `f` called rigidly (TASK-E1 E1.5), but its then branch doesn't pass `h` as the last argument of `Cleap.Tests.Precondition.divP`
-/
#guard_msgs in
@[logic] def useStronger : N :=
  let b := Rigid.coin
  if h : 1 < toNat b then divP Rigid.six b (Nat.lt_of_succ_lt h) else failed

-- A condition on an expression rather than a local variable: the condition and the call
-- would each evaluate it.
/--
error: logic: `Cleap.Tests.Precondition.predP` is called rigidly (tier 2), but the condition of `if h :` is about the argument
  LogicSkel.Cleap.Tests.Rigid.coin
which is not a local variable: bind it with `let` first, so the condition and the call see one value
-/
#guard_msgs in
@[logic] def useExpr : N :=
  if h : 0 < toNat Rigid.coin then predP Rigid.coin h else failed

-- An `if h :` whose else branch is not `failed`.
/--
error: logic: `if h : … then … else …` is supported only as a checked precondition, `if h : p x then f x h else failed` with `f` called rigidly (TASK-E1 E1.5), but its else branch is not `failed` (a general `if h :` is not supported yet)
-/
#guard_msgs in
@[logic] def useElse : N :=
  let a := Rigid.coin
  if h : 0 < toNat a then predP a h else .zero

-- An `if h :` whose then branch is not a call taking `h` last.
/--
error: logic: `if h : … then … else …` is supported only as a checked precondition, `if h : p x then f x h else failed` with `f` called rigidly (TASK-E1 E1.5), but its then branch is not a call of a named function
-/
#guard_msgs in
@[logic] def useThen : N :=
  let a := Rigid.coin
  if _h : 0 < toNat a then a else failed

-- A callee with a precondition applied to fewer than all of its arguments.
/--
error: logic: `Cleap.Tests.Precondition.predP` is called rigidly (tier 2), but it has a precondition, and a call of it must give every argument
-/
#guard_msgs in
@[logic] def usePartial : N :=
  let f := predP (.succ .zero)
  f (by decide)

end Cleap.Tests.Precondition
