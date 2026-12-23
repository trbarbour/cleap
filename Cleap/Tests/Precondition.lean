import Cleap.Tests.Rigid
import Cleap.Meta.Capability
open Cleap.Std (N)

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

/-! ## T6f: the emitted term is the condition-first reading of `if h :` (D35)

The condition of `dCoin` mentions only the divisor `c`, so `c` is made known first, the
condition is decided on each ground value, and only where it holds is the dividend made known
(`KicsLean.rigidCond2b`). PR 47 emitted the strict `rigidDec2`, which made the dividend known
first (TASK-E2, P7: changed for D35). -/

theorem dCoin_generic (k : Nat) (s : KicsLean.Supply) :
    dCoin.L k s =
      KicsLean.known k (Rigid.coin.L k (Cleap.Supply.site 0 s) : N.L) (fun (c : N) =>
        if h : 0 < toNat c then
          KicsLean.known k (Rigid.six.L k : N.L) (fun (a : N) => KicsLean.embed (divP a c h))
        else KicsLean.NonDet.fail) :=
  rfl

/-- info: 'Cleap.Tests.Precondition.dCoin_generic' does not depend on any axioms -/
#guard_msgs in #print axioms dCoin_generic

/-! ## TASK-E2: the condition is tested first (D35)

P1–P6 and P8 of `doc/TASK-E2.md`. `zeroDivisor` and `hiddenDemand` are the counterexamples of
`doc/REVIEW-39-53.md` §1, run against PR 47. -/

/-- P1: the condition is on the divisor `zero`, so the free dividend is never inspected. -/
@[logic] def zeroDivisor : N :=
  let a : N := free
  let b := zero
  if h : 0 < toNat b then divP a b h else failed

-- Exhaustive and empty at every fuel (PR 47: `([], false)` with a narrowing cut).
#guard [0, 1, 4].all fun k => run zeroDivisor.L k = ([], true)

/-- P2's tier 2 function: it ignores its second argument, but logic code calls it strictly. -/
def keep (b _ignored : N) : N := b

/--
error: logic: `Cleap.Tests.Precondition.predP` is called rigidly (tier 2), but the condition of `if h :`
  0 < toNat (keep b Logic.failed)
is not its precondition at these arguments
  0 < toNat b
before unfolding (D35): its subterm
  keep b Logic.failed
stands where the precondition has
  b
-/
#guard_msgs in
@[logic] def hiddenDemand : N :=
  let b := two
  if h : 0 < toNat (keep b failed) then predP b h else failed

/-- P3: the dividend, outside the condition, is a choice that the result uses again. Both uses
see one decision: `0 / 2 + 0` and `1 / 2 + 1`, never `0 / 2 + 1`. -/
@[logic] def sharedOut : N :=
  let a := Rigid.coin
  let b := two
  Rigid.addR (if h : 0 < toNat b then divP a b h else failed) a

#guard run sharedOut.L 4 = ([some (n 0), some (n 1)], true)

/-- P4: the divisor is `0` or `2`, the dividend free. -/
@[logic] def zeroOrTwo : N := .zero <|> .succ (.succ .zero)

@[logic] def p4 : N :=
  let a : N := free
  let b := zeroOrTwo
  if h : 0 < toNat b then divP a b h else failed

-- The zero branch fails without narrowing the dividend; the other enumerates numerators
-- 0, 1, 2 below fuel 3 and keeps a narrowing cut.
#guard
  let r := KicsLean.searchAt p4.L 3
  Constraints.values r = [some (n 0), some (n 0), some (n 1)] && r.flags.narrowingCut

/-- P4's zero branch on its own: a theorem, at every fuel and for any dividend (A7). -/
theorem p4_zero_branch (k : Nat) (x : N.L) :
    (KicsLean.rigidCond2b divP k x (N.L.zero) : N.L) = KicsLean.NonDet.fail := by
  cases k <;> rfl

/-- P5 (K4): a direct call with a proof about an unknown argument. The obligation `a ≤ a` holds
for every `a`, so a proof exists although `a` is a choice; the call stays strict. -/
@[logic] def subSelf : N :=
  let a := Rigid.coin
  subP a a (Nat.le_refl _)

#guard run subSelf.L 4 = ([some (n 0), some (n 0)], true)

theorem subSelf_strict (k : Nat) (s : KicsLean.Supply) :
    subSelf.L k s =
      let a := Rigid.coin.L k (Cleap.Supply.site 0 s)
      (KicsLean.rigidDec2 subP k a a : N.L) :=
  rfl

/-- P6 (K5): a nondefault decider. `Pos2` has a default instance and, in this section, a local
one of higher priority; the generated term decides with the local one, the one the source
elaborated. -/
def Pos2 (a : N) : Prop := 0 < toNat a

instance (a : N) : Decidable (Pos2 a) := Nat.decLt 0 (toNat a)

/-- The nondefault decider: by cases on the number. -/
@[instance_reducible] def decPos2 (a : N) : Decidable (Pos2 a) :=
  match h : toNat a with
  | 0 => isFalse (by unfold Pos2; rw [h]; exact Nat.lt_irrefl 0)
  | _ + 1 => isTrue (by unfold Pos2; rw [h]; exact Nat.succ_pos _)

def predPos2 (a : N) (_h : Pos2 a) : N := n (toNat a - 1)

section
attribute [local instance high] decPos2

@[logic] def p6 : N :=
  let a := Rigid.coin
  if h : Pos2 a then predPos2 a h else failed

theorem p6_term (k : Nat) (s : KicsLean.Supply) :
    p6.L k s =
      KicsLean.known k (Rigid.coin.L k (Cleap.Supply.site 0 s) : N.L) (fun (a : N) =>
        @dite _ (Pos2 a) (decPos2 a) (fun h => KicsLean.embed (predPos2 a h))
          (fun _ => KicsLean.NonDet.fail)) :=
  rfl
end

#guard run p6.L 4 = ([some (n 0)], true)

/-- info: 'Cleap.Tests.Precondition.p6_term' does not depend on any axioms -/
#guard_msgs in #print axioms p6_term

-- P8: the generator proves `iterates` and `good` for queries using the form (K7).
/-- info: Cleap.Tests.Precondition.zeroDivisor: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes zeroDivisor
/-- info: Cleap.Tests.Precondition.sharedOut: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes sharedOut
/-- info: Cleap.Tests.Precondition.p4: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes p4

/-! ## Axioms of the condition-first theorems (TASK-E2, A1–A7): none -/

/-- info: 'KicsLean.rigidCond2a_embed_pos' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2a_embed_pos
/-- info: 'KicsLean.rigidCond2b_embed_neg' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2b_embed_neg
/-- info: 'KicsLean.rigidCond2a_mono'' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2a_mono'
/-- info: 'KicsLean.rigidCond2b_mono'' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2b_mono'
/-- info: 'KicsLean.rigidCond2a_good'' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2a_good'
/-- info: 'KicsLean.rigidCond2b_good'' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2b_good'
/-- info: 'KicsLean.rigidCond2a_sound' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2a_sound
/-- info: 'KicsLean.rigidCond2b_sound' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2b_sound
/-- info: 'KicsLean.rigidCond2a_complete_neg' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2a_complete_neg
/-- info: 'KicsLean.rigidCond2b_complete_neg' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2b_complete_neg
/-- info: 'KicsLean.rigidCond2a_of_strict' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2a_of_strict
/-- info: 'KicsLean.rigidCond2b_of_strict' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidCond2b_of_strict
/-- info: 'KicsLean.rigidDec2_condFirst' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.rigidDec2_condFirst
/-- info: 'Cleap.Tests.Precondition.p4_zero_branch' does not depend on any axioms -/
#guard_msgs in #print axioms p4_zero_branch

/-! ## Evidence: with E1.1's `rigidDec_mono'`, the queries with a supply get `R`

`d62` and `d62i` take no supply and get no `R`; that is the generator's rule for such
queries, not something about preconditions. -/

example : KicsLean.Refining N.L := dCoin.R
example : KicsLean.Refining N.L := dShared.R
example : KicsLean.Refining N.L := pFree.R
#guard (dCoin.R.search 8).flags.exhaustive
#guard !(pFree.R.search 8).flags.exhaustive

/-! ## T6g: refusals -/

-- An instance argument that only the precondition mentions (Codex on PR 47): the source picks
-- `mulZero`, generated code would find `instMulNat`, so the runtime would test another
-- predicate. Refused, like any instance generated code wouldn't find (D31).
/-- A nondefault `Mul Nat`. -/
@[instance_reducible] def mulZero : Mul Nat := ⟨fun _ _ => 0⟩

/-- A precondition that depends on a `Mul Nat` instance. -/
def CondW [Mul Nat] (a : N) : Prop := toNat a * 1 = toNat a

instance [Mul Nat] (a : N) : Decidable (CondW a) := by unfold CondW; infer_instance

def predW [Mul Nat] (a : N) (_h : CondW a) : N := a

/--
error: logic: `Cleap.Tests.Precondition.predW` is called rigidly (tier 2), but its instance argument
  mulZero
is not the one generated code would find:
  instMulNat
-/
#guard_msgs in
@[logic] def useW : N :=
  let a := two
  if h : @CondW mulZero a then @predW mulZero a h else failed

/-- A precondition that mentions no value argument. -/
def constP (a : N) (_h : 0 < 1) : N := a

-- Choice not fixed by TASK-E2: such a condition is refused (it could be decided once, before
-- any argument, but no use has been seen).
/--
error: logic: `Cleap.Tests.Precondition.constP` is called rigidly (tier 2), but the condition of `if h :` mentions none of its value arguments, and such a condition is not supported (TASK-E2)
-/
#guard_msgs in
@[logic] def useConst : N :=
  let a := two
  if h : 0 < 1 then constP a h else failed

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

/-! ## TASK-S3, S3.4: which argument order governs (D35)

`subP` takes `a` then `b`; its condition `toNat b ≤ toNat a` mentions `b` before `a`. One
argument fails and the other is free. If the condition's order governed, `aFreeBFails` would
fail at once and `aFailsBFree` would narrow `b` without end. The pins show the opposite: the
**callee's argument order governs**. `a` is made known first; when it fails, the call fails
before `b` is inspected (exhaustive and empty at every fuel); when it is free, it is narrowed
first, and `b`'s failure is met on every alternative, so the search never exhausts. -/

/-- `a` fails, `b` is free. -/
@[logic] def aFailsBFree : N :=
  let a : N := failed
  let b : N := free
  if h : toNat b ≤ toNat a then subP a b h else failed

/-- `a` is free, `b` fails. -/
@[logic] def aFreeBFails : N :=
  let a : N := free
  let b : N := failed
  if h : toNat b ≤ toNat a then subP a b h else failed

-- No answer, exhaustive, no flag raised, at every fuel tried.
#guard [0, 1, 4].all fun k => run aFailsBFree.L k = ([], true)
#guard [0, 1, 4].all fun k =>
  let f := (KicsLean.searchAt aFailsBFree.L k).flags
  !f.narrowingCut && !f.budgetCut && !f.undecided

-- No answer, never exhaustive: a narrowing cut at every fuel tried.
#guard [0, 1, 4].all fun k => run aFreeBFails.L k = ([], false)
#guard [0, 1, 4].all fun k =>
  let f := (KicsLean.searchAt aFreeBFails.L k).flags
  f.narrowingCut && !f.budgetCut && !f.undecided

/-- The emitted call takes the arguments in the callee's order, whatever order the condition
names them in. -/
theorem aFailsBFree_emitted (k : Nat) (s : KicsLean.Supply) :
    aFailsBFree.L k s =
      (KicsLean.rigidDec2 (AL := N.L) (BL := N.L) subP k KicsLean.NonDet.fail
        (KicsLean.NonDet.hole (Cleap.Supply.idAt 0 s)) : N.L) := rfl

/-- `a`'s failure ends the call at every fuel, before `b` is inspected. -/
theorem aFailsBFree_fail (k : Nat) (s : KicsLean.Supply) :
    aFailsBFree.L k s = KicsLean.NonDet.fail := by
  cases k <;> rfl

/-- info: 'Cleap.Tests.Precondition.aFailsBFree_fail' does not depend on any axioms -/
#guard_msgs in #print axioms aFailsBFree_fail

end Cleap.Tests.Precondition
