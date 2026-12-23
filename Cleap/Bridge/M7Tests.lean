import Cleap.Bridge.M7Client
import Cleap.Bridge.M5Fixtures
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.M7Tests: a repeated unknown, and any result under coupled guards (step M7)

doc/TASK-M7.md T1 to T4. The clients are the queries of `M7Client`; the theorems are in `M7One`,
`M7Least`, `M7Fixed` and `M7Any`.

* **T1.** One private number with a coefficient, alone and beside a second one that only the guards read.
* **T2.** Any result where a guard relates the two unknowns, and "no result" where the guards clash.
* **T3.** The searches that climb for ever stop at a fixed number of steps; a guard that pushes up two
  unknowns is named.
* **T4.** Certificates that name a guard that can be met, or a point above a solution, are refused.
* **H1, H2** at the clients: every request is answered.
-/

open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.AnyWitness
open Cleap.Bridge.M7Client
open Cleap.Bridge.ValRule (OutWhy Reason ValCert outcomeReason)

namespace Cleap.Bridge.M7Tests

/-- What a value reply says, without its certificate. -/
inductive Said where
  | is (unknowns : List Nat)
  | not
  | open_
  deriving DecidableEq, Repr

def said {C R : Type} : Status C R → Said
  | .hasResult _ us => .is us
  | .certified .. | .excluded | .excludedUnknown _ => .not
  | _ => .open_

/-- What a reply about any result says: a result with the numbers that give it, none, or nothing. -/
inductive SaidAny where
  | has (value : Option Nat) (unknowns : List Nat)
  | none
  | open_
  deriving DecidableEq, Repr

def saidAny {C R V : Type} (num : V → Option Nat) : AnyStatus C R V → SaidAny
  | .hasResult v (.generated (.leastNumbers us)) => .has (num v) us
  | .hasResult v _ => .has (num v) []
  | .absent _ => .none
  | _ => .open_

/-- A request for a number. -/
def ask {Γ : Ctx} {body : Tm Γ .nat} (i : Inp Γ) (v : Nat) : Request body :=
  Request.make i (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v))

/-! ## T1: one private number with a coefficient -/

/-- **T1**, `a + a`: with `0 ≤ a ≤ 9`, the even values with their half; with `3 ≤ a`, 4 is excluded by the
guard; `a + a + 1` has the odd values. -/
theorem t1 :
    (List.range 6).map (fun v => said (twice.reply (ask (twice.input 0 9) v) runT).outcome.status) =
      [.is [0], .not, .is [1], .not, .is [2], .not] ∧
    said (twice.reply (ask (twice.input 3 9) 4) runT).outcome.status = .not ∧
    (List.range 6).map (fun v => said (odd.reply (ask (odd.input 0) v) runO).outcome.status) =
      [.not, .is [0], .not, .is [1], .not, .is [2]] := by
  decide +kernel

/-- **T1, why**: off the grid of the coefficient, below the least result, or a guard fails at the one
preimage. -/
theorem t1_reason :
    outcomeReason (twice.reply (ask (twice.input 0 9) 5) runT).outcome = some (.noPreimage (.grid 0 2)) ∧
    outcomeReason (odd.reply (ask (odd.input 0) 4) runO).outcome = some (.noPreimage (.grid 1 2)) ∧
    outcomeReason (odd.reply (ask (odd.input 0) 0) runO).outcome = some (.noPreimage (.below 1)) ∧
    (outcomeReason (twice.reply (ask (twice.input 3 9) 4) runT).outcome).map Reason.kind =
      some .preimageFails := by
  decide +kernel

/-- **T1, beside a second unknown** (`lo ≤ b`, `2b ≤ a`, result `a + a`): the value fixes `a`, and `b` is
the least number that the guards allow with it. -/
theorem t1_beside :
    (List.range 9).map (fun v => said (twiceBeside.reply (ask (twiceBeside.input 2) v) runB).outcome.status) =
      [.not, .not, .not, .not, .not, .not, .not, .not, .is [4, 2]] ∧
    outcomeReason (twiceBeside.reply (ask (twiceBeside.input 2) 4) runB).outcome =
      some (.valueClash 2 [2, 2]) := by
  decide +kernel

/-- **T1, the reply that step M6 pinned as undecided** (`M5Tests.dbl`: `a + a`, with `lo ≤ a`, `lo ≤ b`). -/
theorem t1_dbl :
    [3, 4, 5].map (fun v => said
      (M5Tests.dbl.reply (ask (M5Tests.dbl.input 2) v) M5Tests.fullD).outcome.status) =
      [.not, .is [2, 2], .not] := by
  decide +kernel

/-! ## T2: any result where the guards relate the unknowns -/

/-- **T2**: `lo ≤ a`, `lo ≤ b`, `a + b ≤ h` at `h = 2 lo` and one below; `3 ≤ a`, `1 ≤ b`, `a ≤ b`. -/
theorem t2 :
    saidAny Val.num? (capped.replyAny (Request.any (capped.input 2 4)) runC).outcome.status = .has (some 4) [2, 2] ∧
    saidAny Val.num? (capped.replyAny (Request.any (capped.input 2 3)) runC).outcome.status = .none ∧
    saidAny Val.num? (ordered.replyAny (Request.any (ordered.input 3 1)) runR).outcome.status =
      .has (some 6) [3, 3] ∧
    saidAny Val.num? (ordered.replyAny (Request.any (ordered.input 1 3)) runR).outcome.status =
      .has (some 4) [1, 3] := by
  decide +kernel

/-- What the certificate of "no result" proves, in full. -/
example : ∀ v, Total v → ¬ Derives (Inp.env (capped.input 2 3)) capped.negQuery.body v :=
  clash?_excl (p := (3, [2, 2])) (by decide +kernel)

/-! ## T3: where the search doesn't answer -/

/-- **T3**: of the two systems that climb for ever, `a ≤ b`, `b + 1 ≤ a` is refuted by its cycle (step M8.2), and
`2a = 2b + 1` stops after `fuel` steps, unanswered, with its reason. `k ≤ a + b` pushes up two numbers, and what
it lacks is shared between them (step M8.3). -/
theorem t3 :
    let L := climb.replyAny (Request.any (climb.input 0)) runL
    let P := parity.replyAny (Request.any (parity.input 0)) runP
    let G := together.replyAny (Request.any (together.input 5)) runG
    [saidAny Val.num? L.outcome.status, saidAny Val.num? P.outcome.status,
      saidAny Val.num? G.outcome.status] = [.none, .open_, .has (some 5) []] ∧
    outcomeWhy P.outcome = some .climbing := by
  decide +kernel

/-- `k ≤ a + b` at 0 needs no push, so it has its least numbers. -/
theorem t3_zero : saidAny Val.num? (together.replyAny (Request.any (together.input 0)) runG).outcome.status =
    .has (some 0) [0, 0] := by
  decide +kernel

/-! ## T4: mutant certificates -/

/-- **T4**: the certificate of `capped` at (2, 3) checks; another guard, a point below or above the one
reached, or a point of the wrong length is refused; so is the certificate at (2, 4), where the guards can be
met. -/
theorem t4 :
    let ok (h : Nat) (c : ValCert) := c.decide (Inp.env (capped.input 2 h)) capped.negQuery.body (.ofNat 4)
    ok 3 (.guardsClash 3 [2, 2]) = true ∧
    [ValCert.guardsClash 1 [2, 2], .guardsClash 2 [2, 2], .guardsClash 3 [0, 0], .guardsClash 3 [3, 2],
      .guardsClash 3 [2], .guardsClash 4 [2, 2], .valueClash 3 [2, 2]].map (ok 3) =
        List.replicate 7 false ∧
    ok 4 (.guardsClash 3 [2, 2]) = false := by
  decide +kernel

/-- The same for a value that fixes one number: at 4 with `lo = 2` the certificate checks, at 8 (a result)
and at 9 (off the grid) it doesn't. -/
theorem t4_value :
    [4, 8, 9].map (fun v => (ValCert.valueClash 2 [2, 2]).decide (Inp.env (twiceBeside.input 2))
      twiceBeside.negQuery.body (.ofNat v)) = [true, false, false] := by
  decide +kernel

/-! ## H1, H2 at the clients -/

/-- Every guard of `capped` pushes up at most one unknown, at every input. -/
theorem capped_class (lo h : Nat) :
    (system (SumFibre.numIx (Inp.env (capped.input lo h))) 0 capped.negQuery.body).2.all
      (fun c => oneNeg c.cs) = true := rfl

/-- **H2 at the client**: at every input where the search ends, there is a witness or a certificate. -/
example (lo h : Nat) (hf : solveOf (Inp.env (capped.input lo h)) capped.negQuery.body ≠ .climbing) :
    (∃ us v, leastOf (Inp.env (capped.input lo h)) capped.negQuery.body = some us ∧
      valueAt? us (Inp.env (capped.input lo h)) capped.negQuery.body = some v) ∨
    ∃ p, clash? (Inp.env (capped.input lo h)) capped.negQuery.body = some p :=
  least_decides ⟨Total.ofNat h, Total.ofNat lo, trivial⟩ (capped_class lo h) rfl hf

/-- In a box of inputs the search always ends: one step for each of the two lower bounds. -/
theorem capped_ends : ∀ lo < 5, ∀ h < 10,
    solveOf (Inp.env (capped.input lo h)) capped.negQuery.body ≠ .climbing := by
  decide +kernel

/-! ## The replies as they are shown -/

/--
info: has a result: 4, with a = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show twice.reply (Request.value (twice.input 0 9) (.ofNat 4)) runT
/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is a multiple of 2
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show twice.reply (Request.value (twice.input 0 9) (.ofNat 5)) runT
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 2 of the private unknown fails guard 1: lo ≤ a (3 ≤ 2) is false
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show twice.reply (Request.value (twice.input 3 9) (.ofNat 4)) runT
/--
info: has a result: 5, with a = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show odd.reply (Request.value (odd.input 0) (.ofNat 5)) runO
/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is 1 more than a multiple of 2
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show odd.reply (Request.value (odd.input 0) (.ofNat 4)) runO
/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is at least 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show odd.reply (Request.value (odd.input 0) (.ofNat 0)) runO
/--
info: has a result: 4, with a = 2 and b = 1 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show twiceBeside.reply (Request.value (twiceBeside.input 1) (.ofNat 4)) runB
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(guard 2, private numbers at least 2, 2); witnessed at the canonical valuation of the input)
reason: the value fixes one private unknown, and with it guard 2 fails at a = 2 and b = 2 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show twiceBeside.reply (Request.value (twiceBeside.input 2) (.ofNat 4)) runB
/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is a multiple of 2
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show twiceBeside.reply (Request.value (twiceBeside.input 2) (.ofNat 7)) runB
/--
info: has a result: 4, with a = 2 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show capped.replyAny (Request.any (capped.input 2 4)) runC
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(guard 3, private numbers at least 2, 2); every total output excluded)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show capped.replyAny (Request.any (capped.input 2 3)) runC
/--
info: has a result: 6, with a = 3 and b = 3 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show ordered.replyAny (Request.any (ordered.input 3 1)) runR
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: b ≥ a (guard 2), a ≥ b + 1 (guard 3); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show climb.replyAny (Request.any (climb.input 0)) runL
/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: still climbing after 200 steps towards numbers that satisfy the guards
beside the table: the rule parity, which is not in the table, finds no result at this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show parity.replyAny (Request.any (parity.input 0)) runP
/--
info: has a result: 5, with a = 5 and b = 0 (a witness generated by raising the private unknowns until the guards hold, trying in turn the ways to share between two of them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show together.replyAny (Request.any (together.input 5)) runG

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M7Tests.t1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t1
/--
info: 'Cleap.Bridge.M7Tests.t1_beside' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t1_beside
/--
info: 'Cleap.Bridge.M7Tests.t1_dbl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t1_dbl
/--
info: 'Cleap.Bridge.M7Tests.t2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t2
/--
info: 'Cleap.Bridge.M7Tests.t3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t3
/--
info: 'Cleap.Bridge.M7Tests.t4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms t4
/--
info: 'Cleap.Bridge.M7Tests.t4_value' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms t4_value
/--
info: 'Cleap.Bridge.SumOne.oneRead?_point' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumOne.oneRead?_point
/--
info: 'Cleap.Bridge.SumOne.oneRead?_reconstructs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumOne.oneRead?_reconstructs
/--
info: 'Cleap.Bridge.SumOne.oneRead?_below' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumOne.oneRead?_below
/--
info: 'Cleap.Bridge.SumOne.oneRead?_offGrid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumOne.oneRead?_offGrid
/--
info: 'Cleap.Bridge.LeastPoint.solve_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LeastPoint.solve_spec
/--
info: 'Cleap.Bridge.LeastPoint.clash?_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LeastPoint.clash?_excl
/--
info: 'Cleap.Bridge.LeastPoint.leastOf_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LeastPoint.leastOf_le
/--
info: 'Cleap.Bridge.LeastPoint.clashAt?_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LeastPoint.clashAt?_excl
/--
info: 'Cleap.Bridge.LeastPoint.fixed?_offGrid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LeastPoint.fixed?_offGrid
/--
info: 'Cleap.Bridge.AnyWitness.valueAt?_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.AnyWitness.valueAt?_sound
/--
info: 'Cleap.Bridge.AnyWitness.least_decides' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.AnyWitness.least_decides
/--
info: 'Cleap.Bridge.AnyWitness.fixed_decides' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.AnyWitness.fixed_decides
/--
info: 'Cleap.Bridge.AnyWitness.fix_two' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.AnyWitness.fix_two
/--
info: 'Cleap.Bridge.AnyWitness.source_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.AnyWitness.source_complete
/--
info: 'Cleap.Bridge.ValRule.valClash?_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.ValRule.valClash?_excl
/--
info: 'Cleap.Bridge.ValRule.reason_valueClash_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.ValRule.reason_valueClash_iff

end Cleap.Bridge.M7Tests
