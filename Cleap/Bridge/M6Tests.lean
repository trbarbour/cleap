import Cleap.Bridge.M6Client
import Cleap.Bridge.M6Lines
import Cleap.Bridge.M5Fixtures
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.M6Tests: every requested value answered with a member or an exclusion (step M6)

doc/TASK-M6.md T1 to T7. The clients are `M5Client.sum2`, `M5Tests.sum2U` and the queries of
`M6Client`; the theorems are in `M6Member` and `M6Lines`.

* **H2** at the client: `sum2` is in scope at every input and value, so no request is unanswered.
* **T1 to T3, T5.** The replies as data: a member's unknowns, or excluded.
* **T4.** Mutant proposals, refused by the check.
* **T6.** The values of M2 to M5 that were unanswered: their own tests.
* **T7.** The lines of a maximum: below, at the shared point, above; a certificate without one line.
* **X3.** Why a value has no answer, as data.
-/

open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Var Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.SumFibre
open Cleap.Bridge.ValueAnswer
open Cleap.Bridge.M5Client
open Cleap.Bridge.M5Tests
open Cleap.Bridge.M6Client

namespace Cleap.Bridge.M6Tests

/-- What a value reply says, without its certificate: a member's unknowns, an exclusion, or nothing. -/
inductive Said where
  | is (unknowns : List Nat)
  | not
  | open_
  deriving DecidableEq, Repr

def said {C R : Type} : Status C R → Said
  | .hasResult _ us => .is us
  | .certified .. | .excluded | .excludedUnknown _ => .not
  | _ => .open_

/-- A request for a number. -/
def ask {Γ : Ctx} {body : Tm Γ .nat} (i : Inp Γ) (v : Nat) : Request body :=
  Request.make i (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v))

/-! ## T1: `sum2` at 2, each value from 0 to 7 -/

theorem t1 : (List.range 8).map (fun v => said (sum2.reply (ask (sum2.input 2) v) full).outcome.status) =
    [.not, .not, .not, .not, .is [2, 2], .is [2, 3], .is [2, 4], .is [2, 5]] := by
  decide +kernel

/-- **H2 at the client**: at every input and every value there is an answer. -/
theorem h2 (lo v : Nat) : ∀ why, answer (ρ1 lo) body2 (.ofNat v) ≠ .unknown why := by
  refine answer_known (Total.ofNat v) ?_
  unfold unreadTwo?
  rw [fib2]
  dsimp only
  rw [firstNot?_none.mpr fun g hg => ?_]
  · rfl
  · have hm : along line2 (ρ1 lo) g ∈ gs2 := by
      rw [← alongs2 lo]; exact List.mem_map_of_mem hg
    unfold inScope
    simp only [gs2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> rw [hm] <;> rfl

/-- The four answers as data: no preimage, a cover, a member. -/
example : answer (ρ1 2) body2 (.ofNat 5) = .member [2, 3] ∧
    answer (ρ1 2) body2 (.ofNat 3) = .cover M5Tests.pieces := by decide +kernel

/-! ## T2: the coupled guard -/

/-- At `h = 5` the value 5 is (2, 3); at `h = 4` it is excluded, and 4, the only point, is (2, 2). -/
theorem t2 :
    said (capped.reply (ask (capped.input 2 5) 5) runC).outcome.status = .is [2, 3] ∧
    said (capped.reply (ask (capped.input 2 4) 5) runC).outcome.status = .not ∧
    said (capped.reply (ask (capped.input 2 4) 4) runC).outcome.status = .is [2, 2] ∧
    (cover? (Inp.env (capped.input 2 4)) capped.negQuery.body (.ofNat 5)).map (·.map (·.guard)) =
      some [3] := by
  decide +kernel

/-! ## T3: coefficients along the line -/

theorem t3_order :
    (List.range 8).map (fun v => said (upTo.reply (ask (upTo.input 2) v) runU).outcome.status) =
      [.not, .not, .not, .not, .is [2, 2], .is [2, 3], .is [2, 4], .is [2, 5]] ∧
    (List.range 8).map (fun v => said (downTo.reply (ask (downTo.input 10) v) runD).outcome.status) =
      [.is [0, 0], .is [1, 0], .is [1, 1], .is [2, 1], .is [2, 2], .is [3, 2], .is [3, 3], .is [4, 3]] := by
  decide +kernel

/-- `2a + 3b = 12`: 4 is 0 + 4, 5 is 3 + 2, 6 is 6 + 0, and nothing else is a result. -/
theorem t3_coins :
    (List.range 8).map (fun v => said (coins.reply (ask (coins.input 12) v) runK).outcome.status) =
      [.not, .not, .not, .not, .is [0, 4], .is [3, 2], .is [6, 0], .not] := by
  decide +kernel

/-- `2a = 2b + 1` has no solution: every value is excluded, and at 3 by two pieces of the one guard,
`t` in `{0, 1}` below the half and `{2, 3}` above it. -/
theorem t3_parity :
    (∀ v < 8, said (parity.reply (ask (parity.input 10) v) runP).outcome.status = .not) ∧
    cover? (Inp.env (parity.input 10)) parity.negQuery.body (.ofNat 3) =
      some [⟨.const 0, .const 1, 2⟩, ⟨.const 2, ⟨1, [], 0⟩, 2⟩] := by
  decide +kernel

/-! ## T4: mutant proposals -/

/-- The proposal one above the bound. -/
def oneAbove : List Nat → List Nat
  | [a, b] => [a + 1, b - 1]
  | us => us

/-- **T4**: at the only point (2, 2), the proposal checks; one above it, (3, 1) is refused, and so are a
pair with another sum, a list of the wrong length, and no proposal. -/
theorem t4 :
    let ρ := Inp.env (capped.input 2 4)
    let e := capped.negQuery.body
    let try_ (p : Option (List Nat)) := (memberFrom p ρ e (.ofNat 4)).map (·.unknowns)
    candidate? ρ e (.ofNat 4) = some [2, 2] ∧ try_ (candidate? ρ e (.ofNat 4)) = some [2, 2] ∧
    try_ ((candidate? ρ e (.ofNat 4)).map oneAbove) = none ∧ try_ (some [2, 3]) = none ∧
    try_ (some [2]) = none ∧ try_ (some [2, 2, 0]) = none ∧ try_ (some []) = none ∧ try_ none = none := by
  decide +kernel

/-- Whatever is proposed, what the check returns is a result: soundness has no premise on the proposal. -/
theorem t4_any {Γ : Ctx} {c : Ty} {p : Option (List Nat)} {ρ : Env Γ} {e : Tm Γ c} {v : Val c}
    {m : Member ρ e v} (_ : memberFrom p ρ e v = some m) : Derives ρ e v := m.reach.derives

/-! ## T5 (X6): four guards, one table -/

/-- At (2, 3): 4 to 6 are members, the rest excluded (at (3, 2) there is no result, by `freeN` of the same
table: a message of `M5Tests`). The display succeeds
at the client's default recursion depth. -/
theorem t5 :
    (List.range 8).map (fun v => said (sum2U.reply (ask (sum2U.input 2 3) v) fullU).outcome.status) =
      [.not, .not, .not, .not, .is [2, 2], .is [2, 3], .is [3, 3], .not] := by
  decide +kernel

/--
info: has a result: 6, with a = 3 and b = 3 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sum2U.reply (ask (sum2U.input 2 3) 6) fullU
/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 4, guard 2); witnessed at the canonical valuation of the input)
reason: each of the 8 preimages fails a guard (v is the value):
  a from 0 to 3 and b from 7 to 4: guard 4, b ≤ hi, fails (a from 0 to v - hi - 1)
  a from 4 to 7 and b from 3 to 0: guard 2, a ≤ hi, fails (a from hi + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sum2U.reply (ask (sum2U.input 2 3) 7) fullU

/-! ## X3: why a value has no answer -/

/-- `a + a + b`: both unknowns, one of them twice. (`a + a` alone, `M5Tests.dbl`, is read since step M7.) -/
@[logic] def twiceOnce : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(lo ≤ b) &> Cleap.Std.add (Cleap.Std.add a a) b
#guard_msgs (drop info) in #logic_graph twiceOnce public lo
#guard_msgs (drop info) in #logic_neg_table twiceOnce rules [guardAtom, letFree, outsideImage, fibreCover]
def fullT : RunReport twiceOnce.ctx twiceOnce.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- A result that reads both unknowns, one of them twice, is not read: the reply says so. -/
theorem x3 :
    outcomeUnread (twiceOnce.reply (ask (twiceOnce.input 2) 5) fullT).outcome = some .result ∧
    unread? (.cons .bot .nil) sum2.negQuery.body (.ofNat 5) = some (.guard 1) ∧
    unread? (ρ1 2) sum2.negQuery.body .bot = some .value ∧
    unread? (ρ1 2) sum2.negQuery.body (.ofNat 5) = none := by
  decide +kernel

/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show twiceOnce.reply (ask (twiceOnce.input 2) 5) fullT

/-! ## T7: the lines of a maximum -/

/-- The guards of `sum2U`, over `lo` and `hi`: `lo ≤ a ≤ hi`, `lo ≤ b ≤ hi`. -/
noncomputable def box : List (AbsRules.Atom (Two [.nat, .nat])) := AbsRules.leadAtoms (match sum2U.negQuery.body with
  | .let_ (a := .nat) .free (.let_ (a := .nat) .free body) => body
  | _ => .nzero)

/-- **T7**, in the box from 2 to 3: 1 excluded below, on both lines; 2, the shared point (2, 2); 3 on the
first line, (2, 3); 4 excluded above. -/
theorem t7 :
    let ρ := Inp.env (sum2U.input 2 3)
    let d (v : Nat) := (decideLines ρ v box maxLines).map fun
      | .inl p => some p
      | .inr _ => none
    [1, 2, 3, 4].map d = [some none, some (some (2, 2)), some (some (2, 3)), some none] := by
  decide +kernel

/-- **T7, a certificate**: at 1, one cover for each line checks; with one line's left out, or with one too
many, it is refused. -/
theorem t7_cert :
    let ρ := Inp.env (sum2U.input 2 3)
    let c1 : List Piece := [⟨.const 0, ⟨1, [], 0⟩, 1⟩]
    let c2 : List Piece := [⟨.const 0, ⟨1, [], 0⟩, 3⟩]
    linesOk ρ 1 box maxLines [c1, c2] = true ∧ linesOk ρ 1 box maxLines [c1] = false ∧
    linesOk ρ 1 box maxLines [c1, c2, c2] = false ∧ linesOk ρ 1 box maxLines [] = false := by
  decide +kernel

/-- **What a checked certificate says**: no two numbers in the box have the maximum 1. -/
example : ∀ a b : Nat, ¬ (max a b = 1 ∧ Guards box (Inp.env (sum2U.input 2 3)) a b) :=
  linesOk_excl (maxLines_ok _ 1) t7_cert.1

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M6Tests.t1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t1
/--
info: 'Cleap.Bridge.M6Tests.h2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms h2
/--
info: 'Cleap.Bridge.M6Tests.t5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t5
/--
info: 'Cleap.Bridge.M6Tests.t7_cert' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms t7_cert
/--
info: 'Cleap.Bridge.ValueAnswer.member?_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms member?_sound
/--
info: 'Cleap.Bridge.ValueAnswer.member?_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms member?_complete
/--
info: 'Cleap.Bridge.ValueAnswer.member?_complete_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms member?_complete_one
/--
info: 'Cleap.Bridge.ValueAnswer.member?_complete_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms member?_complete_none
/--
info: 'Cleap.Bridge.ValueAnswer.answer_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms answer_exact
/--
info: 'Cleap.Bridge.SumFibre.cover?_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumFibre.cover?_iff
/--
info: 'Cleap.Bridge.SumFibre.cover?_size' does not depend on any axioms
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumFibre.cover?_size
/--
info: 'Cleap.Bridge.ValueAnswer.linesOk_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms linesOk_excl
/--
info: 'Cleap.Bridge.ValueAnswer.lines_decided' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms lines_decided
/--
info: 'Cleap.Bridge.ValueAnswer.lines_excluded_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms lines_excluded_iff
/--
info: 'Cleap.Bridge.ValueAnswer.maxLines_ok' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms maxLines_ok
/--
info: 'Cleap.Bridge.NegTable.Explained.member_unanswered' does not depend on any axioms
-/
#guard_msgs in
#print axioms Cleap.Bridge.NegTable.Explained.member_unanswered

end Cleap.Bridge.M6Tests
