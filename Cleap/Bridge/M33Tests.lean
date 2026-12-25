import Cleap.Bridge.M33First
import Cleap.Bridge.M1Client
import Cleap.Bridge.M7Max
import Cleap.Bridge.M13Client
import Cleap.Bridge.M21Client

/-!
# Cleap.Bridge.M33Tests: the finders in turn, on small requests (step M33)

doc/TASK-LEAN-AFTER-588.md M33; doc/reports/REPORT-M33.md. Lean's kernel runs the finders itself here, with the limits of the measurement in `scripts/m33`.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.AbsCases (chainLen checkX)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M33First

namespace Cleap.Bridge.M33Tests

def limitsE : M14Find.Budget := ⟨500, 500, 10 ^ 9⟩
def limitsB : M30Bound.Limits := ⟨8, 1000, 60⟩

/-- Both finders and both orders, on a request for any result. -/
def all (lim : M30Bound.Limits) (n : Nat) (s : Guards) : List (Reply .nil (query n s) .any) :=
  let e := elim limitsE .nil (query n s) .any
  let b := bound lim .nil (query n s) .any
  [e, b, inTurn [fun _ => e, fun _ => b], inTurn [fun _ => b, fun _ => e]]

/-- What evidence there is, without its proof. -/
inductive Shown where
  | cert (w : M19Cert.Evidence)
  | derivation (D : M23Round.Derivation)
  | yes (us : List Nat)
  | result
  | miss (why : List Miss)
  deriving DecidableEq

def shown {Γ : Source.Ctx} {a : Source.Ty} {ρ : Source.Env Γ} {e : Source.Tm Γ a} {q : Ask a} : Reply ρ e q → Shown
  | .no (.cert w) _ => .cert w
  | .no (.derivation D) _ => .derivation D
  | .yes us _ => .yes us
  | .result _ => .result
  | .miss ws => .miss ws

/-! ## The order changes the evidence and not the answer -/

/-- `b + 1 ≤ a`, `c + 1 ≤ b` and `a ≤ c`. -/
def ring : Guards := [([-1, 1, 0], 1), ([0, -1, 1], 1), ([1, 0, -1], 0)]

/-- The three guards added up: `2 ≤ 0`. -/
def total : M23Round.Derivation := ⟨[⟨.sum [(1, .row 2), (1, .row 0), (1, .row 1)], ([0, 0, 0], 2)⟩], .line 0⟩

/-- **Each finder answers alone, and the first in the order gives the evidence**: multipliers for the command's rule, or a derivation, for which the
library has no rule. -/
theorem same_answer : (all limitsB 3 ring).map (·.answer) = [some false, some false, some false, some false] ∧
    (all limitsB 3 ring).map shown = [.cert (.rule (.inl (.freeN 3 [1, 1, 1]))), .derivation total,
      .cert (.rule (.inl (.freeN 3 [1, 1, 1]))), .derivation total] := by
  decide +kernel

/-! ## "No multipliers" leaves the request open -/

/-- `2a = 3` and `2a = 4`, each as two inequalities. -/
def odd : Guards := [([2], -3), ([-2], 3)]
def even : Guards := [([2], -4), ([-2], 4)]

/-- **The same miss, and opposite answers.** For `2a = 3` and for `2a = 4` no multipliers exist, and the elimination's reply says so. The second finder has a derivation with
rounding for one, and a point for the other. -/
theorem ended_twice : (all limitsB 1 odd).map (·.answer) = [none, some false, some false, some false] ∧
    (all limitsB 1 even).map (·.answer) = [none, some true, some true, some true] ∧
    shown (elim limitsE .nil (query 1 odd) .any) = .miss [.noSum] ∧ shown (elim limitsE .nil (query 1 even) .any) = .miss [.noSum] := by
  decide +kernel

theorem miss_of_shown {Γ : Source.Ctx} {a : Source.Ty} {ρ : Source.Env Γ} {e : Source.Tm Γ a} {q : Ask a} : ∀ {r : Reply ρ e q} {ws : List Miss},
    shown r = .miss ws → r = .miss ws
  | .miss _, _, h => congrArg _ (Shown.miss.inj h)
  | .no (.cert _) _, _, h | .no (.derivation _) _, _, h | .yes .., _, h | .result _, _, h => nomatch h

/-- What the end does say: no multipliers at all pass the rule `freeN`. -/
theorem no_multipliers (ls : List Int) : checkX (.freeN 1 ls) .nil (query 1 odd) = false :=
  elimAny_ended (ρ := .nil) (e := query 1 odd) (b := limitsE) (q := .any) (miss_of_shown (by decide +kernel)) ls

/-- And the two answers, as statements about the terms. -/
theorem odd_none : Excl .nil (query 1 odd) :=
  no_any.mp fun h => Bool.noConfusion ((Reply.says (r := bound limitsB .nil (query 1 odd) .any) (b := false) (by decide +kernel)).mpr h)

theorem even_some : ∃ v, Total v ∧ Derives .nil (query 1 even) v :=
  (Reply.says (r := bound limitsB .nil (query 1 even) .any) (b := true) (by decide +kernel)).mp rfl

/-! ## Where both stop -/

/-- `-2a + b + 2c + 8 ≤ 0`, `a - 2b - c ≤ 0` and `-3a - b + c - 4 ≤ 0`: the generated system `A:4745`. -/
def solvable : Guards := [([-2, 1, 2], 8), ([1, -2, -1], 0), ([-3, -1, 1], -4)]

/-- **Two misses are no answer**: `a = 6`, `b = 4`, `c = 0` is a solution. The reasons stand in the order of the finders. -/
theorem both_miss : (all limitsB 3 solvable).map shown = [.miss [.noSum], .miss [.bound .closed], .miss [.noSum, .bound .closed], .miss [.bound .closed, .noSum]] ∧
    reaches .nil (query 3 solvable) [0, 4, 6] .any = true := by decide +kernel

/-! ## Neither finder makes the other superfluous -/

/-- **The claim "the second finder has every sum of the first" isn't a theorem.** It held on every request that was measured, and here it fails: with one step of the
simplex method instead of 1,000. Then the elimination is what answers, in both orders. -/
theorem fewer_steps : (all ⟨8, 1, 60⟩ 3 ring).map (·.answer) = [some false, none, some false, some false] := by decide +kernel

/-! ## Today's command as it is configured -/

/-- **A query's own checker is part of the command.** `round3H` gives multipliers as a hint. With them there is an answer, and with the library's checker
and the same table there is none. -/
theorem with_hints :
    let answer ck := (table ck M13Client.round3H.negTable M13Client.round3H.input M13Client.round3H.negQuery.body .any).answer
    answer M13Client.round3H.negChecker = some false ∧ answer ValRule.libXVChecker = none := by decide +kernel

/-- **A term with choices is searched one alternative at a time**, for any result too. -/
theorem with_choices : (table M7Max.maxF.negChecker M7Max.maxF.negTable (M7Max.maxF.input 3 3) M7Max.maxF.negQuery.body .any).answer = some true := by decide +kernel

/-- **An undefined input has no answer from the command.** -/
theorem undefined_input :
    shown (table (Γ := [.nat]) M1Client.bounded.negChecker M1Client.bounded.negTable (Source.Val.bot : Source.Val .nat) M1Client.bounded.negQuery.body .any) = .miss [.partialInput] := by
  decide +kernel

/-! ## Wrong evidence -/

/-- **Nothing but checked evidence becomes an answer**: multipliers that leave an unknown over, a derivation without a contradiction, numbers that break a guard,
and evidence about one value for a request about all of them. -/
theorem refused : [no? .nil (query 3 ring) .any (.cert (.rule (.inl (.freeN 3 [1, 1, 0])))), no? .nil (query 3 ring) .any (.derivation ⟨[], .row 0⟩),
      yes? .nil (query 3 ring) .any [0, 1, 2], no? .nil (query 3 ring) .any (.cert (.sum [1, 1, 1]))].map shown =
    [.miss [.refused], .miss [.refused], .miss [.refused], .miss [.refused]] := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M33First.no_any' does not depend on any axioms -/
#guard_msgs in
#print axioms no_any
/-- info: 'Cleap.Bridge.M33First.Reply.says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Reply.says
/-- info: 'Cleap.Bridge.M33First.Reply.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Reply.agree
/-- info: 'Cleap.Bridge.M33First.inTurn_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inTurn_answer
/-- info: 'Cleap.Bridge.M33First.inTurn_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inTurn_perm
/-- info: 'Cleap.Bridge.M33First.inTurn_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inTurn_mono
/-- info: 'Cleap.Bridge.M33First.elim_never_yes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms elim_never_yes
/-- info: 'Cleap.Bridge.M33First.elimAny_ended' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms elimAny_ended
/-- info: 'Cleap.Bridge.M33Tests.same_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_answer
/-- info: 'Cleap.Bridge.M33Tests.ended_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ended_twice
/-- info: 'Cleap.Bridge.M33Tests.no_multipliers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_multipliers
/-- info: 'Cleap.Bridge.M33Tests.odd_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms odd_none
/-- info: 'Cleap.Bridge.M33Tests.even_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms even_some
/-- info: 'Cleap.Bridge.M33Tests.both_miss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms both_miss
/-- info: 'Cleap.Bridge.M33Tests.fewer_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fewer_steps
/-- info: 'Cleap.Bridge.M33Tests.refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms refused
/-- info: 'Cleap.Bridge.M33Tests.with_hints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms with_hints
/-- info: 'Cleap.Bridge.M33Tests.with_choices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms with_choices
/-- info: 'Cleap.Bridge.M33Tests.undefined_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms undefined_input

end Cleap.Bridge.M33Tests
