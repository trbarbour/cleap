import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M108Client
import Cleap.Bridge.M108Support

/-!
# Cleap.Bridge.M108Tests: the guards behind a contradiction, with equal, false and needless guards beside them (step M108)

doc/TASK-LEAN-AFTER-928.md M108; doc/reports/REPORT-M108.md. The requests come from public commands. The kernel checks every line here. Guards, lines, rows and unknowns are counted from 0.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint (system valueSystem)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation Line Src Rule checkGuards checkValue)
open Cleap.Bridge.M98Source
open Cleap.Bridge.M108Client Cleap.Bridge.M108Support

namespace Cleap.Bridge.M108Tests

local notation "crowd!" => crowd.negQuery.body
local notation "ρc" => Inp.env crowd.input
local notation "even!" => even.negQuery.body
local notation "ρe" => Inp.env even.input

/-- A sum of rows that says `1 ≤ 0`. -/
def sum (parts : List (Int × Src)) : Derivation := ⟨[⟨.sum parts, ([0, 0, 0], 1)⟩], .line 0⟩

/-! ## The evidence -/

/-- `2a + 1 ≤ 2b`, and twice `b ≤ a`. -/
def plain : Derivation := sum [(1, .row 2), (2, .row 3)]
/-- The same with the equal guard. -/
def twin : Derivation := sum [(1, .row 2), (2, .row 4)]
/-- With each of the equal guards once. -/
def both : Derivation := sum [(1, .row 2), (1, .row 3), (1, .row 4)]
/-- With the false guard and the equation taken 0 times. -/
def zeros : Derivation := sum [(1, .row 2), (0, .row 5), (2, .row 3), (0, .row 0)]
/-- The false guard, by itself. -/
def false_ : Derivation := ⟨[], .row 5⟩

/-- **All five are evidence.** -/
theorem accepted : [plain, twin, both, zeros, false_].map (checkGuards ρc crowd!) = [none, none, none, none, none] := by decide +kernel

/-! ## The supports

`crowd` has five guards and six rows: guard 0 is an equation. -/

/-- **One contradiction has several supports.** Equal guards are told apart: the support names the one that was used, or both. The false guard stands in none but its own, though it would be enough. Taken 0 times,
a guard is still in the list. -/
theorem supports : [plain, twin, both, zeros, false_].map (guardSupport crowd!) =
    [⟨[1, 2], false⟩, ⟨[1, 3], false⟩, ⟨[1, 2, 3], false⟩, ⟨[0, 1, 2, 4], false⟩, ⟨[4], false⟩] := by decide +kernel

/-- **Without the zeros the support is the plain one.** (`trim_check` keeps it accepted, `trim_support` says that no guard is added.) -/
theorem trimmed : trim zeros = plain ∧ trim both = both := by decide +kernel

/-- **A support needn't be smallest.** That of `both` has guard 3, and that of `plain` is part of it. -/
theorem not_least : (guardSupport crowd! plain).guards ⊆ (guardSupport crowd! both).guards ∧ 3 ∉ (guardSupport crowd! plain).guards ∧ 3 ∈ (guardSupport crowd! both).guards := by decide +kernel

/-! ## The other guards replaced -/

/-- `1 ≤ 0` in the place of an even guard, and the equation `0 = 0` in the place of an odd one. So the numbers of the rows change. -/
def mixed : Other := fun _ g => if g % 2 = 0 then ⟨.le, [], 1⟩ else ⟨.eq, [], 0⟩
/-- True guards only. -/
def idle : Other := fun _ g => if g % 2 = 0 then ⟨.le, [], 0⟩ else ⟨.eq, [], 0⟩

-- `crowd` with every guard but 1 and 2 replaced by a true one.
local notation "calm" => others (guardSupport crowd! plain) idle crowd!

/-- **The rows have other numbers, and the guards the same.** -/
theorem rows_move : guardOrigins crowd! = [.guard 0 .atMost, .guard 0 .atLeast, .guard 1 .atMost, .guard 2 .atMost, .guard 3 .atMost, .guard 4 .atMost] ∧
    guardOrigins (calm) = [.guard 0 .atMost, .guard 1 .atMost, .guard 2 .atMost, .guard 3 .atMost, .guard 3 .atLeast, .guard 4 .atMost] ∧
    moveGuards crowd! (calm) plain = sum [(1, .row 1), (2, .row 2)] := by decide +kernel

/-- The old derivation names other rows there, and is refused. **The numbers have to follow.** -/
theorem unmoved : (checkGuards ρc (calm) plain).isSome = true := by decide +kernel

/-- `replace_guards` at each of the five, for both ways to replace: accepted, with the same support. It is a theorem for all ways. -/
theorem replayed : ∀ D ∈ [plain, twin, both, zeros, false_], ∀ w ∈ [mixed, idle],
    checkGuards ρc (others (guardSupport crowd! D) w crowd!) (moveGuards crowd! (others (guardSupport crowd! D) w crowd!) D) = none ∧
    guardSupport (others (guardSupport crowd! D) w crowd!) (moveGuards crowd! (others (guardSupport crowd! D) w crowd!) D) = guardSupport crowd! D := by decide +kernel

/-- **Guards 1 and 2 leave no result, whatever the three others are.** -/
theorem always (w : Other) : AbsRules.Excl ρc (others ⟨[1, 2], false⟩ w crowd!) := by
  have h : guardSupport crowd! plain = ⟨[1, 2], false⟩ := by decide +kernel
  exact h ▸ replace_excl (by decide +kernel) w

/-- **A guard of the support can't be replaced as well.** With guard 1 alone the numbers `a = 0`, `b = 1`, `t = 0` satisfy all, so no derivation is accepted. -/
theorem needed (D : Derivation) : (checkGuards ρc (others ⟨[1], false⟩ idle crowd!) D).isSome = true :=
  M23Round.check_of_sol (y := [0, 1, 0]) (List.all_eq_true.mp (by decide +kernel)) D

/-! ## With the equation of a value -/

/-- 7 isn't even: from `w = 2u` and `w = 7` follow `u ≤ 3` and `4 ≤ u`. -/
def odd7 : Derivation :=
  ⟨[⟨.sum [(1, .row 3), (1, .row 5)], ([2, 0], -7)⟩, ⟨.div 2 (.line 0), ([1, 0], -3)⟩, ⟨.sum [(1, .row 2), (1, .row 6)], ([-2, 0], 7)⟩, ⟨.div 2 (.line 2), ([-1, 0], 4)⟩,
    ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0], 1)⟩], .line 4⟩

/-- **The equation is no guard.** It is told apart, and it has no number. -/
theorem even_support : checkValue ρe even! (.ofNat 7) odd7 = none ∧ valueSupport ρe even! (.ofNat 7) odd7 = ⟨[1], true⟩ := by decide +kernel

/-- **Guard 1 excludes 7, whatever guards 0 and 2 are.** Guard 0 is an equation in `even`, so the rows of the value move too. -/
theorem seven (w : Other) : ¬ Derives ρe (others ⟨[1], true⟩ w even!) (.ofNat 7) := even_support.2 ▸ replace_not even_support.1 (.ofNat 7) w

theorem seven_moves : moveValue ρe even! (others ⟨[1], true⟩ idle even!) (.ofNat 7) odd7 =
    ⟨[⟨.sum [(1, .row 2), (1, .row 4)], ([2, 0], -7)⟩, ⟨.div 2 (.line 0), ([1, 0], -3)⟩, ⟨.sum [(1, .row 1), (1, .row 5)], ([-2, 0], 7)⟩, ⟨.div 2 (.line 2), ([-1, 0], 4)⟩,
      ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0], 1)⟩], .line 4⟩ := by decide +kernel

/-- **The claim stays about one value.** Under the other name the evidence is refused, before and after: the rows of the equation aren't there. -/
theorem scope : confirmAny even.negTable ρe even! (.value odd7) = false ∧ confirmAny even.negTable ρe even! (.guards odd7) = false ∧
    confirmAny even.negTable ρe (others ⟨[1], true⟩ idle even!) (.guards (moveValue ρe even! (others ⟨[1], true⟩ idle even!) (.ofNat 7) odd7)) = false := by decide +kernel

/-- Another value with the same support: 8 is a result where the other guards are idle, so nothing excludes it. -/
theorem eight (D : Derivation) : (checkValue ρe (others ⟨[1], true⟩ idle even!) (.ofNat 8) D).isSome = true :=
  M23Round.check_of_sol (y := [4, 8]) (List.all_eq_true.mp (by decide +kernel)) D

/-- Evidence about one value whose support has no equation is about every value. -/
theorem no_equation : checkGuards ρc crowd! plain = none :=
  without_equation (v := .ofNat 3) (by decide +kernel) (by decide +kernel)

/-! ## The public command takes the evidence as before

Not about one value for all, and not with the numbers of another term. -/

/--
info: #logic_neg_confirm Cleap.Bridge.M108Client.crowd: Cleap.Bridge.M108Client.crowd.none: there is no result at this input
evidence: Evidence.guards (trim zeros)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (crowd.replyAny (Request.any crowd.input) runCrowd) by (.guards (trim zeros)) as none
/--
info: #logic_neg_confirm Cleap.Bridge.M108Client.even: Cleap.Bridge.M108Client.even.not7: the value `Source.Val.ofNat
  7` is no result at this input
evidence: Evidence.value odd7
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (even.reply (Request.value even.input (.ofNat 7)) runEven) by (.value odd7) as not7
/--
error: #logic_neg_confirm: this evidence is refused: it is about one value, and the request is about every value
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (even.replyAny (Request.any even.input) runEven) by (.value odd7) as r
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [3, -5, 1] with the constant 6
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (crowd.replyAny (Request.any crowd.input) runCrowd) by (.guards (moveGuards crowd! (calm) plain)) as r

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M108Support.replace_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replace_guards
/-- info: 'Cleap.Bridge.M108Support.replace_guardSupport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replace_guardSupport
/-- info: 'Cleap.Bridge.M108Support.replace_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replace_value
/-- info: 'Cleap.Bridge.M108Support.replace_valueSupport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replace_valueSupport
/-- info: 'Cleap.Bridge.M108Support.replace_confirmed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replace_confirmed
/-- info: 'Cleap.Bridge.M108Support.trim_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms trim_check
/-- info: 'Cleap.Bridge.M108Support.trim_support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms trim_support
/-- info: 'Cleap.Bridge.M108Support.gather_rises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gather_rises
/-- info: 'Cleap.Bridge.M108Support.without_equation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms without_equation
/-- info: 'Cleap.Bridge.M108Tests.always' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms always
/-- info: 'Cleap.Bridge.M108Tests.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms seven
/-- info: 'Cleap.Bridge.M108Tests.needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms needed

end Cleap.Bridge.M108Tests
