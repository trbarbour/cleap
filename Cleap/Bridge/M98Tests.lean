import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M98Client
import Cleap.Bridge.M98Source

/-!
# Cleap.Bridge.M98Tests: contradictions found after an elimination, confirmed and traced to the term (step M98)

doc/TASK-LEAN-AFTER-867.md M98; doc/reports/REPORT-M98.md. The requests come from public commands. The kernel runs the chain, step M46's finder on its last rows and the translation. Guards,
lines, rows and unknowns are counted from 0, the innermost unknown first.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint (Con system valueSystem)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation Line Src Rule checkGuards checkValue)
open Cleap.Bridge.M98Client Cleap.Bridge.M98Source

namespace Cleap.Bridge.M98Tests

local notation "boxes!" => boxes.negQuery.body
local notation "same!" => oddSame.negQuery.body

/-! ## About every value: `boxes` at 5 and 1 -/

/-- What the chain and the finder give after `t` is taken out, written for the original rows: `a + b + 1 ≤ t`, from the second guard, contradicts the third. -/
def full : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩, ⟨.sum [(1, .line 1)], ([0, 0, 0], 1)⟩], .line 2⟩

/-- **The private search finds it.** -/
theorem boxes_found : afterAny? 100 [2] {} (Inp.env (boxes.input 5 1)) boxes! = some (.guards full) := by decide +kernel

/- **The table's own search is undecided.** -/
/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash, freeN (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (105 cases left open)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes)

/- **The public command confirms it.** -/
/--
info: #logic_neg_confirm Cleap.Bridge.M98Client.boxes: Cleap.Bridge.M98Client.boxes.none: there is no result at this input
evidence: Evidence.guards full
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards full) as none

/-- **The guards at fault are the second and the third.** The first plays no part. -/
theorem boxes_account : account (guardOrigins boxes!) full = [.guard 1 .atMost, .guard 2 .atMost] := by decide +kernel

/-- **What that says**, about the term itself: whatever `t`, `b` and `a` are, these two guards don't both hold. -/
theorem boxes_never (v : Nat) : NeverAll [.guard 1 .atMost, .guard 2 .atMost] (Inp.env (boxes.input 5 1)) boxes! (.ofNat v) :=
  boxes_account ▸ guards_met (D := full) (by decide +kernel) (.ofNat v)

/-- **Each row is the guard's own, with the public numbers in it**: `k = 1` stands in the second. -/
theorem boxes_rows : (system (numIx (Inp.env (boxes.input 5 1))) 0 boxes!).2 = [⟨1, [0, 0, -1], 5⟩, ⟨2, [2000, 2000, -2000], 1⟩, ⟨3, [-2000, -2000, 2000], -1999⟩] ∧
    rowFrom (numIx (Inp.env (boxes.input 5 1))) 1 .atMost 0 boxes! = some ⟨2, [2000, 2000, -2000], 1⟩ := by decide +kernel

/-- **Another number of boxes, the same evidence**: `p` stands only in the first guard. This needs no second check of the lines. -/
theorem boxes_other : checkGuards (Inp.env (boxes.input 0 1)) boxes! full = none :=
  same_rows (ρ := Inp.env (boxes.input 5 1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The finders on the original rows

Compiled, on the rows of `boxes_rows`. -/

def rows : List Con := [⟨1, [0, 0, -1], 5⟩, ⟨2, [2000, 2000, -2000], 1⟩, ⟨3, [-2000, -2000, 2000], -1999⟩]

/-- How each finder ends. -/
def ends30 (lim : M30Bound.Limits) : String := match (M30Bound.find lim 3 rows).1 with
  | .excluded .. => "excluded"
  | .point .. => "point"
  | .stopped w => reprStr w
def ends46 (lim : M46Allow.Limits) : String := match (M46Allow.find lim 3 rows).1 with
  | .replied (.excluded ..) => "excluded"
  | .replied (.point ..) => "point"
  | .replied (.stopped w) => reprStr w
  | .short m w => s!"short at the divisor {m.divisor}, {reprStr w}"

/- **Both stop at their usual limits**: the list of 60 facts is full of multiples before the divisor 2,000 comes. -/
/-- info: ("Cleap.Bridge.M30Bound.Stop.facts", "short at the divisor 1002, Cleap.Bridge.M30Bound.Stop.facts") -/
#guard_msgs in
#eval (ends30 {}, ends46 {})

/-! ## About one value: `oddSame` at 2 -/

/-- After `w` is taken out: the value's equation and the guard say `2u + 2v = 5`. -/
def even2 : Derivation :=
  ⟨[⟨.sum [(1, .row 1), (1, .row 2)], ([-2, -2, 0], 5)⟩, ⟨.sum [(1, .row 3), (1, .row 0)], ([2, 2, 0], -5)⟩, ⟨.div 2 (.line 0), ([-1, -1, 0], 3)⟩,
    ⟨.sum [(1, .line 1), (2, .line 2)], ([0, 0, 0], 1)⟩], .line 3⟩

theorem odd_found : afterValue? 100 [2] {} (Inp.env oddSame.input) same! (.ofNat 2) = some (.value even2) ∧
    afterValue? 100 [2] {} (Inp.env oddSame.input) same! (.ofNat 3) = none := by decide +kernel

/--
info: #logic_neg_confirm Cleap.Bridge.M98Client.oddSame: Cleap.Bridge.M98Client.oddSame.not2: the value `Source.Val.ofNat
  2` is no result at this input
evidence: Evidence.value even2
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (oddSame.reply (Request.value oddSame.input (.ofNat 2)) runSame) by (.value even2) as not2

/-- **Both sides of the guard's equation and of the value's are used.** -/
theorem odd_account : account (origins (Inp.env oddSame.input) same! (.ofNat 2)) even2 =
    [.guard 0 .atLeast, .result .atMost, .result .atLeast, .guard 0 .atMost] := by decide +kernel

/-- Whatever `w`, `u` and `v` are: not both `w + 2u + 2v = 7` and `w = 2`. -/
theorem odd_never : NeverAll [.guard 0 .atLeast, .result .atMost, .result .atLeast, .guard 0 .atMost] (Inp.env oddSame.input) same! (.ofNat 2) :=
  odd_account ▸ value_met (D := even2) (by decide +kernel) (.ofNat 2)

/-! ## Refusals -/

/- **A borrowed row.** The derivation about the last rows names their row 2, which is `1 ≤ 0` there and the third guard here. -/
def last : Derivation := ⟨[⟨.sum [(1, .row 2)], ([0, 0, 0], 1)⟩], .line 0⟩
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-2000, -2000, 2000] with the constant -1999
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards last) as r
/- A row that no guard has. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: it uses row 7, and the request has no such row
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards ⟨[⟨.sum [(1, .row 7)], ([0, 0, 0], 1)⟩], .line 0⟩) as r
/- **Borrowed from another public input.** At `k = 0` there are results. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 0
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 0)) runBoxes) by (.guards full) as r
/- Borrowed from another value. 3 is a result. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-2, -2, 0] with the constant 4
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (oddSame.reply (Request.value oddSame.input (.ofNat 3)) runSame) by (.value even2) as r
/- **The table doesn't have the entry.** The evidence is right. -/
/--
error: #logic_neg_confirm: this evidence is refused: the table doesn't have the rule guardsClash
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxesBare.replyAny (Request.any (boxesBare.input 5 1)) runBare) by (.guards full) as r
theorem bare_right : checkGuards (Inp.env (boxesBare.input 5 1)) boxesBare.negQuery.body full = none := by decide +kernel
/- **The value isn't total.** The check alone passes for the undefined value, which every term has (`undefined`). -/
/--
error: Tactic `rfl` failed: The left-hand side
  isTotal Source.Val.bot
is not definitionally equal to the right-hand side
  true

⊢ isTotal Source.Val.bot = true
-/
#guard_msgs in
#logic_neg_confirm (boxes.reply (Request.value (boxes.input 5 1) .bot) runBoxes) by (.guards full) as r
theorem undefined : confirm boxes.negTable (Inp.env (boxes.input 5 1)) boxes! .bot (.guards full) = true ∧ Derives (Inp.env (boxes.input 5 1)) boxes! .bot :=
  ⟨by decide +kernel, .bot⟩
/- **Evidence about one value isn't evidence about all.** -/
/--
error: #logic_neg_confirm: this evidence is refused: it is about one value, and the request is about every value
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (oddSame.replyAny (Request.any oddSame.input) runSame) by (.value even2) as r
/- And under the other name it names rows that the request doesn't have. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: it uses row 2, and the request has no such row
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (oddSame.replyAny (Request.any oddSame.input) runSame) by (.guards even2) as r

/- **A large public number doesn't hide the reason** (since step M107A; `M107ATests` has larger ones). `full` is evidence for each `k` from 1 to 2,000 (the bound is moved to `1` for all of them), and not for 2,001.
The command finds that out in the kernel, and then reads the reason from an equal term with the numbers written out. Nothing is proved by the reading. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.guards full) as r
/- With a larger limit it is the same. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
Other evidence may exist
-/
#guard_msgs in
set_option maxRecDepth 20000 in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.guards full) as r
theorem full_range : checkGuards (Inp.env (boxes.input 5 2000)) boxes! full = none := by decide +kernel

/-- **The way that is open**: evidence about one value that names only guards. -/
theorem boxes_all : confirmAny boxes.negTable (Inp.env (boxes.input 5 1)) boxes! (.guards full) = true :=
  value_to_any (v := .ofNat 3) boxes.none.enabled (by decide +kernel) (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M98Source.value_met' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms value_met
/-- info: 'Cleap.Bridge.M98Source.guards_met' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms guards_met
/-- info: 'Cleap.Bridge.M98Source.never_excludes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms never_excludes
/-- info: 'Cleap.Bridge.M98Source.guard_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms guard_row
/-- info: 'Cleap.Bridge.M98Source.afterAny_confirmed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms afterAny_confirmed
/-- info: 'Cleap.Bridge.M98Source.afterValue_confirmed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms afterValue_confirmed
/-- info: 'Cleap.Bridge.M98Client.boxes.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms boxes.none
/-- info: 'Cleap.Bridge.M98Client.oddSame.not2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms oddSame.not2

end Cleap.Bridge.M98Tests
