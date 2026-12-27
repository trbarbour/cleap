import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M98Client

/-!
# Cleap.Bridge.M107ATests: `#logic_neg_confirm` names the wrong line at any size (step M107A)

doc/reports/REPORT-M107.md section 6 (`scripts/m107/narrow.patch`). Everything runs under Lean's usual limits. The public number is written `k`. Lines, rows and unknowns are counted from 0.
What the command accepts is what it accepted before: the last requests pin its limit.
-/

open Cleap.Source (Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client

namespace Cleap.Bridge.M107ATests

/-- Evidence for `boxes` where the public number divided by 2,000, upwards, is `c`. Wrong elsewhere. -/
def by_ (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩
/-- The second line is wrong. -/
def second (c : Int) : Derivation := { by_ c with lines := (by_ c).lines.set 1 ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 7)⟩ }
/-- Right lines, and an end that can hold. -/
def ending (c : Int) : Derivation := { by_ c with last := .line 0 }

/-! ## The line and the reason -/

/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 110)) runBoxes) by (.guards (by_ 2)) as r
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 11
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 20001)) runBoxes) by (.guards (by_ 1)) as r
/--
error: #logic_neg_confirm: this evidence is refused: line 1 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 1000000001
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) by (.guards (second 500001)) as r
/--
error: #logic_neg_confirm: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 2 has the coefficient -1 there, so a large number satisfies the row
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) by (.guards (ending 500001)) as r

/-! ## What needs no number -/

/- The table's answer comes first, also at a large number. -/
/--
error: #logic_neg_confirm: this evidence is refused: the table doesn't have the rule guardsClash
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxesBare.replyAny (Request.any (boxesBare.input 5 1000000001)) runBare) by (.guards (by_ 500001)) as r
/- Evidence that isn't a derivation is read as before. -/
/--
error: #logic_neg_confirm: this evidence is refused: 3 rows need a multiplier each, and there are 2
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.rule (.inl (.freeN 3 [0, 1]))) as r

/-! ## A number that can't be read -/

/-- 2,001, as a computation that is too deep to read. -/
abbrev slow : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) 2001
/- A missing rule is still named. -/
/--
error: #logic_neg_confirm: this evidence is refused: the table doesn't have the rule guardsClash
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxesBare.replyAny (Request.any (boxesBare.input 5 slow)) runBare) by (.guards (by_ 1)) as r
/- Else the command says that the evidence is refused, and names no line (these words are of step M128A). It doesn't ask for the place alone: that has no limit on its memory (REPORT-M107, section 2). -/
/--
error: #logic_neg_confirm: this evidence is refused, but the reason can't be read:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 slow)) runBoxes) by (.guards (by_ 1)) as r
/- The same for such a number in the evidence. -/
/--
error: #logic_neg_confirm: this evidence is refused, but the reason can't be read:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards (by_ (Int.ofNat slow))) as r

/-! ## What is accepted hasn't changed -/

/- Right evidence at 4,000 is accepted. -/
/--
info: #logic_neg_confirm Cleap.Bridge.M98Client.boxes: Cleap.Bridge.M98Client.boxes.r4000: there is no result at this input
evidence: M19Cert.Evidence.guards (by_ 2)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 4000)) runBoxes) by (.guards (by_ 2)) as r4000
/- **Right evidence isn't accepted above the kernel's depth**, and is not called wrong. `M107Read.confirmAny_at` says how the limit could be lifted. -/
/--
error: #logic_neg_confirm: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 5001)) runBoxes) by (.guards (by_ 3)) as r
/- A refusal registers nothing, and the accepted theorem has its name. -/
/-- error: Unknown identifier `boxes.r` -/
#guard_msgs in
#check boxes.r
/--
info: Cleap.Bridge.M98Client.boxes.r4000 :
  M19Cert.AbsentBy boxes.negTable (boxes.input 5 4000).env boxes.negQuery.body (M19Cert.Evidence.guards (by_ 2))
-/
#guard_msgs in
#check boxes.r4000
/-- info: 'Cleap.Bridge.M98Client.boxes.r4000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms boxes.r4000

end Cleap.Bridge.M107ATests
