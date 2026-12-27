import Cleap.Bridge.M107Read
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M98Client

/-!
# Cleap.Bridge.M107Tests: a refusal read where the public number is large (step M107)

doc/TASK-LEAN-AFTER-928.md M107; doc/reports/REPORT-M107.md. The requests are those of public commands. The readers run on them in `Meta` with Lean's usual depth limit. `command` is the reading that
the command had before step M107A. `Cleap/Bridge/M107ATests.lean` pins what it says since. Lines, rows and unknowns are counted from 0.
-/

open Cleap.Source (Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation checkGuards)
open Cleap.Bridge.M98Client Cleap.Bridge.M107Read

namespace Cleap.Bridge.M107Tests

local notation "boxes!" => boxes.negQuery.body
local notation "same!" => oddSame.negQuery.body

/-- Evidence for `boxes` where the public number divided by 2,000, upwards, is `c`. Wrong elsewhere. -/
def by_ (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩
/-- The second line is wrong. -/
def second (c : Int) : Derivation := { by_ c with lines := (by_ c).lines.set 1 ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 7)⟩ }
/-- Right lines, and an end that can hold. -/
def ending (c : Int) : Derivation := { by_ c with last := .line 0 }

/-- The numbers of `boxes.input p k`, the innermost first. No number is counted for this. -/
theorem reads (p k : Nat) : Reads (Inp.env (boxes.input p k)) [k, p] := .numeral k (.numeral p rfl)

/-! ## The equal refusal -/

/-- **The two spellings agree** where the kernel can count: right, a wrong first line, a wrong second one, a wrong end, and a table without the entry. (`refusalAny?_at` proves it for all.) -/
theorem agree : ∀ D ∈ [by_ 1, by_ 2, second 1, ending 1],
    refusalAny? boxes.negTable (Inp.env (boxes.input 5 20)) boxes! (.guards D) = refusalAt boxes.negTable [20, 5] boxes! D .guards ∧
    refusalAny? boxesBare.negTable (Inp.env (boxesBare.input 5 20)) boxesBare.negQuery.body (.guards D) = some (.notEnabled (.inr .guardsClash)) := by decide +kernel

/-- **At any size**: the first line is wrong at a thousand million and one, and that is what the command's own refusal is. -/
theorem large : refusalAny? boxes.negTable (Inp.env (boxes.input 5 1000000001)) boxes! (.guards (by_ 1)) = some (.derivation (.line 0 (.differs ([1, 1, -1], 500001)))) :=
  (refusalAny?_at (reads 5 1000000001)).trans (by decide +kernel)

/-- **Acceptance too**, where the command's own check stops at the kernel's depth limit. No repair of a message does this. -/
theorem large_right : AbsentBy boxes.negTable (Inp.env (boxes.input 5 1000000001)) boxes! (.guards (by_ 500001)) :=
  .of (confirmAny_at (reads 5 1000000001) (by decide +kernel))

/-- The same with the equation of a value. 5,000,002 is no result of `oddSame`, as `w` is odd. -/
theorem large_value : refusal? oddSame.negTable (Inp.env oddSame.input) same! (.ofNat 5000002) (.value (by_ 1)) =
    refusalAt oddSame.negTable [] same! (by_ 1) (.value (some 5000002)) := refusal?_valueAt rfl (PairSound.num?_ofNat _)

/-- A list of other numbers is another request. `Reads` is needed. -/
theorem other : refusalAt boxes.negTable [1, 5] boxes! (by_ 1) .guards = none ∧ refusalAt boxes.negTable [2001, 5] boxes! (by_ 1) .guards ≠ none := by decide +kernel

/-! ## The place -/

/-- 0 where it is right, 1 more than the line, and 1 more than the number of lines for the end. -/
theorem places : [by_ 2, by_ 1, second 2, ending 2].map (fun D => placeIn D.lines.length (refusalAt boxes.negTable [2001, 5] boxes! D .guards)) = [0, 1, 2, 3] := by decide +kernel

/-! ## The readers, under Lean's usual limits -/

open Lean Meta Elab in
/-- What each way of reading says about evidence for a request: the command's, from an equal term, and only the place. -/
elab "#m107_read " ans:term:max " by " w:term:max : command => Command.liftTermElabM do
  let r ← M19Confirm.readAsked ans
  let w ← Term.elabTermEnsuringType w (mkConst ``Evidence)
  let whole ← r.at_ ``refusal? ``refusalAny? w
  let flat := (← flatten r.tbl r.ρ r.body (r.point?.map (·.1)) w).getD whole
  let read (x : MetaM (Option String)) : MetaM String := tryCatchRuntimeEx (return (← x).getD "nothing to read") fun _ => return "the depth limit"
  logInfo m!"command: {← read (return (← M19Confirm.readRefusal whole).map (·.text))}\n\
    numbers: {← read (return (← M19Confirm.readRefusal flat).map (·.text))}\nplace: {← read (readPlace w flat)}"

/--
info: command: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
numbers: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
place: line 0 is the first that doesn't follow. The reason can't be shown within the limits
-/
#guard_msgs in
#m107_read (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) by (.guards (by_ 2))
/--
info: command: the depth limit
numbers: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
place: line 0 is the first that doesn't follow. The reason can't be shown within the limits
-/
#guard_msgs in
#m107_read (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.guards (by_ 1))
/--
info: command: the depth limit
numbers: line 1 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 1000000001
place: line 1 is the first that doesn't follow. The reason can't be shown within the limits
-/
#guard_msgs in
#m107_read (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) by (.guards (second 500001))
/--
info: command: the depth limit
numbers: every line follows, and the end isn't a contradiction: unknown 2 has the coefficient -1 there, so a large number satisfies the row
place: every line follows, and the end isn't a contradiction. The reason can't be shown within the limits
-/
#guard_msgs in
#m107_read (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) by (.guards (ending 500001))
/--
info: command: the depth limit
numbers: nothing to read
place: nothing to read
-/
#guard_msgs in
#m107_read (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) by (.guards (by_ 500001))
/--
info: command: the table doesn't have the rule guardsClash
numbers: the table doesn't have the rule guardsClash
place: nothing to read
-/
#guard_msgs in
#m107_read (boxesBare.replyAny (Request.any (boxesBare.input 5 1000000001)) runBare) by (.guards (by_ 500001))
/--
info: command: line 0 is the first that doesn't follow: the divisor doesn't divide -2, the coefficient of unknown 0
numbers: line 0 is the first that doesn't follow: the divisor doesn't divide -2, the coefficient of unknown 0
place: line 0 is the first that doesn't follow. The reason can't be shown within the limits
-/
#guard_msgs in
#m107_read (oddSame.reply (Request.make oddSame.input (.ofNat 5000002) ((isTotal_iff _).mpr (.ofNat 5000002))) runSame) by (.value (by_ 1))
/--
info: command: it is about one value, and the request is about every value
numbers: it is about one value, and the request is about every value
place: nothing to read
-/
#guard_msgs in
#m107_read (oddSame.replyAny (Request.any oddSame.input) runSame) by (.value (by_ 1))
/--
info: command: 3 rows need a multiplier each, and there are 2
numbers: 3 rows need a multiplier each, and there are 2
place: nothing to read
-/
#guard_msgs in
#m107_read (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.rule (.inl (.freeN 3 [0, 1])))

/-- 2,001, as a computation that is too deep to read. -/
abbrev slow : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) 2001
/- **Then the equal term can't be made, and the command's own is read.** A missing rule is still named, and so is the place. -/
/--
info: command: the table doesn't have the rule guardsClash
numbers: the table doesn't have the rule guardsClash
place: nothing to read
-/
#guard_msgs in
#m107_read (boxesBare.replyAny (Request.any (boxesBare.input 5 slow)) runBare) by (.guards (by_ 1))
/--
info: command: the depth limit
numbers: the depth limit
place: line 0 is the first that doesn't follow. The reason can't be shown within the limits
-/
#guard_msgs in
#m107_read (boxes.replyAny (Request.any (boxes.input 5 slow)) runBoxes) by (.guards (by_ 1))

/-- info: 'Cleap.Bridge.M107Read.refusalAny?_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms refusalAny?_at
/-- info: 'Cleap.Bridge.M107Read.refusal?_valueAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms refusal?_valueAt
/-- info: 'Cleap.Bridge.M107Read.confirm_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms confirm_at
/-- info: 'Cleap.Bridge.M107Read.place_line' depends on axioms: [propext] -/
#guard_msgs in
#print axioms place_line
/-- info: 'Cleap.Bridge.M107Read.place_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms place_last
/-- info: 'Cleap.Bridge.M107Tests.large_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms large_right

end Cleap.Bridge.M107Tests
