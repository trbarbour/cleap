import Cleap.Tests.M206Tests

/-!
# Cleap.Tests.M215Tests: where the mixed check changes over (step M215)

doc/TASK-LEAN-AFTER-1635.md M215; doc/reports/REPORT-M215.md. `#logic_neg_confirm` looks the rows of the first 16 lines up in the list, and makes the trees for the others. `M206Lazy.confirmMixed_eq` proves that the switch decides nothing, for all evidence. Here is the command itself, with each kind of reference on both sides of the switch. Lines are counted from 0, so line 15 is the last before it. `#alike` of `M206Tests` compares message, statement and axioms with the three other checks.
-/

open Cleap.Source (Val)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation Line Src Rule)
open Cleap.Bridge.M121Client Cleap.Bridge.M98Client
open Cleap.Bridge.M121Long (baked)
open Cleap.Bridge.M206Lazy (ahead)
open Cleap.Tests.M166Tests Cleap.Tests.M203Tests Cleap.Tests.M203ATests Cleap.Tests.M206Tests
open Lean Elab Command

namespace Cleap.Tests.M215Tests

/-- The bakery's eleven lines; then lines 11 to 20 repeat lines 1 to 10. Line 20 is the contradiction. -/
def twentyOne : Derivation :=
  let D := baked 12 ten 48
  ⟨D.lines ++ (List.range 10).filterMap fun i => D.lines[i + 1]?.map fun l => ⟨.sum [(1, .line (i + 1))], l.says⟩, .line 20⟩
/-- Line `i` follows by another step. -/
def by' (i : Nat) (s : Rule) (D : Derivation := twentyOne) : Derivation := { D with lines := D.lines.modify i fun l => { l with how := s } }
/-- The evidence of `n` lines, with an end that is none. -/
def cut (n : Nat) (last : Src) : Derivation := ⟨twentyOne.lines.take n, last⟩

example : ahead = 16 ∧ twentyOne.lines.length = 21 := by decide

/- **The switch itself**: evidence of 15 to 18 lines that ends in line 10, and the same without a contradiction at the end. -/
/--
info: accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 5 has the coefficient -1 there, so a large number satisfies the row
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 6 has the coefficient -1 there, so a large number satisfies the row
#: this evidence is refused: every line follows, and the end isn't a contradiction: it uses line 16, which isn't an earlier line
#: this evidence is refused: every line follows, and the end isn't a contradiction: it uses line 17, which isn't an earlier line
-/
#guard_msgs in
#alike bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (cut 15 (.line 10))) | (.guards (cut 16 (.line 10))) | (.guards (cut 17 (.line 10))) | (.guards (cut 18 (.line 10)))
  | (.guards (cut 16 (.line 15))) | (.guards (cut 17 (.line 16))) | (.guards (cut 16 (.line 16))) | (.guards (cut 17 (.line 17)))

/- **A wrong line on each side**, and one on both, where the first is named. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 14 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, -1, 0, 0, 0, 0, 0] with the constant 6
#: this evidence is refused: line 15 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, -1, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: line 16 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, -1, 0, 0, 0] with the constant 5
#: this evidence is refused: line 17 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, -1, 0, 0] with the constant 6
#: this evidence is refused: line 15 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, -1, 0, 0, 0, 0] with the constant 4
-/
#guard_msgs in
#alike bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards twentyOne) | (.guards (saying 14 (at_ 10 4 (-1), 5) twentyOne)) | (.guards (saying 15 (at_ 10 5 (-1), 5) twentyOne)) | (.guards (saying 16 (at_ 10 6 (-1), 7) twentyOne))
  | (.guards (saying 17 (at_ 10 7 (-1), 7) twentyOne)) | (.guards (saying 15 (at_ 10 5 (-1), 5) (saying 16 (at_ 10 6 (-1), 7) twentyOne)))

/-- A rule with each reference to a line changed. -/
def moved (f : Nat → Nat) : Rule → Rule :=
  let src : Src → Src | .line i => .line (f i) | r => r
  fun | .sum ps => .sum (ps.map fun (m, r) => (m, src r)) | .div d r => .div d (src r)
/-- What lines 10 and 6 of the bakery do. -/
def tenth (f : Nat → Nat) : Rule := ((baked 12 ten 48).lines[10]?.map fun l => moved f l.how).getD (.sum [])
def sixth : Rule := ((baked 12 ten 48).lines[6]?.map (·.how)).getD (.sum [])

/- **Lines after the switch that use lines before it and after it, and early rows**: line 20 by lines 0 to 9 and a row, as line 10 does; by lines 11 to 19 and 0; line 16 by the row that line 6 uses; line 20 by lines 15 and 16, which gives another row. -/
/--
info: accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
#: this evidence is refused: line 20 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, -1, -1, 0, 0, 0] with the constant 9
-/
#guard_msgs in
#alike bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (by' 20 (tenth id))) | (.guards (by' 20 (tenth fun i => if i = 0 then 0 else i + 10))) | (.guards (by' 16 sixth)) | (.guards (by' 20 (.sum [(1, .line 15), (1, .line 16)])))

/- **References that can't be used**, at line 15 and at line 16: a row beyond the last, and far beyond; the line itself; a line after it, across the switch; a line beyond the last; an unknown that isn't there; division by zero; a negative multiplier. -/
/--
info: #: this evidence is refused: line 15 is the first that doesn't follow: it uses row 40, and the request has no such row
#: this evidence is refused: line 16 is the first that doesn't follow: it uses row 40, and the request has no such row
#: this evidence is refused: line 15 is the first that doesn't follow: it uses row 5000, and the request has no such row
#: this evidence is refused: line 16 is the first that doesn't follow: it uses row 5000, and the request has no such row
#: this evidence is refused: line 15 is the first that doesn't follow: it uses line 15, which isn't an earlier line
#: this evidence is refused: line 16 is the first that doesn't follow: it uses line 16, which isn't an earlier line
#: this evidence is refused: line 15 is the first that doesn't follow: it uses line 16, which isn't an earlier line
#: this evidence is refused: line 16 is the first that doesn't follow: it uses line 17, which isn't an earlier line
#: this evidence is refused: line 15 is the first that doesn't follow: it uses line 99, which isn't an earlier line
#: this evidence is refused: line 16 is the first that doesn't follow: it uses line 99, which isn't an earlier line
#: this evidence is refused: line 15 is the first that doesn't follow: it uses unknown 10, and the request has no such unknown
#: this evidence is refused: line 16 is the first that doesn't follow: it uses unknown 10, and the request has no such unknown
#: this evidence is refused: line 15 is the first that doesn't follow: it divides by zero
#: this evidence is refused: line 16 is the first that doesn't follow: it divides by zero
#: this evidence is refused: line 15 is the first that doesn't follow: the multiplier -1 is negative
#: this evidence is refused: line 16 is the first that doesn't follow: the multiplier -1 is negative
-/
#guard_msgs in
#alike bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (by' 15 (.div 1 (.row 40)))) | (.guards (by' 16 (.div 1 (.row 40)))) | (.guards (by' 15 (.div 1 (.row 5000)))) | (.guards (by' 16 (.div 1 (.row 5000))))
  | (.guards (by' 15 (.div 1 (.line 15)))) | (.guards (by' 16 (.div 1 (.line 16)))) | (.guards (by' 15 (.div 1 (.line 16)))) | (.guards (by' 16 (.div 1 (.line 17)))) | (.guards (by' 15 (.div 1 (.line 99)))) | (.guards (by' 16 (.div 1 (.line 99))))
  | (.guards (by' 15 (.div 1 (.unknown 10)))) | (.guards (by' 16 (.div 1 (.unknown 10)))) | (.guards (by' 15 (.div 0 (.row 0)))) | (.guards (by' 16 (.div 0 (.row 0)))) | (.guards (by' 15 (.sum [(-1, .line 5)]))) | (.guards (by' 16 (.sum [(-1, .line 15)])))

/-! ## The depth, with the long line on either side

1,021 rows are added up within Lean's ordinary depth, and 1,022 aren't: then the check in reserve accepts. -/

/-- `longSum` with the long line after 17 others. -/
def longAfter (n : Nat) (k : Int) : Derivation := ⟨(twentyOne.lines.take 17) ++ [⟨.sum ((List.range n).map fun _ => (0, .row 0)), (at_ 10 0 0, k)⟩], .line 10⟩
/-- And as the first line. -/
def longFirst (n : Nat) : Derivation := ⟨⟨.sum ((List.range n).map fun _ => (0, .row 0)), (at_ 10 0 0, 0)⟩ :: (baked 12 ten 48).lines.map fun l => { l with how := moved (· + 1) l.how }, .line 11⟩
/-- info: [Cleap.Bridge.M206Lazy.confirmMixedAny] -/
#guard_msgs in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longFirst 1021)) as t
/-- info: [Cleap.Bridge.M166Rows.confirmRowsAny] -/
#guard_msgs in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longFirst 1022)) as t
/-- info: [Cleap.Bridge.M206Lazy.confirmMixedAny] -/
#guard_msgs in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longAfter 1021 0)) as t
/-- info: [Cleap.Bridge.M166Rows.confirmRowsAny] -/
#guard_msgs in
#accepted_by #logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (longAfter 1022 0)) as t
/--
info: accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
#: this evidence is refused, but the reason can't be read:
#: this evidence is refused, but the reason can't be read:
-/
#guard_msgs in
#alike bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (longFirst 1022)) | (.guards (longAfter 1021 0)) | (.guards (longAfter 1022 0)) | (.guards (longAfter 1021 1)) | (.guards (longAfter 1022 1))

/-! ## The theorem for evidence that goes across the switch, for a client -/

#guard_msgs (drop info) in
#logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards twentyOne) as acrossTheSwitch
example : M19Cert.AbsentBy bakery.negTable (bakery.input 48).env bakery.negQuery.body (.guards twentyOne) := bakery.acrossTheSwitch
/-- info: 'Cleap.Bridge.M121Client.bakery.acrossTheSwitch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bakery.acrossTheSwitch

end Cleap.Tests.M215Tests
