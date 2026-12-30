import Cleap.Bridge.M171Change

/-!
# Cleap.Bridge.M171Seek: the search for the change of an input also in a query that names sums (steps M171 and M171A)

doc/TASK-LEAN-AFTER-1314.md M171; doc/reports/REPORT-M171.md, doc/reports/REPORT-M171A.md. `#logic_neg_find (changing := x)` uses this. The search is step M167's (`M167Seek.seek`) and the words are step M167A's (`Change.Changed.text`), both as they are. Only the rows and the kernel's check are step M171's.

* `change`: both directions for input `i`, or `none` where the query isn't read. **Nothing is searched then, so no number can come from the part that is read.**
* `replyText`: the whole reply, with one line more. That line is looked for only where the search has shown that a request for any result has none.

The limits are an argument, since `NegFind` imports this file.
-/

namespace Cleap.Bridge.M171Seek

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M167Repair (Answer)
open Cleap.Bridge.M167Seek (Question seek)
open Cleap.Bridge.M171Change
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegFind.Change (Way Changed orStopped withLine)
open Cleap.Bridge.NegShow (Asked Claim)

/-- The statement about the query's own term and input, with `answer_reading` as its proof. The kernel computes the premise. -/
def claim (t : Target) (k : Known) (i : Nat) (side : Side) (f : M167Repair.Found) (a : Answer) : MetaM Claim := do
  let got ← mkAppM ``answer? #[k.nums, t.body, mkRawNatLit i, toExpr side, toExpr f]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Withheld, none, toExpr a]
  return { statement := ← mkAppM ``Answer.Means #[← mkAppM ``NegTable.Inp.env #[t.input], t.body, mkRawNatLit i, toExpr side, toExpr a]
           proof := ← mkAppM ``answer_reading #[k.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- One direction. The first component counts the searches. -/
def way (t : Target) (k : Known) (i : Nat) (q : Question) (lim : M92Joint.Limits) : MetaM (Nat × Way) := do
  let accepted (f : M167Repair.Found) (why : Why) : MetaM Way := do
    let a := M167Seek.Answer.of f
    return match ← confirms? (← claim t k i q.side f a), a with
      | some w, _ => .undecided w
      | none, .exactly n => .exactly n
      | none, .atLeast n => .atLeast n why
      | none, .never => .never
  let (asked, o) := seek q lim
  return (asked, ← match o with
    | .today => pure (.undecided .refused)
    | .stopped w none _ => pure (.undecided (.stopped w))
    | .stopped w (some f) _ => accepted f (.stopped w)
    | .found f => accepted f (.stopped .limit))

/-- **How input `i` has to change**, for a request for any result that has none, and the searches in each direction. `none` where the query isn't read as a whole. -/
def change (a : Asked) (i : Nat) (lim : M92Joint.Limits) : MetaM (Option (Changed × Nat × Nat)) := do
  let t ← Target.of a
  let k ← t.known
  let some today ← read? (Option Nat) (← mkAppM ``today? #[k.nums, mkRawNatLit i]) | throwError "{findCmd}: the inputs couldn't be read"
  let some rows ← read? (Option (Nat × List Con)) (← mkAppM ``openRows #[k.nums, t.body, mkRawNatLit i]) | throwError "{findCmd}: the guards couldn't be read"
  let some today := today | return none
  let some (n, rows) := rows | return none
  let count ← IO.mkRef (0, 0)
  let go (side : Side) : MetaM Way := orStopped do
    let (asked, w) ← way t k i ⟨n, rows, today, side⟩ lim
    count.modify fun (x, y) => if side == .atLeast then (asked, y) else (x, asked)
    return w
  let c : Changed := ⟨today, ← go .atLeast, ← go .atMost⟩
  return some (c, ← count.get)

/-- **The reply with the line about input `i`.** -/
def replyText (a : Asked) (name : String) (i : Nat) (r : NegFind.Reply) (lim : M92Joint.Limits) : MetaM String := do
  let line : MetaM String := match r with
    | .direct (.no _ _ none _) => return match ← change a i lim with
      | some (c, _) => c.text name
      | none => s!"{name}: how it has to change isn't read for this query"
    | .direct (.yes ..) => return s!"{name}: no change is needed"
    | .direct (.no _ _ (some _) _) | .choice (.excluded ..) => return s!"{name}: how it has to change is only said for a request for any result (`Request.any`)"
    | .choice (.yes ..) => return s!"{name}: no change is needed"
    | .choice (.no _) => return s!"{name}: how it has to change isn't read for a query with a choice"
    | .table .. => return s!"{name}: how it has to change is only said where the fast search answers"
  return withLine r.text (← line)

end Cleap.Bridge.M171Seek
