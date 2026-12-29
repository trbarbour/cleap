import Cleap.Bridge.M171Seek
import Cleap.Bridge.M172Seek
import Cleap.Bridge.M183Named

/-!
# Cleap.Bridge.M183Seek: the search for the second change where the query names its sums (step M183, an experiment)

doc/TASK-LEAN-AFTER-1379.md M183; doc/reports/REPORT-M183.md. The search is step M167's, the rows are step M171's after the first change, and the words are step M172's: **the first new value comes before every number**.
`M183Named.given?` checks what the search proposes, and Lean's kernel checks each statement (`Given.Means`, or `Given.At` where the first change is enough).
-/

namespace Cleap.Bridge.M183Seek

open Lean Meta
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M167Repair (Answer)
open Cleap.Bridge.M167Seek (Question seek)
open Cleap.Bridge.M171Change (openRows today?)
open Cleap.Bridge.M172Fixed (Given)
open Cleap.Bridge.M172Seek (Second)
open Cleap.Bridge.M183Named
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegFind.Change
open Cleap.Bridge.NegShow (Asked Claim)

/-- The statement for one direction, with `given_reading` as its proof. The kernel computes the premise. -/
def claim (t : Target) (k : Known) (g : Given) (i : Nat) (side : Side) (f : M167Repair.Found) (a : Answer) : MetaM Claim := do
  let got ← mkAppM ``given? #[k.nums, t.body, toExpr g, mkRawNatLit i, toExpr side, toExpr f]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Withheld, none, toExpr a]
  return { statement := ← mkAppM ``Given.Means #[toExpr g, ← mkAppM ``NegTable.Inp.env #[t.input], t.body, mkRawNatLit i, toExpr side, toExpr a]
           proof := ← mkAppM ``given_reading #[k.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- One direction: what is known, or `none` where there is a result at today's number, which `enough` has to show. -/
def way (t : Target) (k : Known) (g : Given) (i : Nat) (q : Question) (lim : M92Joint.Limits) : MetaM (Option Way) := do
  let accepted (f : M167Repair.Found) (why : Why) : MetaM (Option Way) := do
    let a := M167Seek.Answer.of f
    return some <| match ← confirms? (← claim t k g i q.side f a), a with
      | some w, _ => .undecided w
      | none, .exactly n => .exactly n
      | none, .atLeast n => .atLeast n why
      | none, .never => .never
  match (seek q lim).2 with
  | .today => return none
  | .stopped w none _ => return some (.undecided (.stopped w))
  | .stopped w (some f) _ => accepted f (.stopped w)
  | .found f => accepted f (.stopped .limit)

/-- Whether the first change is enough, with a plan that the kernel checks. -/
def enough (t : Target) (k : Known) (g : Given) (i : Nat) (q : Question) (lim : M92Joint.Limits) : MetaM Bool := do
  let .yes y := q.ask lim (some 0) | return false
  let test ← mkAppM ``M183Named.shows #[k.nums, t.body, toExpr g, mkRawNatLit i, mkRawNatLit q.today, toExpr (q.plan y).us]
  let yes := mkConst ``true
  return (← confirms? { statement := ← mkAppM ``Given.At #[toExpr g, ← mkAppM ``NegTable.Inp.env #[t.input], t.body, mkRawNatLit i, mkRawNatLit q.today]
                        proof := ← mkAppM ``shows_ok #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)] }).isNone

/-- **How input `i` has to change once input `g.j` is `g.b`**, for a request for any result that has none today. `none` where the query isn't read as a whole. Then nothing is searched. -/
def second (a : Asked) (g : Given) (i : Nat) (lim : M92Joint.Limits) : MetaM (Option Second) := do
  if i = g.j then throwError "{findCmd}: the second input has to be another one"
  let t ← Target.of a
  let k ← t.known
  let ns ← mkAppM ``putN #[k.nums, mkRawNatLit g.j, mkRawNatLit g.b]
  let some today ← read? (Option Nat) (← mkAppM ``today? #[ns, mkRawNatLit i]) | throwError "{findCmd}: the inputs couldn't be read"
  let some rows ← read? (Option (Nat × List Con)) (← mkAppM ``openRows #[ns, t.body, mkRawNatLit i]) | throwError "{findCmd}: the guards couldn't be read"
  let some today := today | return none
  let some (n, rows) := rows | return none
  let q (side : Side) : Question := ⟨n, rows, today, side⟩
  let noted ← IO.mkRef false
  let go (side : Side) : MetaM Way := orStopped do
    match ← way t k g i (q side) lim with
    | some w => return w
    | none => noted.set true; return .undecided .refused
  let more ← go .atLeast
  if ← noted.get then
    if ← enough t k g i (q .atLeast) lim then return some .enough
  return some (.change ⟨today, more, ← go .atMost⟩)

/-- The reply with one line for the second input. It is looked for only where the search has shown that today's request for any result has none, in a query without a choice. -/
def replyText (a : Asked) (first : String × Nat) (b : Nat) (name : String × Nat) (r : NegFind.Reply) (lim : M92Joint.Limits) : MetaM String := do
  match r with
  | .direct (.no _ _ none _) => return withLine r.text (match ← second a ⟨first.2, b⟩ name.2 lim with
    | some s => s.text first.1 b name.1
    | none => s!"{name.1}: how it has to change isn't read for this query")
  | .choice (.no _) => return withLine r.text s!"{name.1}: how it has to change isn't read for a query with a choice"
  | _ => return r.text

end Cleap.Bridge.M183Seek
