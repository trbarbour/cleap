import Cleap.Bridge.M172Seek
import Cleap.Bridge.M188Seek
import Cleap.Bridge.M200Choices

/-!
# Cleap.Bridge.M200Seek: the search for the second change over all alternatives (step M200, an experiment)

doc/TASK-LEAN-AFTER-1508.md M200; doc/reports/REPORT-M200.md. The rows are step M183's for each alternative: today's request with the first change made, and the second input open. The search is `M180Seek.seek`, the command's own. `M200Choices.chosen?` checks what it proposes, and Lean's kernel checks each statement.

* **An alternative that isn't read** gets no search and stays open. So nothing is called exact then, but a number of another alternative is still enough.
* Where the first change alone gives a result, the search finds it at today's number of the second input, and the line says so.
* The condition comes before every number, as in step M172. The two changes have separate units, so they are never compared or added up.
-/

namespace Cleap.Bridge.M200Seek

open Lean Meta
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M172Fixed (Given)
open Cleap.Bridge.M180Nearest
open Cleap.Bridge.M180Seek (Sought Way seek)
open Cleap.Bridge.M200Choices
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegFind.Change (putN withLine)
open Cleap.Bridge.NegShow (Asked Claim)

/-- The statement for one direction, with `chosen_reading` as its proof. The kernel computes the premise. -/
def claim (t : Target) (k : Known) (g : Given) (i : Nat) (side : Side) (fs : List (Option M167Repair.Found)) (plan : Option Plan) (a : Nearest) : MetaM Claim := do
  let got ← mkAppM ``chosen? #[k.nums, t.body, toExpr g, mkRawNatLit i, toExpr side, toExpr fs, toExpr plan]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Withheld, none, toExpr a]
  return { statement := ← mkAppM ``Given.Over #[toExpr g, ← mkAppM ``NegTable.Inp.env #[t.input], t.body, mkRawNatLit i, toExpr side, toExpr a]
           proof := ← mkAppM ``chosen_reading #[k.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- The statement that the first change is enough. -/
def claimNow (t : Target) (k : Known) (g : Given) (i today : Nat) (p : Plan) : MetaM Claim := do
  let yes := mkConst ``true
  let test ← mkAppM ``now? #[k.nums, t.body, toExpr g, mkRawNatLit i, mkRawNatLit today, mkRawNatLit p.way, toExpr p.us]
  let proof ← mkAppM ``now_ok #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)]
  return { statement := ← inferType proof, proof }

/-- One direction. -/
inductive Found where
  | way (w : Way)
  /-- An alternative has a result at today's number, so the first change is enough. -/
  | now (p : Plan)

/-- What is known of the second input. -/
inductive Second where
  /-- The first change is enough, by this alternative. -/
  | enough (way ways : Nat)
  /-- With the places of the alternatives that aren't read. -/
  | change (c : M180Seek.Changed) (unread : List Nat)

/-- Why an alternative without rows is open. -/
def unreadWhy : Why := .unread "alternative"

/-- **How input `i` has to change once input `g.j` is `g.b`**, for a request for any result. `none` where no alternative is read, or there are too many. Then nothing is searched. -/
def second (a : Asked) (g : Given) (i : Nat) (lim : M92Joint.Limits) : MetaM (Option Second) := do
  if i = g.j then throwError "{findCmd}: the second input has to be another one"
  let t ← Target.of a
  let k ← t.known
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[t.body]) | throwError "{findCmd}: the query couldn't be read"
  if n > M178Find.maxWays then return none
  let ns ← mkAppM ``putN #[k.nums, mkRawNatLit g.j, mkRawNatLit g.b]
  let some today ← read? (Option Nat) (← mkAppM ``M171Change.today? #[ns, mkRawNatLit i]) | throwError "{findCmd}: the inputs couldn't be read"
  let some rows ← read? (List (Option (Nat × List Con))) (← mkAppM ``openAll #[ns, t.body, mkRawNatLit i]) | throwError "{findCmd}: the guards couldn't be read"
  let some today := today | return none
  -- The place of each alternative that is read.
  let places := rows.zipIdx.filterMap fun (r, w) => r.map fun _ => w
  if places.isEmpty then return none
  let unread := (List.range n).filter (· ∉ places)
  let place (w : Nat) : Nat := places.getD w 0
  let go (side : Side) : MetaM (Found × List (Nat × Nat)) := do
    let run : MetaM (Found × List (Nat × Nat)) := do
      let s ← seek (rows.filterMap (·.map fun (n, gs) => ⟨n, gs, today, side⟩)) lim
      let plan := s.plan.map fun p => { p with way := place p.way }
      let cost := s.parts.map (·.cost)
      if let some p := plan then if p.at_ = today then
        return (match ← confirms? (← claimNow t k g i today p) with | some w => .way (.lost w) | none => .now p, cost)
      let parts := (List.range n).map fun w => (s.parts.zip places).find? (·.2 = w) |>.map (·.1)
      let s : Sought := ⟨parts.map (·.getD { why := some unreadWhy }), plan⟩
      let stops := s.parts.zipIdx.filterMap fun (p, w) => p.why.map (w, ·)
      let some a := s.answer side | return (.way (.undecided stops), cost)
      return (.way (match ← confirms? (← claim t k g i side (s.parts.map (·.out)) s.plan a) with
        | some w => .lost w
        | none => .answer a stops), cost)
    match ← (M144Stops.within (fun r => return Why.spent r) run).run with
    | .ok r => return r
    | .error w => return (.way (.lost w), [])
  match ← go .atLeast with
  | (.now p, _) => return some (.enough p.way n)
  | (.way more, up) => match ← go .atMost with
    | (.now p, _) => return some (.enough p.way n)
    | (.way less, down) => return some (.change ⟨today, n, more, less, up, down⟩ unread)

/-! ## The words -/

/-- The number that is exact in one direction. -/
def exact? : Way → Option Nat
  | .answer (.exactly n _) _ => some n
  | _ => none

/-- **The condition comes first**, so that no number is read without it. Without a choice the words are step M183's. -/
def Second.text (first : String) (b : Nat) (name : String) : Second → String
  | .enough w n => s!"with {first} = {b}: no change of {name} is needed{if n = 1 then "" else s!", by {alternativeText w n}"}"
  | .change c _ =>
    let also := match exact? c.more, exact? c.less with
      | some n, some m => if n - c.today = c.today - m then ". Both are equally far" else ""
      | _, _ => ""
    let said := match c.ways, M188Seek.plainWay c.more, M188Seek.plainWay c.less with
      | 1, some more, some less => Change.Changed.text name ⟨c.today, more, less⟩
      | _, _, _ => c.text name
    s!"with {first} = {b}: {said}{also}"

/-- The reply with one line for the second input, where today's request has no result, or where nothing is known of it. -/
def replyText (a : Asked) (first : String × Nat) (b : Nat) (name : String × Nat) (r : NegFind.Reply) (lim : M92Joint.Limits) : MetaM String := do
  match r with
  | .direct (.yes ..) | .choice (.yes ..) | .direct (.no _ _ (some _) _) | .choice (.excluded ..) => return r.text
  | _ => return withLine r.text (match ← second a ⟨first.2, b⟩ name.2 lim with
    | some s => s.text first.1 b name.1
    | none => s!"{name.1}: how it has to change isn't read for this query")

end Cleap.Bridge.M200Seek
