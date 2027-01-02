import Cleap.Bridge.M180Seek
import Cleap.Bridge.M188Fixed

/-!
# Cleap.Bridge.M188Seek: the search for the change that makes one requested number a result (step M188)

doc/TASK-LEAN-AFTER-1440.md M188; doc/reports/REPORT-M188.md. The search and the check are step M180's, asked about the query with the guard "the result is `m`" (`M188Fixed.pin`). Only the statement is new: it speaks of the query as it was written, and of the requested value.

A query without choices has one alternative, and is asked in the same way. `replyText` was the whole reply of `#logic_neg_find (changing := x)` until step M198A, for a request for one value (step M188A, doc/reports/REPORT-M188A.md) and for any result: there the search is step M171's, or step M180's for a query with choices.
-/

namespace Cleap.Bridge.M188Seek

open Lean Meta
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M171Change (today?)
open Cleap.Bridge.M180Nearest
open Cleap.Bridge.M180Seek (Sought Way Changed seek)
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegShow (Asked Claim)

/-- What is asked for: the request, its numbers, the requested value and its number, and the query with the guard for it. -/
structure Wanted where
  target : Target
  known : Known
  v : Expr
  m : Nat
  pinned : Expr

/-- `none` for a request for any result. -/
def Wanted.of (a : Asked) : MetaM (Option Wanted) := do
  let t ← Target.of a
  let (``M33First.Ask.value, #[_, v, _]) := t.ask.getAppFnArgs | return none
  let k ← t.known
  let some (some m) ← read? (Option Nat) k.value | throwError "{findCmd}: the requested value couldn't be read"
  return some ⟨t, k, v, m, ← mkAppM ``M188Fixed.pin #[mkRawNatLit m, t.body]⟩

/-- The statement about the query's own term, input and value, with `fixed_reading` as its proof. The kernel computes the premise. -/
def claim (w : Wanted) (i : Nat) (side : Side) (s : Sought) (a : Nearest) : MetaM Claim := do
  let got ← mkAppM ``nearest? #[w.known.nums, w.pinned, mkRawNatLit i, toExpr side, toExpr (s.parts.map (·.out)), toExpr s.plan]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Refusal, none, toExpr a]
  return { statement := ← mkAppM ``Nearest.For #[← mkAppM ``NegTable.Inp.env #[w.target.input], w.target.body, w.v, mkRawNatLit i, toExpr side, toExpr a]
           proof := ← mkAppM ``M188Fixed.fixed_reading #[w.known.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- As `M180Seek.questions?`, for the query with the guard. `none` where an alternative isn't read as a whole, or there are too many. **Nothing is searched then.** -/
def questions? (w : Wanted) (i : Nat) : MetaM (Option (Nat × (Side → List Question))) := do
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[w.target.body]) | throwError "{findCmd}: the query couldn't be read"
  if n > M178Find.maxWays then return none
  let some today ← read? (Option Nat) (← mkAppM ``today? #[w.known.nums, mkRawNatLit i]) | throwError "{findCmd}: the inputs couldn't be read"
  let some rows ← read? (List (Option (Nat × List Con))) (← mkAppM ``openAll #[w.known.nums, w.pinned, mkRawNatLit i]) | throwError "{findCmd}: the guards couldn't be read"
  let some today := today | return none
  let some rows := rows.mapM id | return none
  return some (today, fun side => rows.map fun (n, gs) => ⟨n, gs, today, side⟩)

/-- **How input `i` has to change so that the requested value is a result**, for a request that hasn't it. -/
def change (w : Wanted) (i : Nat) (lim : M92Joint.Limits) : MetaM (Option Changed) := do
  let some (today, qs) ← questions? w i | return none
  let go (side : Side) : MetaM (Way × List (Nat × Nat)) := do
    let run : MetaM (Way × List (Nat × Nat)) := do
      let s ← seek (qs side) lim
      let cost := s.parts.map (·.cost)
      let stops := s.parts.zipIdx.filterMap fun (p, j) => p.why.map (j, ·)
      let some a := s.answer side | return (.undecided stops, cost)
      return (match ← confirms? (← claim w i side s a) with
        | some r => .lost r
        | none => .answer a stops, cost)
    match ← (M144Stops.within (fun r => return Why.spent r) run).run with
    | .ok r => return r
    | .error r => return (.lost r, [])
  let (more, up) ← go .atLeast
  let (less, down) ← go .atMost
  return some ⟨today, (qs .atLeast).length, more, less, up, down⟩

/-! ## The words -/

/-- One direction of a query without choices, where step M171 has words for it: no alternative is named. -/
def plainWay : Way → Option Change.Way
  | .answer (.exactly n _) _ => some (.exactly n)
  | .answer (.atLeast n) [(_, r)] => some (.atLeast n r)
  | .answer .never _ => some .never
  | .undecided [(_, r)] | .lost r => some (.undecided r)
  | _ => none

/-- **The line about the input.** The value that is kept comes first. -/
def line (name : String) (m : Nat) (c : Changed) : String :=
  let name := s!"{name}, for the result {m}"
  match c.ways, plainWay c.more, plainWay c.less with
  | 1, some more, some less => Change.Changed.text name ⟨c.today, more, less⟩
  | _, _, _ => c.text name

/-- **The reply with the line about input `i`** (steps M167A, M171A, M180A and M188A): the command's until step M198A, which names what is still open (`M198Seek.replyText`). Only studies call it now. How it has to change is looked for only where the fast search has shown that there is no result, or that the requested value isn't one. -/
def replyText (a : Asked) (name : String) (i : Nat) (r : Reply) (lim : M92Joint.Limits) : MetaM String := do
  let unread := s!"{name}: how it has to change isn't read for this query"
  let said : MetaM String := match r with
    | .direct (.no _ _ none _) => return ((← M171Seek.change a i lim).map fun (c, _) => c.text name).getD unread
    | .choice (.no _) | .cases _ (.no _) => return ((← M180Seek.change a i lim).map (·.text name)).getD unread
    | .direct (.no _ _ (some _) _) | .choice (.excluded ..) | .cases _ (.excluded ..) => do
      let some w ← Wanted.of a | return unread
      return ((← change w i lim).map (line name w.m)).getD unread
    | .direct (.yes ..) | .choice (.yes ..) | .cases _ (.yes ..) => return s!"{name}: no change is needed"
    | .table .. => return s!"{name}: how it has to change is only said where the fast search answers"
  return withLine r.text (← said)

end Cleap.Bridge.M188Seek
